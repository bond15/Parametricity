(* A higher-order polymorphic iterator can call its argument any number
   of times. The abstract object is a computation type. Its quantified
   relations are closed for the native tests, including fixpoint
   induction and the error computation. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Dynamic Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality EndpointLaws RelatedFixpoints PredicateSpans AdmissiblePredicates.
Import ListNotations.

Definition Th {J:Set} (x:J->cm) :=fun j=>VThunk(x j).
Definition invoke {J:Set}(fs xs:J->cm) :=fun j=>App(fs j)(VThunk(xs j)).
Definition methods {I:Set}(P:@family cm I):=arrow (thunk P) P.
Definition preserves {I J:Set}(P Q:@family cm I)(D:predicate cm I) n (f:J->I) w fs gs :=
 forall (K:Set)(h:K->J) k u,access n (pull n h w) k u ->
 forall x y,P k K (compose f h) u x ->Q k K (compose f h) u y ->D k K (compose f h) u x y ->
 D k K (compose f h) u (invoke (compose fs h) x)(invoke (compose gs h) y).
Lemma apply_method {I J:Set}(P:@family cm I) n (f:J->I) w fs : methods P n J f w fs ->
 forall (K:Set)(h:K->J) k u,access n (pull n h w) k u->forall xs,P k K (compose f h) u xs ->
 P k K (compose f h) u (invoke (compose fs h) xs).
Proof. intros H K h k u F x X;apply (H K h k u F (Th x));exists x;split;[reflexivity|exact X]. Qed.

Lemma pasted_method {I J:Set}(P Q:@family cm I)(D:predicate cm I) n (f:J->I) w fs gs :
 pointwise P ->pointwise Q ->methods P n J f w fs ->methods Q n J f w gs ->
 preserves P Q D n f w fs gs-> mixed (methods(pasted P Q D)) n f w fs gs.
Proof.
 intros PP PQ M N Rel K g k u F vs (z & Thunk & Z).
 set (h:=compose duplicates g). assert (G:access n (pull n h w) k u) by (unfold h;rewrite <-pull_compose;exact F).
 destruct Z as [[X L]|[[Y R]|(x & y & X & Y & Dxy & Choices)]].
 - left;split;[|exact L]. eapply PP;[|exact (apply_method P n f w fs M K h k u G z X)].
   intro i;rewrite Thunk;specialize (L i);change (fst(g i)=false) in L;unfold invoke,h,duplicates,choose,compose;
     destruct(g i) as [[] j];[discriminate|reflexivity].
 - right;left;split;[|exact R]. eapply PQ;[|exact (apply_method Q n f w gs N K h k u G z Y)].
   intro i;rewrite Thunk;specialize (R i);change (fst(g i)=true) in R;unfold invoke,h,duplicates,choose,compose;
     destruct(g i) as [[] j];[reflexivity|discriminate].
 - right;right;exists (invoke (compose fs h) x),(invoke (compose gs h) y).
   split;[exact (apply_method P n f w fs M K h k u G x X)|]. split;[exact (apply_method Q n f w gs N K h k u G y Y)|].
   split;[exact (Rel K h k u G x y X Y Dxy)|]. intro i;rewrite Thunk,Choices;unfold select,invoke,h,duplicates,choose,compose,mark;destruct(g i) as [[] j];reflexivity.
Qed.
Lemma method_respects_equality {I J:Set}(P:@family cm I) n (f:J->I) w fs :span P ->
 methods P n J f w fs -> preserves P P (equality P) n f w fs fs.
Proof.
 intros SP H K g k u F x y X Y E;apply (equal_iff _ _ _ _ _ _ SP);split;[exact (apply_method P n f w fs H K g k u F x X)|].
 intro i;apply (equal_iff _ _ _ _ _ _ SP) in E as [U R]. specialize (R i).
 assert (G:access n (pull n (compose g (constant i)) w) k (pull k (@constant bool K i) u)).
 { rewrite <-pull_compose;apply access_pull,F. }
 pose proof (apply_method P n f w fs H bool (compose g (constant i)) k _ G (pair(x i)(y i)) R) as T.
 eapply (proj1(proj2 SP));[|exact T];intros [];reflexivity.
Qed.

Definition variable := var_cty 0.
Definition interface := TAllC (TArr (TProd (TU (TArr (TU variable) variable)) (TU variable)) variable).
Definition run_iter m B fs x := App(TAppC m B)(VPair(VThunk fs)(VThunk x)).
Definition formula {I J:Set} n (f:J->I) (w:world n J) (ms ps:J->cm) :=
 forall (K:Set)(g:K->J) k u,access n (pull n g w) k u ->
 forall (A B:K->cty)(P Q:@family cm K)(D:predicate cm K), computation P->computation Q->admissible_relation P Q D->
 forall fs gs x y, methods P k K identifier u fs ->methods Q k K identifier u gs ->preserves P Q D k identifier u fs gs ->
 P k K identifier u x ->Q k K identifier u y-> D k K identifier u x y ->
 D k K identifier u (fun i=>run_iter(ms(g i))(A i)(fs i)(x i))
                                  (fun i=>run_iter(ps(g i))(B i)(gs i)(y i)).

(* At the empty table the two endpoint colours coincide. A seed for D
   transports between its unique two empty tuples without any choice of
   an inhabitant. *)
Lemma pasted_observation {I J:Set}(P Q:@family cm I)(D:predicate cm I) n (f:J->I) w x y x' y':
 span P ->span Q ->stable P Q D ->P n J f w x ->Q n J f w y ->D n J f w x y ->
 mixed(pasted P Q D) n f w x' y' -> D n J f w x' y'.
Proof.
 intros SP SQ SD U V T [[A L]|[[B R]|(xs & ys & X & Y & H & Shape)]].
 - eapply pred_respects;[exact SD|exact U|exact V| | |exact T];intro j;discriminate (L(true,j)).
 - eapply pred_respects;[exact SD|exact U|exact V| | |exact T];intro j;discriminate (R(false,j)).
 - apply (duplicate_witnesses P Q D n J f w x' y' SP SQ SD).
   exists xs,ys;repeat split;assumption.
Qed.

Theorem native_formula {I J:Set}(e:env I) n (f:J->I) w ms ps:
 equal (C interface e) n f w ms ps -> formula n f w ms ps.
Proof.
 intros Eq K g k u F A B P Q D HP HQ HD fs gs x y M N Rel X Y H.
 destruct HP as [SP CP];destruct HQ as [SQ CQ];destruct HD as [SD [CD All]].
 set (R:=pasted P Q D). pose proof (pasted_span P Q D SP SQ SD) as SR.
 specialize (Eq _ (duplicated_map g) k _ (access_duplicates _ _ _ _ _ _ _ F) (choose A B) R (proj1 SR) (conj SR CD)).
 apply now in Eq. assert (A0:mixed R k identifier u x y).
 { apply paste_pair;assumption. }
 assert (A1:mixed (methods R) k identifier u fs gs) by (apply pasted_method;[apply SP|apply SQ|exact M|exact N|exact Rel]).
 assert (Args:V (TProd (TU(TArr(TU variable) variable))(TU variable)) (addC R (project (compose (compose f duplicates) (duplicated_map g)) e))
  k (bool*K)%type identifier (pull k duplicates u) (fun i=>VPair (VThunk(choose fs gs i))(VThunk(choose x y i)))).
 { exists (Th(choose fs gs)),(Th(choose x y));split;[reflexivity|]. split.
   - exists (choose fs gs);split;[reflexivity|exact A1].
   - exists (choose x y);split;[reflexivity|exact A0]. }
 specialize (Eq _ Args).
 assert (Out:mixed R k identifier u (fun i=>run_iter(ms(g i))(A i)(fs i)(x i))(fun i=>run_iter(ps(g i))(B i)(gs i)(y i))).
 { eapply (proj1(proj2 SR));[|exact Eq];intros [[] i];reflexivity. }
 eapply pasted_observation;[exact SP|exact SQ|exact SD|exact X|exact Y|exact H|exact Out].
Qed.

Theorem formula_native {I J:Set}(e:env I) n (f:J->I) w ms ps:
 formula n f w ms ps -> equal (C interface e) n f w ms ps.
Proof.
 intros H K g k u F Bs r Ar [Sr Cr] L h l v G args (a & b & Shape & (fs & Fs & M) & (xs & Seed & X)).
 set (sel:=fun i:L=>snd(g(h i))). set (side:=fun i:L=>fst(g(h i))).
 assert (Access:access n (pull n sel w) l v).
 { change (access n (pull n (compose duplicates (compose g h)) w) l v).
   rewrite <-pull_compose;eapply access_compose;eassumption. }
 set (P:=along h r).
 assert (HP:computation P) by (split;[apply span_along,Sr|apply closed_along,Cr]).
 assert (Meth:methods P l L identifier v fs) by exact M.
 assert (Domain:P l L identifier v xs) by exact X.
 specialize (H L sel l v Access (compose Bs h)(compose Bs h) P P (equality P) HP HP (equality_admissible P HP)
   fs fs xs xs Meth Meth (method_respects_equality P l identifier v fs (proj1 HP) Meth) Domain Domain (equal_domain P l identifier v xs (proj1 HP) Domain)).
 pose proof (choose_components P l identifier v _ _ side (proj1 HP) H) as Out.
 eapply (proj1(proj2 Sr));[|exact Out]. intro i;unfold side,sel,run_iter,choose,compose;rewrite (Shape i),(Fs i),(Seed i);destruct(g(h i)) as [[] j];reflexivity.
Qed.
Theorem identity_extension {I J:Set}(e:env I) n (f:J->I) w ms ps:
 equal (C interface e) n f w ms ps <-> formula n f w ms ps.
Proof. split;[apply native_formula|apply formula_native]. Qed.

Print Assumptions identity_extension.


