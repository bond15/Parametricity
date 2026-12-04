(* Equality of two families of programs means that one may replace each
   first component by the corresponding second component in a related tuple.
   Selecting both copies of each execution characterizes this equality. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv FPLSubst.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth CastFix.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Dynamic Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality NativeEffects Programs Adequacy.
Import ListNotations.

Definition duplicates {J:Set} : bool*J -> J := snd.
Definition choose {X:Type}{J:Set} (x y:J->X) (bj:bool*J) :=
 if fst bj then y (snd bj) else x (snd bj).
Definition equal {X:Type}{I J:Set} (R:@family X I) n (f:J->I) w x y :=
 R n (bool*J)%type (compose f duplicates) (pull n duplicates w) (choose x y).

Lemma duplicates_pair n (J:Set) (w:world n J) (j:J) :
 pull n (fun b:bool=>(b,j)) (pull n duplicates w)=pull n (constant j) w.
Proof. rewrite pull_compose;reflexivity. Qed.
Lemma duplicates_left n (J:Set) (w:world n J) :
 pull n (fun j:J=>(false,j)) (pull n duplicates w)=w.
Proof. rewrite pull_compose;apply pull_identity. Qed.

Theorem equal_iff {X:Type}{I J:Set} (R:@family X I) n (f:J->I) w x y : span R ->
 equal R n f w x y <-> R n J f w x /\ forall j,at_index R n J f w j (x j)(y j).
Proof.
 intros [[N [Pers Down]] [Ext Sat]];split.
 - intro E;split.
   + specialize (N _ _ _ _ _ E J (fun i=>(false,i))).
     now rewrite duplicates_left in N.
   + intro j;specialize (N _ _ _ _ _ E bool (fun b=>(b,j))).
     rewrite duplicates_pair in N;apply (Ext n bool (constant(f j)) (pull n (constant j) w) (compose (choose x y) (fun b=>(b,j))));
       [intros [];reflexivity|exact N].
 - intros [H E];apply (Sat n (bool*J)%type (compose f duplicates) (pull n duplicates w) (compose x duplicates));
      [exact (N n J f w x H _ duplicates)|].
   intros [b j];rewrite index_pull;destruct b;[exact (E j)|].
   exact (index_domain I X R N Ext n J f w x j H).
Qed.

Lemma equal_domain {X:Type}{I J:Set} (R:@family X I) n (f:J->I) w x :
 span R -> R n J f w x -> equal R n f w x x.
Proof.
 intros S H;apply equal_iff;[exact S|split;[exact H|]].
 intro j;apply (index_domain I X R (proj1(proj1 S)) (proj1(proj2 S)) n J f w x j H).
Qed.

Lemma equal_future {X:Type}{I J K:Set} (R:@family X I) n (f:J->I) w x y (g:K->J) k u :
 span R -> equal R n f w x y -> access n (pull n g w) k u ->
 equal R k (compose f g) u (compose x g)(compose y g).
Proof.
 intros S E F;apply (equal_iff _ _ _ _ _ _ S) in E as [X' H].
 apply (equal_iff _ _ _ _ _ _ S);split.
 - exact (related_future _ _ _ _ R _ _ _ _ _ _ _ (proj1 S) X' F).
 - exact (future_coordinate I X R (proj1 S) n J f w x y H K g k u F).
Qed.

Lemma equal_sym {X:Type}{I J:Set} (R:@family X I) n (f:J->I) w x y : span R ->
 equal R n f w x y -> equal R n f w y x.
Proof.
 intros S E;apply (equal_iff _ _ _ _ _ _ S) in E as [X' E];apply (equal_iff _ _ _ _ _ _ S).
 split;[exact (proj2(proj2 S) _ _ _ _ x y X' E)|].
 intro j;exact (proj1 (index_per _ _ _ S n J f w j) _ _ (E j)).
Qed.
Lemma equal_trans {X:Type}{I J:Set} (R:@family X I) n (f:J->I) w x y z : span R ->
 equal R n f w x y -> equal R n f w y z -> equal R n f w x z.
Proof.
 intros S E F;apply (equal_iff _ _ _ _ _ _ S) in E as [X' E];apply (equal_iff _ _ _ _ _ _ S) in F as [_ F].
 apply (equal_iff _ _ _ _ _ _ S);split;[exact X'|].
 intro j;eapply (proj2 (index_per _ _ _ S n J f w j));[exact (E j)|exact (F j)].
Qed.

(* Positive type formers have their ordinary equality laws, at every
   world and assignment. *)
Lemma thunk_equality {I J:Set} (e:env I) n (f:J->I) w B x y :
 well_formed e ->
 (equal (V (TU B) e) n f w (fun j=>VThunk(x j))(fun j=>VThunk(y j)) <->
 equal (C B e) n f w x y).
Proof.
 intro W;split.
 - intros (ms & X & H);eapply (proj1(proj2 (proj2 type_spans B I e W)));[|exact H].
   intros [b j];specialize (X (b,j));destruct b;injection X as X;exact (eq_sym X).
 - intro H;exists (choose x y);split;[intros [[] j];reflexivity|exact H].
Qed.

Lemma choose_components {X:Type}{I J:Set} (R:@family X I) n (f:J->I) w x y (b:J->bool) :
 span R -> equal R n f w x y -> R n J f w (fun j=>if b j then y j else x j).
Proof.
 intros S E;apply (equal_iff _ _ _ _ _ _ S) in E as [X' E].
 apply (proj2(proj2 S) n J f w x);[exact X'|]. intro j;destruct (b j);[apply E|].
 exact (index_domain _ _ R (proj1(proj1 S)) (proj1(proj2 S)) n J f w x j X').
Qed.

Definition duplicated_map {J K:Set} (g:K->J) := fun p:bool*K=>(fst p,g(snd p)).
Lemma access_duplicates n (J K:Set) (g:K->J) (w:world n J) k u :
 access n (pull n g w) k u ->
 access n (pull n (duplicated_map g) (pull n duplicates w)) k (pull k duplicates u).
Proof.
 intro F;rewrite pull_compose. specialize (access_pull _ _ duplicates _ _ _ _ F) as D.
 now rewrite pull_compose in D.
Qed.
Lemma select_origin {I J:Set} (f:J->I) n (w:world n J) j k (K:Set) (b:K->bool) u :
 access n (pull n b (pull n (constant j) w)) k u ->
 access n (pull n (constant j:K->J) w) k u.
Proof. now rewrite pull_compose. Qed.

Lemma arrow_equality {I J:Set} (e:env I) n (f:J->I) w A B m p :
 well_formed e -> C (TArr A B) e n J f w m ->
 (equal (C (TArr A B) e) n f w m p <->
  forall (K:Set) (g:K->J) k u, access n (pull n g w) k u -> forall x y,
    equal (V A e) k (compose f g) u x y ->
    equal (C B e) k (compose f g) u (fun i=>App(m(g i))(x i))(fun i=>App(p(g i))(y i))).
Proof.
 intros W Domain;pose proof (proj1 type_spans A I e W) as VA;pose proof (proj2 type_spans B I e W) as CB.
 split.
 - intros E K g k u F x y XY. unfold equal in *.
   eapply (proj1(proj2 CB) _ _ _ _ (fun i=>App(choose m p (duplicated_map g i))(choose x y i))).
   + intros [[] i];reflexivity.
   + exact (E _ (duplicated_map g) k _ (access_duplicates _ _ _ _ _ _ _ F) (choose x y) XY).
 - intro H;apply (equal_iff _ _ _ _ _ _ (proj2 type_spans (TArr A B) I e W));split;[exact Domain|].
   intros j K b k u F xs X. pose proof (select_origin f n w j k K b u F) as G.
   pose proof (H K (constant j) k u G xs xs (equal_domain _ _ _ _ _ VA X)) as E.
   pose proof (choose_components _ _ _ _ _ _ b CB E) as Mix.
   eapply (proj1(proj2 CB));[|exact Mix]. intro i;unfold compose,pair,constant;destruct (b i);reflexivity.
Qed.

Lemma all_value_equality {I J:Set} (e:env I) n (f:J->I) w B m p :
 well_formed e -> C (TAllV B) e n J f w m ->
 (equal (C (TAllV B) e) n f w m p <->
  forall (K:Set) (g:K->J) k u, access n (pull n g w) k u ->
  forall (As:K->vty)(r:@family vl K), span r ->
    equal (C B (addV r (project (compose f g) e))) k identifier u
      (fun i=>TAppV(m(g i))(As i))(fun i=>TAppV(p(g i))(As i))).
Proof.
 intros W Domain;split.
 - intros E K g k u F As r SR. unfold equal in *.
   specialize (E _ (duplicated_map g) k _ (access_duplicates _ _ _ _ _ _ _ F)
     (compose As duplicates) (along duplicates r)
     (proj1(span_along _ _ _ _ r SR)) (span_along _ _ _ _ r SR)).
   set (d:=addV r (project (compose f g) e)).
   assert (W':well_formed d) by (apply addV_wf;[exact SR|apply project_wf,W]).
   pose proof (proj1 (proj2 type_project B _ _ duplicates _ _ (projects_V _ _ (project (compose f g) e) duplicates r)
      k _ identifier _ _) E) as H.
   eapply (proj1(proj2 (proj2 type_spans B K d W')));[|exact H].
   intros [[] i];reflexivity.
 - intro H;apply (equal_iff _ _ _ _ _ _ (proj2 type_spans _ I e W));split;[exact Domain|].
   intros j K b k u F As r AR SR. pose proof (select_origin f n w j k K b u F) as G.
   set (d:=addV r (project (compose f (constant j:K->J)) e)).
   assert (W':well_formed d) by (apply addV_wf;[exact SR|apply project_wf,W]).
   pose proof (proj2 type_spans B K d W') as CB.
   pose proof (H K (constant j) k u G As r SR) as E.
   pose proof (choose_components _ _ _ _ _ _ b CB E) as Mix.
   eapply (proj1(proj2 CB));[|exact Mix]. intro i;unfold compose,pair,constant;destruct (b i);reflexivity.
Qed.

Lemma all_comp_equality {I J:Set} (e:env I) n (f:J->I) w B m p :
 well_formed e -> C (TAllC B) e n J f w m ->
 (equal (C (TAllC B) e) n f w m p <->
  forall (K:Set) (g:K->J) k u, access n (pull n g w) k u ->
  forall (As:K->cty)(r:@family cm K), span r -> Orthogonality.closed r ->
    equal (C B (addC r (project (compose f g) e))) k identifier u
      (fun i=>TAppC(m(g i))(As i))(fun i=>TAppC(p(g i))(As i))).
Proof.
 intros W Domain;split.
 - intros E K g k u F As r SR CR. unfold equal in *.
   specialize (E _ (duplicated_map g) k _ (access_duplicates _ _ _ _ _ _ _ F)
     (compose As duplicates) (along duplicates r)
     (proj1(span_along _ _ _ _ r SR)) (conj (span_along _ _ _ _ r SR) (closed_along duplicates r CR))).
   set (d:=addC r (project (compose f g) e)).
   assert (W':well_formed d) by (apply addC_wf;[exact SR|exact CR|apply project_wf,W]).
   pose proof (proj1 (proj2 type_project B _ _ duplicates _ _ (projects_C _ _ (project (compose f g) e) duplicates r)
      k _ identifier _ _) E) as H.
   eapply (proj1(proj2 (proj2 type_spans B K d W')));[|exact H].
   intros [[] i];reflexivity.
 - intro H;apply (equal_iff _ _ _ _ _ _ (proj2 type_spans _ I e W));split;[exact Domain|].
   intros j K b k u F As r AR [SR CR]. pose proof (select_origin f n w j k K b u F) as G.
   set (d:=addC r (project (compose f (constant j:K->J)) e)).
   assert (W':well_formed d) by (apply addC_wf;[exact SR|exact CR|apply project_wf,W]).
   pose proof (proj2 type_spans B K d W') as CB.
   pose proof (H K (constant j) k u G As r SR CR) as E.
   pose proof (choose_components _ _ _ _ _ _ b CB E) as Mix.
   eapply (proj1(proj2 CB));[|exact Mix]. intro i;unfold compose,pair,constant;destruct (b i);reflexivity.
Qed.

Lemma product_equality {I J:Set} (e:env I) n (f:J->I) w A B a b c d :
 well_formed e ->
 (equal (V (TProd A B) e) n f w (fun j=>VPair (a j)(b j))(fun j=>VPair(c j)(d j)) <->
  equal (V A e) n f w a c /\ equal (V B e) n f w b d).
Proof.
 intro W;split.
 - intros (xs & ys & XY & X & Y);split.
   + eapply (proj1(proj2(proj1 type_spans A I e W)));[|exact X].
     intros [i j];specialize (XY (i,j));destruct i;cbn [choose] in *;injection XY;intros;cbn;congruence.
   + eapply (proj1(proj2(proj1 type_spans B I e W)));[|exact Y].
     intros [i j];specialize (XY (i,j));destruct i;cbn [choose] in *;injection XY;intros;cbn;congruence.
 - intros [X Y];exists (choose a c),(choose b d);split;[intros [[] j];reflexivity|auto].
Qed.

Lemma bool_disjoint {I J:Set} (e:env I) n (f:J->I) w (j:J) :
 ~equal (V TBool e) n f w (fun _=>VTru)(fun _=>VFls).
Proof.
 intros [b H];destruct b;[specialize (H (true,j))|specialize (H (false,j))];discriminate.
Qed.

(* β, unfolding and error propagation are uniform silent reductions.
   Biorthogonality lets one replace a component before or after such a
   reduction. Each side can take its own number of administrative steps. *)
Definition same_tests m p :=
 forall k L s, Forall strict s -> compare k L (execute s m) L (execute s p).

Lemma silent_tests m p : (forall L, path L m 0 L p) -> same_tests m p.
Proof.
 intros Step k L s S c _ o;apply silent_prefix,under_strict;[exact S|apply Step].
Qed.
Lemma beta_tests m p : (forall L,step L m L p) -> cast_cost m=0 -> same_tests m p.
Proof.
 intros Step Cost k L s S c _ o;apply after_silent;[apply strict_step;[exact S|apply Step]|].
 rewrite strict_cost by exact S;exact Cost.
Qed.

Lemma replace_tests {I J:Set} (R:@family cm I) n (f:J->I) w x y :
 admissible R -> closed R -> (forall j,same_tests (x j)(y j)) -> R n J f w x -> R n J f w y.
Proof.
 intros AR CR Tests X;apply CR;intros K g k u F i j s t S T P.
 pose proof (related_future _ _ _ _ R _ _ _ _ _ _ _ AR X F) as X'.
 eapply compare_trans;[apply compare_sym,Tests,S|].
 eapply compare_trans;[exact (P k u (access_here _ _) _ X')|apply Tests,T].
Qed.
Lemma tests_equal {I J:Set} (R:@family cm I) n (f:J->I) w x y :
 span R -> closed R -> R n J f w x -> (forall j,same_tests (x j)(y j)) -> equal R n f w x y.
Proof.
 intros SR CR D Tests. apply (replace_tests R n (compose f duplicates) (pull n duplicates w) (compose x duplicates)).
 - exact (proj1 SR).
 - exact CR.
 - intros [[] j];[apply Tests|intros k L s S;apply compare_refl].
 - apply (proj1(proj1 SR) _ _ _ _ _ D).
Qed.
Lemma tests_equal_right {I J:Set} (R:@family cm I) n (f:J->I) w x y :
 span R -> closed R -> R n J f w y -> (forall j,same_tests (x j)(y j)) -> equal R n f w x y.
Proof.
 intros SR CR D Tests. apply equal_sym;[exact SR|].
 apply tests_equal;[exact SR|exact CR|exact D|].
 intros j k L s S;apply compare_sym,Tests,S.
Qed.

(* The value and computation-universal η laws follow the same extensional
   argument as function η. Their ambient worlds and their type parameters
   can differ across executions. *)
Definition eta_function A m := Lam A (App (ren_cm id id shift m) (var_vl 0)).
Definition eta_value_type m := TLamV (TAppV (ren_cm shift id id m) (var_vty 0)).
Definition eta_comp_type m := TLamC (TAppC (ren_cm id shift id m) (var_cty 0)).

Lemma run_eta_function L A m v : step L (App (eta_function A m) v) L (App m v).
Proof.
 replace (App m v) with (vsubst1 (App (ren_cm id id shift m)(var_vl 0)) v);
   [apply S_Beta|unfold vsubst1;cbn;asimpl;reflexivity].
Qed.
Lemma run_eta_value_type L m A : step L (TAppV (eta_value_type m) A) L (TAppV m A).
Proof.
 replace (TAppV m A) with (tsubstV (TAppV (ren_cm shift id id m)(var_vty 0)) A);
   [apply S_BetaV|unfold tsubstV;cbn;asimpl;reflexivity].
Qed.
Lemma run_eta_comp_type L m B : step L (TAppC (eta_comp_type m) B) L (TAppC m B).
Proof.
 replace (TAppC m B) with (tsubstC (TAppC (ren_cm id shift id m)(var_cty 0)) B);
   [apply S_BetaC|unfold tsubstC;cbn;asimpl;reflexivity].
Qed.
Lemma eta_arrow {I J:Set} (e:env I) n (f:J->I) w m A B (As:J->vty) :
 well_formed e -> C (TArr A B) e n J f w m ->
 equal (C (TArr A B) e) n f w m (fun j=>eta_function (As j)(m j)).
Proof.
 intros W D. apply (arrow_equality _ _ _ _ _ _ _ _ W D). intros K g k u F xs ys XY.
 pose proof (equal_domain _ _ _ _ _ (proj2 type_spans (TArr A B) _ _ W) D) as MM.
 pose proof (proj1 (arrow_equality _ _ _ _ _ _ _ _ W D) MM K g k u F xs ys XY) as E.
 pose proof (proj2 type_spans B I e W) as S.
 eapply equal_trans;[exact S|exact E|]. apply equal_sym;[exact S|].
 apply tests_equal_right; [exact S|apply type_closed,W| |].
 - apply (proj1 (equal_iff _ _ _ _ _ _ S)) in E as [X T]. exact (proj2(proj2 S) _ _ _ _ _ _ X T).
 - intro j;apply beta_tests;[intro L;apply run_eta_function|reflexivity].
Qed.
Lemma eta_allV {I J:Set} (e:env I) n (f:J->I) w m B :
 well_formed e -> C (TAllV B) e n J f w m ->
 equal (C (TAllV B) e) n f w m (fun j=>eta_value_type (m j)).
Proof.
 intros W D;apply (all_value_equality _ _ _ _ _ _ _ W D);intros K g k u F As r Sr.
 set (d:=addV r (project (compose f g) e)).
 assert (Wd:well_formed d) by (apply addV_wf;[exact Sr|apply project_wf,W]).
 pose proof (proj2 type_spans B K d Wd) as S. apply equal_sym;[exact S|].
 apply tests_equal_right;[exact S|apply type_closed,Wd|exact (D K g k u F As r (proj1 Sr) Sr)|].
 intro j;apply beta_tests;[intro L;apply run_eta_value_type|reflexivity].
Qed.
Lemma eta_allC {I J:Set} (e:env I) n (f:J->I) w m B :
 well_formed e -> C (TAllC B) e n J f w m ->
 equal (C (TAllC B) e) n f w m (fun j=>eta_comp_type (m j)).
Proof.
 intros W D;apply (all_comp_equality _ _ _ _ _ _ _ W D);intros K g k u F As r Sr Cr.
 set (d:=addC r (project (compose f g) e)).
 assert (Wd:well_formed d) by (apply addC_wf;[exact Sr|exact Cr|apply project_wf,W]).
 pose proof (proj2 type_spans B K d Wd) as S. apply equal_sym;[exact S|].
 apply tests_equal_right;[exact S|apply type_closed,Wd|exact (D K g k u F As r (proj1 Sr) (conj Sr Cr))|].
 intro j;apply beta_tests;[intro L;apply run_eta_comp_type|reflexivity].
Qed.
