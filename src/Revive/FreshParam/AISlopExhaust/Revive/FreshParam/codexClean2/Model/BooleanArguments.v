(* Boolean argument types preserve representability of admissible
   computation relations. The two branches furnish two independent
   witnesses at the missing runs of a function tuple. *)
From Stdlib Require Import List.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import Syntax OpSem.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Families Reindex Edges Endpoint Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality EndpointLaws RelatedFixpoints PredicateSpans AdmissiblePredicates.
Import ListNotations.
Definition bit (b:bool) := if b then VTru else VFls.
Definition booleans I : @family vl I := fun n J f w x=>exists b,forall j,x j=bit b.
Definition functions {I}(P:@family cm I) := arrow (booleans I) P.
Definition call {J:Set} (b:bool)(ms:J->cm) := fun j=>App(ms j)(bit b).
Definition arrows {I}(D:predicate cm I) : predicate cm I := fun n J f w x y=>forall b,D n J f w (call b x)(call b y).
Lemma boolean_span I : span (booleans I).
Proof.
 split;[split;[intros n J f w x (b & H) K g;exists b;intro i;apply H|]|].
 - split;[intros n J f w u x F H;exact H|intros n J f w x H;exact H].
 - split;[intros n J f w x y E (b & H);exists b;intro i;rewrite <-E;apply H|].
   intros n J f w x y (b & H) E;exists b;intro i;destruct (E i) as [a V].
   pose proof (V true) as R;pose proof (V false) as L;cbn [pair] in R,L;rewrite R,<-L;apply H.
Qed.
Lemma at_bit {I J:Set}(P:@family cm I) n (f:J->I) w xs b :
 functions P n J f w xs ->P n J f w (call b xs).
Proof. intro X;apply now in X;apply (X (constant(bit b)));exists b;reflexivity. Qed.
Lemma all_bits {I J:Set}(P:@family cm I) n (f:J->I) w xs :
 span P ->(forall b,P n J f w (call b xs)) -> functions P n J f w xs.
Proof.
 intros SP H K g k u F vs [b V]. eapply (proj1(proj2 SP));[|exact (related_future _ _ _ _ _ _ _ _ _ _ _ _ (proj1 SP) (H b) F)].
 intro j;unfold call,compose;rewrite V;reflexivity.
Qed.
Lemma at_coordinate {I J:Set}(P:@family cm I) n (f:J->I) w j a a' b :
 pointwise P -> at_index(functions P) n J f w j a a' -> at_index P n J f w j (App a (bit b))(App a' (bit b)).
Proof.
 intros PP H;unfold at_index in *;apply (at_bit _ _ _ _ _ b) in H.
 eapply PP;[|exact H];intros [];reflexivity.
Qed.
Lemma arrows_stable {I}(P Q:@family cm I)(D:predicate cm I):span P->span Q->stable P Q D -> stable (functions P)(functions Q)(arrows D).
Proof.
 intros SP SQ SD;constructor.
 - intros n J f w x y H K g b;exact (pred_pull SD _ _ _ _ _ _ (H b) K g).
 - intros n J f w x y H k u A b;exact (pred_access SD _ _ _ _ _ _ (H b) k u A).
 - intros n J f w x y x' y' X Y Ex Ey H b.
   eapply(pred_respects SD _ _ _ _ (call b x)(call b y));[apply at_bit,X|apply at_bit,Y| | |apply H].
   + intro j;apply (at_coordinate _ _ _ _ _ _ _ _ (proj1(proj2 SP)) (Ex j)).
   + intro j;apply (at_coordinate _ _ _ _ _ _ _ _ (proj1(proj2 SQ)) (Ey j)).
Qed.
Lemma local_domain {I J:Set}(P:@family cm I) n (f:J->I) w z :
 computation P->(J->P n J f w z)->P n J f w z.
Proof.
 intros [SP C] H;apply C;intros K g k u F i j s t A B T;apply (closure_intro P (proj1 SP) _ _ _ _ _ (H(g i)) K g k u F i j s t A B T).
Qed.
Lemma call_tests {I}(R S:@family cm I) b:
 (forall n J f w z,R n J f w z->S n J f w (call b z))->
 forall n J f w z,throughout (local_tests R) n J f w z->throughout (local_tests S) n J f w (call b z).
Proof.
 intros Acts n J f w z H K g k u F i j s t St Tt Test.
 apply (H K g k u F i j (argument (bit b)::s)(argument (bit b)::t));[constructor;[exact Logic.I|exact St]|constructor;[exact Logic.I|exact Tt]|].
 intros l v G z' Z;exact (Test l v G _ (Acts l K (compose f g) v z' Z)).
Qed.
Lemma pasted_call {I}(P Q:@family cm I)(D:predicate cm I) n J f w z b:
 pasted (functions P)(functions Q)(arrows D) n J f w z->pasted P Q D n J f w (call b z).
Proof.
 intros [[X Mono]|[[Y Mono]|(x & y & X & Y & E & Shape)]].
 - left;split;[apply at_bit,X|exact Mono].
 - right;left;split;[apply at_bit,Y|exact Mono].
 - right;right;exists (call b x),(call b y);split;[apply at_bit,X|]. split;[apply at_bit,Y|].
   split;[apply E|intro j;unfold call;rewrite Shape;unfold select;destruct (fst(f j));reflexivity].
Qed.
Definition dispatch yes no := Lam TBool (RecB (var_vl 0) (ren_cm id id shift yes)(ren_cm id id shift no)).
Lemma drop_binding m v : vsubst1 (ren_cm id id shift m) v=m.
Proof. unfold vsubst1;rewrite renSubst_cm;apply instId'_cm || apply idSubst_cm;reflexivity. Qed.
Lemma run_dispatch a b t :same_tests (App(dispatch a b)(bit t))(if t then a else b).
Proof.
 apply silent_tests;intro h;destruct t.
 all:eapply path_more with (c:=0);[apply S_Beta|];cbn [vsubst1 subst_cm subst_vl scons bit dispatch].
 - change (path h (RecB VTru (vsubst1 (ren_cm id id shift a) VTru) (vsubst1 (ren_cm id id shift b) VTru)) 0 h a);rewrite !drop_binding.
   eapply path_more with (c:=0);[apply S_RecTrue|constructor].
 - change (path h (RecB VFls (vsubst1 (ren_cm id id shift a) VFls) (vsubst1 (ren_cm id id shift b) VFls)) 0 h b);rewrite !drop_binding.
   eapply path_more with (c:=0);[apply S_RecFalse|constructor].
Qed.

Lemma same_observation m : same_tests m m.
Proof. intros k h s S;apply compare_refl. Qed.
Lemma same_observation_sym m p :same_tests m p ->same_tests p m.
Proof. intros T k h s S;apply compare_sym,T,S. Qed.
Lemma complete_two_cases {I J:Set}(P Q:@family cm I)(D:predicate cm I) n (f:J->bool*I) w (z:J->cm) :
 computation P->computation Q->stable P Q D->
 witnesses P Q D n f w (call true z) ->witnesses P Q D n f w (call false z)->
 witnesses (functions P)(functions Q)(arrows D) n f w z.
Proof.
 intros [SP CP][SQ CQ] SD (xt & yt & Pt & Qt & Dt & E1) (xf & yf & Pf & Qf & Df & E0).
 set (xs:=fun i=>if fst(f i) then dispatch(xt i)(xf i) else z i).
 set (ys:=fun i=>if fst(f i) then z i else dispatch(yt i)(yf i)).
 set (left:=fun b:bool=>if b then xt else xf). set (right:=fun b:bool=>if b then yt else yf).
 assert (SameL:forall b j,same_tests (left b j)(call b xs j)).
 { intros b j;unfold xs,left,call. destruct (fst(f j)) eqn:Side.
   - apply same_observation_sym. destruct b;apply (run_dispatch (xt j)(xf j)).
   - pose proof (E1 j) as S1;pose proof (E0 j) as S0;unfold select,call in S1,S0;rewrite Side in S1,S0.
     destruct b;[rewrite S1|rewrite S0];apply same_observation. }
 assert (SameR:forall b j,same_tests (right b j)(call b ys j)).
 { intros b j;unfold ys,right,call. destruct (fst(f j)) eqn:Side.
   - pose proof (E1 j) as S1;pose proof (E0 j) as S0;unfold select,call in S1,S0;rewrite Side in S1,S0.
     destruct b;[rewrite S1|rewrite S0];apply same_observation.
   - apply same_observation_sym. destruct b;apply (run_dispatch (yt j)(yf j)). }
 assert (DL:forall b,P n J (compose snd f) w (left b)) by (intros [];assumption).
 assert (DR:forall b,Q n J (compose snd f) w (right b)) by (intros [];assumption).
 exists xs,ys;split.
 - apply all_bits;[exact SP|]. intro b;eapply replace_tests;[apply SP|exact CP|apply SameL|apply DL].
 - split.
   + apply all_bits;[exact SQ|]. intro b;eapply replace_tests;[apply SQ|exact CQ|apply SameR|apply DR].
   + split;[|intro i;unfold xs,ys,select;destruct(fst(f i));reflexivity].
     intro b;eapply(pred_respects SD _ _ _ _ (left b)(right b));[apply DL|apply DR| | |destruct b;assumption].
     * apply (proj2(proj1 (equal_iff P _ _ _ _ _ SP) (tests_equal P _ _ _ _ _ SP CP (DL b)(SameL b)))).
     * apply (proj2(proj1 (equal_iff Q _ _ _ _ _ SQ) (tests_equal Q _ _ _ _ _ SQ CQ (DR b)(SameR b)))).
Qed.

Lemma mono_functions {I J:Set}(P Q:@family cm I)(D:predicate cm I) n (f:J->bool*I) w z b:
 computation P ->computation Q -> (forall j,fst(f j)=b) ->
 (forall a,pasted P Q D n J f w (call a z)) ->functions (if b then Q else P) n J (compose snd f) w z.
Proof.
 intros HP HQ Mono H. apply all_bits;[destruct b;[apply HQ|apply HP]|]. intro a.
 eapply local_domain;[destruct b;assumption|]. intro j.
 exact(pasted_side P Q D _ _ _ _ _ j b (proj1(proj2(proj1 HP))) (proj1(proj2(proj1 HQ))) Mono (H a)).
Qed.
Theorem boolean_functions_closed {I}(P Q:@family cm I)(D:predicate cm I):
 computation P->computation Q ->admissible_relation P Q D->closed(pasted (functions P)(functions Q)(arrows D)).
Proof.
 intros HP HQ [SD [CD Local]] n J f w z H.
 assert (Call:forall b,pasted P Q D n J f w (call b z)).
 { intro b;apply CD;eapply (call_tests (pasted (functions P)(functions Q)(arrows D)) (pasted P Q D) b);[intros;apply pasted_call;assumption|exact H]. }
 assert (Left:(forall j,fst(f j)=false)->pasted (functions P)(functions Q)(arrows D) n J f w z).
 { intro L;left;split;[exact(mono_functions P Q D _ _ _ _ false HP HQ L Call)|exact L]. }
 assert (Right:(forall j,fst(f j)=true)->pasted (functions P)(functions Q)(arrows D) n J f w z).
 { intro R;right;left;split;[exact(mono_functions P Q D _ _ _ _ true HP HQ R Call)|exact R]. }
 destruct (Call true) as [[_ L]|[[_ R]|Y]];[apply Left,L|apply Right,R|].
 destruct (Call false) as [[_ L]|[[_ R]|N]];[apply Left,L|apply Right,R|].
 right;right;apply complete_two_cases;assumption.
Qed.
Lemma boolean_functions_typed {I}(P:@family cm I):computation P -> computation(functions P).
Proof.
 intros [SP CP];split;[apply arrow_span;[apply boolean_span|exact SP]|].
 intros n J f w z H;apply all_bits;[exact SP|];intro b;apply CP;eapply (call_tests (functions P) P b);[intros;apply at_bit;assumption|exact H].
Qed.
Theorem boolean_arguments_admissible {I}(P Q:@family cm I)(D:predicate cm I):
 computation P ->computation Q ->admissible_relation P Q D ->
 admissible_relation (functions P)(functions Q)(arrows D).
Proof.
 intros HP HQ HD;split;[apply arrows_stable;[apply HP|apply HQ|apply HD]|].
 split;[apply boolean_functions_closed;assumption|].
 intros n J f w x y H b;apply(proj2(proj2 HD));intro j;apply (H j).
Qed.
Print Assumptions boolean_arguments_admissible.
