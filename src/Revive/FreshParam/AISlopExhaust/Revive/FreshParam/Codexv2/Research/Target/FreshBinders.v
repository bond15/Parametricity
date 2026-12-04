(* Fresh names for different coordinates may inhabit different types. The
   branch premises live in a common larger heap. Each separately run
   allocation is embedded in that heap at its designated fresh name. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import Testing Staging.
From Revive.FreshParam.Codexv2.Research.Target Require Import FreshTests Admissible.
Import ListNotations.

Lemma fixed_stack L k f : supported_stack L k -> fixes L f ->
  forall m, atomsC f (execute k m) = execute k (atomsC f m).
Proof.
  intros E F. induction E as [|a k A K IH]; intros m; cbn; auto.
  rewrite IH, atoms_perform; [reflexivity|].
  destruct a; try exact I. apply A,F.
Qed.

Lemma fresh_embedding L A K j :
  length L <= j < length K ->
  exists f, injective f /\ fixes L f /\ future f (L++[A]) K /\ f (length L)=j.
Proof.
  intros H. set (h:=fun i => if i <? length L then i else j).
  set (f:=continue_names (length (L++[A])) (length K) h).
  exists f. assert (len:length (L++[A])=S (length L)) by (rewrite length_app;cbn;lia).
  split.
  - apply continue_injective.
    + intros i E. rewrite len in E. unfold h;split_tests;lia.
    + intros i q E E' G. rewrite len in E,E'. unfold h in G;split_tests;lia.
  - split.
    + intros i E. unfold f,continue_names,h;rewrite len;split_tests;lia.
    + split;[apply continue_future|]. unfold f,continue_names,h;rewrite len;split_tests;lia.
Qed.

Theorem fresh_choice_observation L A M K j k :
  supported_stack L k -> supported_c L M -> length L <= j < length K ->
  observe L K (execute k (New A M)) (execute k (vsubst1 M (VName j))).
Proof.
  intros Sk SM Hj. set (J:=L++[A]).
  set (body:=vsubst1 M (VName (length L))).
  assert (grow:length L <= length J) by (unfold J;rewrite length_app;cbn;lia).
  assert (Snew:supported_c L (New A M)) by (intros f F;cbn;rewrite (SM f F);reflexivity).
  assert (SB:supported_c J body).
  { intros f F. unfold body. rewrite atoms_vsubst1, (SM f); [cbn;rewrite F;[reflexivity|]|].
    - unfold J;rewrite length_app;cbn;lia.
    - intros i Hi;apply F;lia. }
  eapply obs_trans; [eapply (fresh_test_prefix k L (New A M) J body Sk Snew SB);
    refine (St_step _ _ _ _ _ _ (S_New L A M) (St_refl _ _))|].
  destruct (fresh_embedding L A K j Hj) as (f & inj & fixed & future_f & name).
  pose proof (replay_observations f J K (execute k body) inj future_f) as move.
  unfold body in move.
  rewrite (fixed_stack L k f Sk fixed), atoms_vsubst1, (SM f fixed) in move.
  cbn [atomsV] in move. now rewrite name in move.
Qed.

(* The same binder works at every arity, also when the chosen tags at
   different coordinates coincide. Their actual types matter when a
   client proves the common-heap premise. *)
Theorem adm_fresh_choices {I} (R:family I) w L K (A:I->vty) (body:I->cm) tag :
  admissible R w -> extends w L ->
  (forall i, supported_c L (body i)) ->
  extends L K -> (forall i,length L <= tag i < length K) ->
  R K (fun i=>vsubst1 (body i) (VName (tag i))) ->
  R L (fun i=>New (A i) (body i)).
Proof.
  intros Adm wL S LK T H. apply (Adm L wL). intros i j s t Hs Ht V.
  unfold agreement. eapply obs_trans; [apply fresh_choice_observation with (j:=tag i);auto|].
  eapply obs_trans; [exact (V K LK _ H)|]. apply obs_sym,fresh_choice_observation;auto.
Qed.

Definition selected (M N:cm) (index:bool) := if index then M else N.
Lemma adm_ext {I} (R:family I) w L x y : admissible R w -> extends w L ->
  (forall i,x i = y i) -> R L x -> R L y.
Proof.
  intros H wL E Rx. apply (H L wL). intros i j s t Hs Ht S.
  unfold agreement. rewrite <-!E. exact (S L (Nat.le_refl _) _ Rx).
Qed.
Theorem adm_fresh_pair R w L A B M N :
  admissible R w -> extends w L -> supported_c L M -> supported_c L N ->
  R (L++[A;B]) (selected (vsubst1 M (VName (length L)))
                           (vsubst1 N (VName (S (length L))))) ->
  R L (selected (New A M) (New B N)).
Proof.
  intros Adm wL SM SN H. set (K:=L++[A;B]).
  assert (LK:extends L K) by (unfold extends,K;rewrite length_app;cbn;lia).
  eapply (adm_ext R w L (fun i:bool => New (if i then A else B) (selected M N i)));
    [exact Adm|exact wL|intros [];reflexivity|].
  eapply (adm_fresh_choices R w L (L++[A;B]) _ _ (fun i:bool=>if i then length L else S (length L)));
    try assumption.
  - intros [];assumption.
  - intros [];rewrite length_app;cbn;lia.
  - eapply (adm_ext R w K);[exact Adm|unfold extends in *;lia| |exact H].
    intros [];reflexivity.
Qed.

Print Assumptions adm_fresh_choices.
Print Assumptions adm_fresh_pair.
