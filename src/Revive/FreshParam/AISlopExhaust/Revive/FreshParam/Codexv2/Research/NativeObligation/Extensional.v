(* Any related pair can be replaced independently by native contextually
   equal representatives. The tester implements the complete typed strict
   spine in a one-thunk program at the actual starting heap. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import FPLSubst OblTests.
From Revive.FreshParam.Codex.Operational Require Import Approximants FreshStacks.
From Revive.FreshParam.Codexv2.Research.Obstructions Require Import LogicalTags.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Observation.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import HeapAnswers Private StableRelations.
Import ListNotations.
Definition lift_frame f := match f with
 | argument x=>argument (ren_vl id id shift x)|value_type A=>value_type A|comp_type B=>comp_type B end.
Definition lift_stack k := map lift_frame k.
Definition tester k := apply_stack (lift_stack k) (Force (var_vl 0)).
Lemma typed_test h B k : stack_at h B k -> FPL ∣ h ∣ [TU B] ⊢c tester k:TObs.
Proof.
 intro S. unfold tester. assert (H:forall B' k',stack_at h B' k' -> forall m,
   FPL ∣ h ∣ [TU B] ⊢c m:B' -> FPL ∣ h ∣ [TU B] ⊢c apply_stack (lift_stack k') m:TObs).
 { intros B' k' U;induction U;intros m M;cbn [lift_stack map lift_frame apply_stack frame_apply].
   - exact M.
   - apply IHU;eapply T_App;[exact M|apply typed_wk,H].
   - apply IHU;apply T_TAppV;[exact I|exact M].
   - apply IHU;apply T_TAppC;[exact I|exact M]. }
 apply (H B k S),T_Force,T_Var;reflexivity.
Qed.
Lemma test_stack k m : test (tester k) m=apply_stack k (Force (VThunk m)).
Proof.
 unfold test,tester. assert (H:forall p,
 vsubst1 (apply_stack (lift_stack k) p) (VThunk m)=apply_stack k (vsubst1 p (VThunk m))).
 { induction k as [|f k T];intros p;cbn [lift_stack map apply_stack];[reflexivity|].
   rewrite T;f_equal. destruct f;cbn [lift_frame frame_apply];unfold vsubst1;cbn [subst_cm].
   - f_equal;rewrite renSubst_vl;apply idSubst_vl;reflexivity.
   - rewrite instId'_vty;reflexivity.
   - rewrite instId'_cty;reflexivity. }
 apply H.
Qed.
Lemma strict_sees_equal w B m n k :
 FPL ∣ w ∣ [] ⊢c m:B -> FPL ∣ w ∣ [] ⊢c n:B ->
 equal_at [] B m n w -> stack_at w B k ->
 forall o,reached w (apply_stack k m) o <-> reached w (apply_stack k n) o.
Proof.
 intros M N E T o. assert (Q:test_at [] B m n w B CHole (tester k)) by
 (split;[split;[constructor|apply typed_test,T]|split;assumption]).
 specialize (E w (future_id w) B CHole _ Q o).
 cbn [cplug] in E;rewrite !test_stack in E.
 now rewrite (head_prefix _ _ _ _ (stack_steps k _ _ _ _ (St_step _ _ _ _ _ _ (S_Force w m) (St_refl _ _))) o),
   (head_prefix _ _ _ _ (stack_steps k _ _ _ _ (St_step _ _ _ _ _ _ (S_Force w n) (St_refl _ _))) o) in E.
Qed.

Theorem respects_contextual_equality {label} B C (P:family label) (A:admissible B C P) w m m' n n' :
 let L:=left_heap label w in let R:=right_heap label w in
 FPL ∣ L ∣ [] ⊢c m:B -> FPL ∣ L ∣ [] ⊢c m':B ->
 FPL ∣ R ∣ [] ⊢c n:C -> FPL ∣ R ∣ [] ⊢c n':C ->
 equal_at [] B m m' L -> equal_at [] C n n' R -> P w m n -> P w m' n'.
Proof.
 cbn zeta;intros M M' N N' X Y E. destruct A as [G Sat];apply Sat.
 intros u U k l K J D o. destruct (stores w u U) as [[a A][b H]].
 assert (UL : LogicalTags.future (left_heap label w) (left_heap label u)) by (exists a;exact A).
 assert (UR : LogicalTags.future (right_heap label w) (right_heap label u)) by (exists b;exact H).
 rewrite <-(strict_sees_equal _ _ _ _ _ (typed_future _ _ _ _ _ UL M) (typed_future _ _ _ _ _ UL M')
    (equal_grows _ _ _ _ _ _ UL X) K o),
         <-(strict_sees_equal _ _ _ _ _ (typed_future _ _ _ _ _ UR N) (typed_future _ _ _ _ _ UR N')
    (equal_grows _ _ _ _ _ _ UR Y) J o).
 apply (D _ (now label u) _ _ (G w u U _ _ E) o).
Qed.
Print Assumptions respects_contextual_equality.
