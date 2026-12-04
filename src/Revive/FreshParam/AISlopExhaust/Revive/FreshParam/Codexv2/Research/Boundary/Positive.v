(* Positive reindexing in product-pattern contexts.  Splitting a CBPV
   product variable exposes its leaves without adding value projections. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate Derived CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Adapters WrapperSubst Stacks ContextPath.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Universal
 Patterns Congruence Values Fusion Retraction Environments OpenFusion.
Import ListNotations.
Definition atom A := match A with TProd _ _ => False | _ => True end.
Fixpoint leaves A := match A with TProd X Y=>leaves Y ++ leaves X | _=>[A] end.
Definition pattern_context Γ := Forall atom Γ.
Lemma leaf_atoms A : pattern_context (leaves A).
Proof. induction A;cbn;try solve [repeat constructor]. apply Forall_app;auto. Qed.
Lemma atom_value_at h Γ A v : pattern_context Γ -> FPL ∣ h ∣ Γ ⊢v v:A -> shaped A v.
Proof.
 revert A;induction v;intros A0 G H;inversion H;subst;try exact I;cbn.
 - match goal with T : nth_error Γ _ = Some A0 |- _ => apply nth_error_In in T;
   rewrite /pattern_context List.Forall_forall in G;specialize (G _ T);destruct A0;cbn in *;tauto end.
 - split;[eapply IHv1|eapply IHv2];eassumption.
Qed.
Lemma atom_value Γ A v : pattern_context Γ -> FPL ∣ [] ∣ Γ ⊢v v:A -> shaped A v.
Proof. apply atom_value_at. Qed.
Lemma substitution_shapes Γ A v : FPL ∣ [] ∣ Γ ⊢v v:A -> forall σ, envshape Γ σ -> shaped A (value (environment σ) v).
Proof.
 revert A;induction v;intros T H σ G;inversion H;subst;try exact I.
 - eapply G;eassumption.
 - split;[eapply IHv1|eapply IHv2];eassumption.
Qed.
Lemma value_typed_instance Γ Δ A v σ : envtype Γ Δ σ -> FPL ∣ [] ∣ Γ ⊢v v:A ->
 FPL ∣ [] ∣ Δ ⊢v value (environment σ) v:A.
Proof.
 intros R H;pose proof (proj1 (typed_subst FPL) _ _ _ _ H var_vty var_cty σ Δ (okS_id FPL)) as T.
 rewrite instId'_vty in T;apply T;intros i D E;rewrite instId'_vty;exact (R i D E).
Qed.
Definition lift_cont k := ren_cm id id (up_ren unscoped.shift) k.
Definition compose_value s mid d A v k := adaptV s mid A v (adaptV mid d A (var_vl 0) (lift_cont k)).
Lemma lift_cont_typed Γ A T B k : FPL ∣ [] ∣ A::Γ ⊢c k:B -> FPL ∣ [] ∣ A::T::Γ ⊢c lift_cont k:B.
Proof. intro H;eapply (typed_cren FPL [] (A::Γ));[intros [|i];reflexivity|exact H]. Qed.
Lemma compose_value_typed Γ s mid d A v k B : plV A=true -> FPL ∣ [] ∣ Γ ⊢v v:viewV s A ->
 FPL ∣ [] ∣ viewV d A::Γ ⊢c k:B -> FPL ∣ [] ∣ Γ ⊢c compose_value s mid d A v k:B.
Proof. intros P T H;eapply (proj1 adapters_typed);[exact P|exact T|]. eapply (proj1 adapters_typed);[exact P|constructor;reflexivity|apply lift_cont_typed,H]. Qed.
Lemma consume_middle ζ v w k : comp (push (push ζ v) w) (lift_cont k) = comp (push ζ w) k.
Proof. unfold lift_cont,comp;rewrite renSubst_cm;apply ext_cm;intros [|i];reflexivity. Qed.
Theorem positive_fusion s mid d Γ A v k B : plV A=true -> FPL ∣ [] ∣ Γ ⊢v v:viewV s A ->
 FPL ∣ [] ∣ viewV d A::Γ ⊢c k:B -> equation Γ B (compose_value s mid d A v k) (adaptV s d A v k).
Proof.
 intros P T H. pose proof (compose_value_typed _ _ mid _ _ _ _ _ P T H) as Tleft.
 pose proof (proj1 adapters_typed _ _ _ _ _ _ _ _ P T H) as Tright.
 apply shape_environment;[exact Tleft|exact Tright|]. intros Δ σ V Sh.
 set (x:=value (environment σ) v). assert (X:shaped A x).
 { apply (proj2 (shaped_view A s x));apply (substitution_shapes _ _ _ T σ Sh). }
 pose proof (value_typed_instance _ _ _ _ _ V T) as Tx.
 set (y:=converted s mid A x). set (z:=converted mid d A y). set (u:=converted s d A x).
 assert (R:pure_steps (instance σ (compose_value s mid d A v k)) (instance (scons z σ) k)).
 { unfold compose_value;eapply pure_comp;[eapply (ready s mid A (environment σ) v id_fixed X)|].
   eapply pure_comp;[apply (ready mid d A (push (environment σ) y) (var_vl 0) id_fixed (converted_shape s mid A x X))|].
   rewrite consume_middle;constructor. }
 assert (S:pure_steps (instance σ (adaptV s d A v k)) (instance (scons u σ) k)) by
    (apply (ready s d A (environment σ) v id_fixed X)).
 eapply transitivity_rule;[eapply evaluate;[eapply type_instance;eassumption|exact R]|].
 eapply transitivity_rule;[|apply symmetry_rule;eapply evaluate;[eapply type_instance;eassumption|exact S]].
 eapply environment_equations;[exact H|]. intros [|i] D E;cbn in E.
 - injection E as <-;apply (proj1 fusion A);assumption.
 - apply value_refl;exact (V i D E).
Qed.
Theorem positive_unit Γ A v B k : plV A=true -> FPL ∣ [] ∣ Γ ⊢v v:A -> FPL ∣ [] ∣ A::Γ ⊢c k:B ->
 equation Γ B (adaptV false false A v k) (vsubst1 k v).
Proof.
 intros P T H;pose proof (proj1 adapters_typed A false false [] Γ v k B P T H) as Tleft.
 pose proof (typed_vsubst1 FPL [] Γ A k B v H T) as Tright.
 apply shape_environment;[exact Tleft|exact Tright|]. intros Δ σ V Sh.
 set (x:=value (environment σ) v);assert (X:shaped A x) by (apply (substitution_shapes _ _ _ T σ Sh)).
 pose proof (value_typed_instance _ _ _ _ _ V T) as Tx.
 eapply transitivity_rule;[eapply evaluate;[eapply type_instance;eassumption|apply (ready false false A (environment σ) v id_fixed X)]|].
 unfold instance;rewrite comp_sub1;apply (environment_equations (A::Γ) k B H Δ (scons (converted false false A x) σ) (scons x σ)).
 intros [|i] D E;cbn in E;[injection E as <-;apply (proj1 units A);assumption|apply value_refl;exact (V i D E)].
Qed.
Corollary positive_section Γ A v B k : plV A=true -> FPL ∣ [] ∣ Γ ⊢v v:A -> FPL ∣ [] ∣ A::Γ ⊢c k:B ->
 equation Γ B (compose_value false true false A v k) (vsubst1 k v).
Proof. intros P T H;eapply transitivity_rule;[eapply positive_fusion|eapply positive_unit];assumption. Qed.
Print Assumptions positive_section.
