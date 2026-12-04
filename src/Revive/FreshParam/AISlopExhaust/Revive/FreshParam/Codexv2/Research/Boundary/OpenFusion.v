(* All free variables are transformed in the opposite direction to the
   result. The component and environment fusion proofs meet at application
   of a single simultaneous substitution to the original, arbitrary term. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Adapters WrapperSubst
 OpenAdapters Reentry TTOpen Stacks AdapterSubstitution MixedBoundary.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Renaming
 Universal Congruence Patterns Values Fusion Environments.
Import ListNotations.
Definition old_shapes Γ k σ := forall i A,nth_error Γ i=Some A -> shaped A (σ (k+i)).
Definition pointwise s d Γ k σ τ := forall i A,nth_error Γ i=Some A ->
 τ(k+i)=converted s d A (σ(k+i)).
Lemma run_variables s d Γ : forall k σ, old_shapes Γ k σ ->
 exists τ, (forall j,j<k -> τ j=σ j) /\ pointwise s d Γ k σ τ /\
 forall m,pure_steps (instance σ (adapt_vars s d k Γ m)) (instance τ m).
Proof.
 induction Γ as [|A Γ IH];intros k σ HS.
 - exists σ. repeat split;intros;try reflexivity;[intros [|i] A E;discriminate|constructor].
 - destruct (IH (S k) σ ltac:(intros i X Hi;replace (S k+i) with (k+S i) by lia;apply (HS (S i) X Hi)))
     as (τ & P & G & R).
   set (x := converted s d A (τ k)). exists (replace_at k x τ).
   assert (H0:τ k=σ k) by (apply P;lia).
   assert (S0:shaped A (τ k)) by (rewrite H0;replace k with (k+0) at 1 by lia;apply (HS 0 A eq_refl)).
   split;[intros j Hj;unfold replace_at;rewrite (proj2 (Nat.eqb_neq j k) ltac:(lia));apply P;lia|].
   split.
   + intros [|i] X HX.
     * injection HX as <-. rewrite Nat.add_0_r /replace_at Nat.eqb_refl /x H0. reflexivity.
     * unfold replace_at;rewrite (proj2 (Nat.eqb_neq (k+S i) k) ltac:(lia)).
       replace (k+S i) with (S k+i) by lia;apply G,HX.
   + intros m;cbn [adapt_vars];eapply pure_comp;[apply R|]. unfold adapt_var.
     eapply pure_comp;[exact (ready s d A (environment τ) (var_vl k) id_fixed S0 _)|].
     rewrite comp_swap;constructor.
Qed.
Lemma map_shapes Γ s σ : envshape (map (viewV s) Γ) σ -> old_shapes Γ 0 σ.
Proof.
 intros H i A E;apply (proj2 (shaped_view A s (σ i))).
 apply (H i (viewV s A)). now rewrite nth_error_map E.
Qed.
Lemma output_shapes Γ s d σ τ : envshape (map (viewV s) Γ) σ -> pointwise s d Γ 0 σ τ ->
 envshape (map (viewV d) Γ) τ.
Proof.
 intros H E i A HA;rewrite nth_error_map in HA;destruct (nth_error Γ i) as [D|] eqn:HD;try discriminate;injection HA as <-.
 apply (proj1 (shaped_view D d (τ i))). rewrite (E i D HD). apply converted_shape;exact (map_shapes _ _ _ H i D HD).
Qed.
Lemma output_types Γ s d Δ σ τ :
 Forall (fun A=>plV A=true) Γ -> envshape (map (viewV s) Γ) σ ->
 envtype (map (viewV s) Γ) Δ σ -> pointwise s d Γ 0 σ τ -> envtype (map (viewV d) Γ) Δ τ.
Proof.
 intros HG S V E i A HA;rewrite nth_error_map in HA;destruct (nth_error Γ i) as [D|] eqn:HD;try discriminate;injection HA as <-.
 rewrite (E i D HD). apply converted_typed.
 - rewrite List.Forall_forall in HG. apply HG. eapply nth_error_In,HD.
 - exact (map_shapes _ _ _ S i D HD).
 - apply (V i (viewV s D)). now rewrite nth_error_map HD.
Qed.

Lemma run_boundary s d Γ B m σ : envshape (map (viewV d) Γ) σ ->
 exists τ,pointwise d s Γ 0 σ τ /\
 pure_steps (instance σ (cross_program s d Γ B m)) (adaptC s d B (instance τ m)).
Proof.
 intros HS. destruct (run_variables d s Γ 0 σ (map_shapes _ _ _ HS)) as (τ & _ & P & R).
 exists τ;split;[exact P|]. unfold cross_program.
 specialize (R (adaptC s d B m)). unfold instance in *;rewrite (proj2 adapter_sub _ _ _ (environment τ) _ id_fixed) in R. exact R.
Qed.

Theorem open_fusion s mid d Γ B m : Forall (fun A=>plV A=true) Γ -> plC B=true ->
 FPL ∣ [] ∣ map (viewV s) Γ ⊢c m : viewC s B ->
 equation (map (viewV d) Γ) (viewC d B)
  (cross_program mid d Γ B (cross_program s mid Γ B m)) (cross_program s d Γ B m).
Proof.
 intros HG HB HM.
 pose proof (cross_typed s mid Γ B m HG HB HM) as HI.
 pose proof (cross_typed mid d Γ B _ HG HB HI) as HO.
 pose proof (cross_typed s d Γ B m HG HB HM) as HF.
 apply shape_environment;[exact HO|exact HF|]. intros Δ σ Vσ Sσ.
 destruct (run_boundary mid d Γ B (cross_program s mid Γ B m) σ Sσ) as (τ & Hτ & Out).
 pose proof (output_shapes Γ d mid σ τ Sσ Hτ) as Sτ.
 pose proof (output_types Γ d mid Δ σ τ HG Sσ Vσ Hτ) as Vτ.
 destruct (run_boundary s mid Γ B m τ Sτ) as (υ & Hυ & In).
 pose proof (output_types Γ mid s Δ τ υ HG Sτ Vτ Hυ) as Vυ.
 destruct (run_boundary s d Γ B m σ Sσ) as (ω & Hω & Single).
 eapply transitivity_rule;[eapply evaluate;[eapply type_instance;eassumption|exact Out]|].
 eapply transitivity_rule;[apply adapt_comp_respects;[exact HB|];eapply evaluate;[eapply type_instance;eassumption|exact In]|].
 eapply transitivity_rule;[apply (proj2 fusion B);[exact HB|eapply type_instance;eassumption]|].
 eapply transitivity_rule;[|apply symmetry_rule;eapply evaluate;[eapply type_instance;eassumption|exact Single]].
 apply adapt_comp_respects;[exact HB|]. eapply (environment_equations _ _ _ HM).
 intros i A E;rewrite nth_error_map in E. destruct (nth_error Γ i) as [D|] eqn:HD;try discriminate;injection E as <-.
 rewrite (Hυ i D HD) (Hτ i D HD) (Hω i D HD).
 apply (proj1 fusion D).
 - rewrite List.Forall_forall in HG;apply HG;eapply nth_error_In,HD.
 - exact (map_shapes _ _ _ Sσ i D HD).
 - apply (Vσ i (viewV d D));now rewrite nth_error_map HD.
Qed.
Theorem open_wrapper_idempotent Γ B m : Forall (fun A=>plV A=true) Γ -> plC B=true ->
 FPL ∣ [] ∣ map trV Γ ⊢c m : trC B ->
 equation (map trV Γ) (trC B) (WG Γ B (WG Γ B m)) (WG Γ B m).
Proof.
 intros HG HB HT. pose proof (open_fusion true true true Γ B m HG HB HT) as E.
 rewrite -!public_program. exact E.
Qed.
Print Assumptions open_fusion.
Print Assumptions open_wrapper_idempotent.
