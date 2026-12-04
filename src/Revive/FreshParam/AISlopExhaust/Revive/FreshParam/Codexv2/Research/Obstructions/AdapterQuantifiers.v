(* The split representation for the FPL wrapper on arbitrary computation
   types, internalized in the native higher-order sequent calculus. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Adapters AdapterSubstitution
    ContextPath WrapperSubst.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import
    Kernel Values Congruence Fusion Retraction.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions Require Import LogicalEvidence RetractionLogic.
Import ListNotations.
Open Scope prop_scope.

Inductive native_equations : axiom_family :=
| boundary_value_eq G D A v w : vequation G A v w -> native_equations G D (PEq A v w).
Definition thunk_map s d B := VThunk (adaptC s d B (Force (var_vl 0))).
Lemma thunk_map_typed s d B :
  plC B = true -> arrow (TU (viewC s B)) (TU (viewC d B)) (thunk_map s d B).
Proof.
  intro H. apply T_Thunk. eapply (proj2 adapters_typed);[exact H|apply T_Force,T_Var;reflexivity].
Qed.

Lemma run_thunk_map s d B v :
  runmap (thunk_map s d B) v = VThunk (adaptC s d B (Force v)).
Proof.
  unfold runmap,thunk_map. cbn [subst_vl].
  change (VThunk (comp (Close var_vty var_cty (fun _=>v)) (adaptC s d B (Force (var_vl 0)))) = VThunk (adaptC s d B (Force v))).
  rewrite (proj2 adapter_sub);[reflexivity|]. split;reflexivity.
Qed.

Lemma actual_section B Δ Φ : plC B=true ->
  fderiv native_equations [] Δ Φ
    (section (TU B) (thunk_map false true B) (thunk_map true false B)).
Proof.
  intro HB. apply F_AllVI,F_Axiom,boundary_value_eq. rewrite !run_thunk_map.
  set (Γ:=[TU B]). set (v:=var_vl 0).
  assert (Tv : FPL ∣ [] ∣ Γ ⊢v v : TU B) by (constructor;reflexivity).
  assert (M : FPL ∣ [] ∣ Γ ⊢c Force v : B) by (apply T_Force,Tv).
  assert (E : FPL ∣ [] ∣ Γ ⊢c adaptC false true B (Force v):trC B)
    by (exact (proj2 adapters_typed B false true [] Γ _ HB M)).
  eapply value_trans with (w:=VThunk (Force v)).
  - apply value_thunk. eapply transitivity_rule.
    + apply (adapt_comp_respects B true false Γ);[exact HB|]. apply evaluate.
      * apply T_Force,T_Thunk,E.
      * econstructor;[intros;apply S_Force|constructor].
    + eapply transitivity_rule;[apply (proj2 fusion B false true false Γ _ HB M)|].
      exact (proj2 units B Γ _ HB M).
  - exact (value_thunk_eta_under Γ B (TU B) v (var_vl 0) Tv ltac:(constructor;reflexivity)).
Qed.
Print Assumptions actual_section.

Lemma embed_empty G D F p :
  fderiv empty G D F p -> fderiv native_equations G D F p.
Proof. induction 1; eauto using fderiv; contradiction. Qed.

Definition private B := TU B.
Definition public B := TU (trC B).
Definition out B := thunk_map false true B.
Definition inward B := thunk_map true false B.

Theorem value_quantifier_directions B Φ : plC B=true ->
  (fderiv native_equations [] [pred (private B)] Φ
     (all_at (private B) (var_ltm 0) ⇒ all_after (public B) (inward B) (var_ltm 0))) /\
  (fderiv native_equations [] [pred (private B)] Φ
     (all_after (public B) (inward B) (var_ltm 0) ⇒ all_at (private B) (var_ltm 0))).
Proof.
  intro H. split.
  - apply embed_empty,universal_to_public. exact (thunk_map_typed true false B H).
  - eapply F_ImpE; [apply embed_empty,(universal_to_ordinary Φ _ _ _ (out B))|].
    + exact (thunk_map_typed false true B H).
    + apply actual_section,H.
Qed.

Theorem predicate_quantifier_directions B Φ : plC B=true ->
  (fderiv native_equations [] [LArrL (pred (public B)) LProp] Φ
     (predicates_agree (public B) (ker (public B) (private B) (inward B)) (var_ltm 0) ⇒
      private_predicates (public B) (private B) (inward B) (var_ltm 0) ⇒
      public_predicates (public B) (private B) (inward B) (var_ltm 0))) /\
  (fderiv native_equations [] [LArrL (pred (public B)) LProp] Φ
     (public_predicates (public B) (private B) (inward B) (var_ltm 0) ⇒
      private_predicates (public B) (private B) (inward B) (var_ltm 0))).
Proof.
  intro H. split.
  - eapply F_ImpE; [apply embed_empty,(public_predicate_intro _ _ _ (out B))|].
    + exact (thunk_map_typed true false B H).
    + exact (thunk_map_typed false true B H).
    + apply actual_section,H.
  - apply embed_empty,private_predicate_intro. exact (thunk_map_typed true false B H).
Qed.
Print Assumptions value_quantifier_directions.
Print Assumptions predicate_quantifier_directions.
