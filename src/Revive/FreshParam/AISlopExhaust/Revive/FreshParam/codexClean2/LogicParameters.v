(* Free logical parameters can occur inside the proof of an equation.
   Its endpoints are object terms, so instantiating the logical parameters
   leaves the conclusion unchanged. *)
From Stdlib Require Import List.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import PLLogic PLRules Derived Translate CtxEquiv.
From Revive.FreshParam.codexClean2 Require Import Main.
Import ListNotations.

Local Fixpoint truth_at (τ : lty) : ltm := match τ with
| LProp => PEq TBool VTru VTru
| LArrV A σ => LLamV A (truth_at σ)
| LArrL ρ σ => LLamL ρ (truth_at σ)
end.

Local Lemma truth_typed τ : plL τ = true -> forall Γ Δ, Γ ⨾ Δ ⊢ₗ truth_at τ : τ.
Proof.
  induction τ; cbn; intros pure Γ Δ.
  - constructor; constructor.
  - apply Bool.andb_true_iff in pure as [dom cod]; constructor; auto.
  - apply Bool.andb_true_iff in pure as [dom cod]; constructor; auto.
Qed.

Lemma discharge Γ Δ A v w : Forall (fun τ => plL τ = true) Δ ->
  Γ ⨾ Δ ⨾ [] ⊩ PEq A v w -> Γ ⨾ [] ⨾ [] ⊩ PEq A v w.
Proof.
  induction 1 as [|τ Δ pure typed IH]; intros derivation; [exact derivation|].
  apply IH. apply D_AllLI with (Φ:=[]) in derivation.
  pose proof (D_AllLE Γ Δ [] τ (PEq A v w) (truth_at τ) derivation
    (truth_typed τ pure Γ Δ)) as instance.
  unfold instP_ltm in instance; cbn in instance; asimpl in instance; exact instance.
Qed.

Section transfer.
Variables (Γ : list vty) (Δ : list lty).
Hypothesis terms : Forall (fun A => plV A = true) Γ.
Hypothesis parameters : Forall (fun τ => plL τ = true) Δ.

Theorem computations B m n : plC B = true -> Γ ⊢PLc m : B -> Γ ⊢PLc n : B ->
  Γ ⨾ Δ ⨾ [] ⊩ PEqC B m n ->
  (Γ ⊢FPL m ≅ n : B) /\
  (map trV Γ ⊢FPL WG Γ B (trc m) ≅ WG Γ B (trc n) : trC B).
Proof.
  intros pure M N derivation.
  pose proof (discharge _ _ _ _ _ parameters derivation) as equation.
  split; [apply Main.literal | apply Main.wrapped]; assumption.
Qed.

Theorem values A v w : plV A = true -> Γ ⊢PLv v : A -> Γ ⊢PLv w : A ->
  Γ ⨾ Δ ⨾ [] ⊩ PEq A v w ->
  ctx_equiv_v FPL Γ v w A /\
  (map trV Γ ⊢FPL WG Γ (FTy A) (trc (ret A v)) ≅ WG Γ (FTy A) (trc (ret A w)) : trC (FTy A)).
Proof.
  intros pure V W derivation.
  pose proof (discharge _ _ _ _ _ parameters derivation) as equation.
  split; [apply Main.literal_values | apply Main.wrapped_values]; assumption.
Qed.
End transfer.

Print Assumptions computations.
Print Assumptions values.
