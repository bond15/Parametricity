(* A locally fresh formula is an FPL assertion at the same public sorts.
   Interpret native assertions after applying the native weakening equation
   under every binder. Uniform proofs are then ordinary allocator proofs. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLLogic CtxEquiv.
From Revive.FreshParam.Codexv2.Research.Parametric Require LocalPrograms Garbage.
From Revive.FreshParam.Codexv2.Research.Boundary Require DeadAllocation.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Literal FreshFormulas.
From Revive.FreshParam.Codexv2.Research.Consequence Require Linked.
Import ListNotations.

Definition assertion := FreshFormulas.fresh_formula.
Definition proves := FreshFormulas.normalized_proves Garbage.V.
Lemma erases_source : FreshFormulas.erases_source Garbage.V.
Proof. intros Γ v A T;exact (proj1 Garbage.fresh_is_literal _ _ _ _ T). Qed.

Theorem proof_translation Γ Δ Φ φ :
 Literal.pureG Γ -> Forall (fun t=>plL t=true) Δ ->
 Forall (fun h=>Γ ⨾ Δ ⊢ₗ h:LProp) Φ -> Γ ⨾ Δ ⊢ₗ φ:LProp ->
 Γ ⨾ Δ ⨾ Φ ⊩ φ -> proves Γ Δ (map assertion Φ) (assertion φ).
Proof. exact (FreshFormulas.transport _ _ _ _ _ erases_source). Qed.

Theorem translation_on_equalities Γ B m n :
 Literal.pureG Γ -> Γ ⊢PLc m:B -> Γ ⊢PLc n:B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B m n ->
 proves Γ [] [] (PEqC B (LocalPrograms.elabC true m) (LocalPrograms.elabC true n)).
Proof.
 intros G M N D. change (proves Γ [] (map assertion []) (assertion (PEqC B m n))).
 apply proof_translation;[exact G|constructor|constructor|apply L_Eq;constructor;assumption|exact D].
Qed.
Print Assumptions proof_translation.
Print Assumptions translation_on_equalities.

Theorem native_equality_sound Γ B m n :
 FPL ∣ [] ∣ Γ ⊢c m:B -> FPL ∣ [] ∣ Γ ⊢c n:B ->
 proves Γ [] [] (PEqC B m n) -> ctx_equiv FPL Γ m n B.
Proof.
 intros M N P. pose proof (DeadAllocation.contextually_sound _ _ _ M) as L.
 pose proof (DeadAllocation.contextually_sound _ _ _ N) as R.
 eapply ctx_equiv_trans;[exact L|]; eapply ctx_equiv_trans;[|apply ctx_equiv_sym,R].
 apply Linked.sound_formula_equation;[exact (proj1 (proj2 L))|exact (proj1 (proj2 R))|exact P].
Qed.
Corollary representation_independence Γ B m n :
 Literal.pureG Γ -> Γ ⊢PLc m:B -> Γ ⊢PLc n:B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B m n ->
 ctx_equiv FPL Γ (LocalPrograms.elabC true m) (LocalPrograms.elabC true n) B.
Proof.
 intros G M N D;apply native_equality_sound.
 - apply (proj2 (LocalPrograms.typed true)),(proj2 Literal.use_source),M.
 - apply (proj2 (LocalPrograms.typed true)),(proj2 Literal.use_source),N.
 - exact (translation_on_equalities _ _ _ _ G M N D).
Qed.
Print Assumptions native_equality_sound.
Print Assumptions representation_independence.
