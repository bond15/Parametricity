(* A proof about an unspecified allocator can be used after installing the
   native allocator. Native computation equalities are available after that
   installation. Keeping the two judgments tracks which laws are in scope. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLLogic CtxEquiv.
From Revive.FreshParam.Codexv2.Research.Boundary Require Kernel.
From Revive.FreshParam.Codexv2.Research.Parametric Require LocalPrograms.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Language Literal.
From Revive.FreshParam.Codexv2.Research.Consequence Require FreeAlgebra LocalEquations.
Import ListNotations.

Theorem sound_formula_equation Γ B m n :
 FPL ∣ [] ∣ Γ ⊢c m:B -> FPL ∣ [] ∣ Γ ⊢c n:B ->
 Language.proves Γ [] [] (PEqC B m n) -> ctx_equiv FPL Γ m n B.
Proof.
 intros M N H;destruct (Language.certificate _ _ _ _ H) as (p & q & P & Q & D).
 exact (FreeAlgebra.sound_certificate _ _ _ _ _ _ M N P Q D).
Qed.

Inductive equation : list vty -> cty -> cm -> cm -> Prop :=
| uniform Γ B m n : FPL ∣ [] ∣ Γ ⊢c m:B -> FPL ∣ [] ∣ Γ ⊢c n:B ->
    Language.proves Γ [] [] (PEqC B m n) -> equation Γ B m n
| native Γ B m n : Kernel.equation Γ B m n -> equation Γ B m n
| sym Γ B m n : equation Γ B m n -> equation Γ B n m
| trans Γ B m n p : equation Γ B m n -> equation Γ B n p -> equation Γ B m p
| congr Γ B m n C Δ D : equation Γ B m n -> FPL ∣ Γ ⊢ B ⇝c C : Δ ⊢ D ->
    equation Δ D (cplug C m) (cplug C n).

Theorem sound Γ B m n : equation Γ B m n -> ctx_equiv FPL Γ m n B.
Proof.
 induction 1;eauto using sound_formula_equation,Kernel.sound,ctx_equiv_sym,ctx_equiv_trans,ctx_equiv_cong.
Qed.

Theorem source_equation Γ B m n :
 Literal.pureG Γ -> Γ ⊢PLc m:B -> Γ ⊢PLc n:B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B m n ->
 equation Γ B m n.
Proof.
 intros G M N D. apply uniform;[apply (proj2 Literal.use_source),M|apply (proj2 Literal.use_source),N|].
 apply Literal.embed;[exact G|constructor|constructor| |exact D].
 apply L_Eq;constructor;assumption.
Qed.

Theorem locally_fresh Γ B m n :
 Literal.pureG Γ -> Γ ⊢PLc m:B -> Γ ⊢PLc n:B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B m n ->
 equation Γ B (LocalPrograms.elabC true m) (LocalPrograms.elabC true n).
Proof.
 intros G M N D. eapply trans;[apply native,LocalEquations.local_equation,M|].
 eapply trans;[exact (source_equation _ _ _ _ G M N D)|].
 apply sym,native,LocalEquations.local_equation,N.
Qed.
Print Assumptions sound.
Print Assumptions locally_fresh.
