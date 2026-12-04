(* Two judgments at the ordinary interface: uniform assertions about the
   abstract allocator, and equations after linking the concrete allocator.
   Both have syntactic proofs. All clients are native FPL contexts. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules CtxEquiv OblTests Translate.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Parametric Require Local FreshMatch Captured.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Literal.
From Revive.FreshParam.Codexv2.Research.Boundary Require Kernel.
From Revive.FreshParam.Codexv2.Research.Consequence Require RawLogic RawImports Nominal Paper.
Import ListNotations.

Inductive equation : list vty -> cty -> cm -> cm -> Prop :=
| uniform Γ B m n : Γ ⊢Fc m:B -> Γ ⊢Fc n:B -> RawLogic.proves Γ [] [] (PEqC B m n) -> equation Γ B m n
| native Γ B m n : Nominal.equation Γ B m n -> equation Γ B m n
| symmetric Γ B m n : equation Γ B m n -> equation Γ B n m
| transitive Γ B m n k : equation Γ B m n -> equation Γ B n k -> equation Γ B m k
| context Γ B m n C K D : equation Γ B m n -> FPL ∣ Γ ⊢ B ⇝c C : K ⊢ D -> equation K D (cplug C m) (cplug C n).
Theorem sound Γ B m n : equation Γ B m n -> ctx_equiv FPL Γ m n B.
Proof. induction 1;eauto using RawLogic.sound,Nominal.sound,ctx_equiv_sym,ctx_equiv_trans,ctx_equiv_cong. Qed.

Theorem translate Γ B m n : pureG Γ -> Γ ⊢PLc m:B -> Γ ⊢PLc n:B ->
 Γ ⨾ [] ⨾ [] ⊩ PEqC B m n -> equation Γ B m n.
Proof.
 intros G M N D;apply uniform;[apply (proj2 Literal.use_source),M|apply (proj2 Literal.use_source),N|].
 apply RawLogic.translate;[exact G|constructor|constructor|apply L_Eq;constructor;assumption|exact D].
Qed.
Theorem export Γ B p q m n : pureG Γ -> plC B=true ->
 Paper.represents Γ B p m -> Paper.represents Γ B q n -> equation Γ B m n ->
 ctx_equiv FPL (map trV Γ) (WG Γ B p) (WG Γ B q) (trC B).
Proof. intros G BT M N D;eapply Paper.public_equivalence;[apply pure_members,G|exact BT|exact M|exact N|apply sound,D]. Qed.
Theorem wrapped_transfer Γ B m n : pureG Γ -> Γ ⊢PLc m:B -> Γ ⊢PLc n:B ->
 Γ ⨾ [] ⨾ [] ⊩ PEqC B m n ->
 ctx_equiv FPL (map trV Γ) (WG Γ B (trc m)) (WG Γ B (trc n)) (trC B).
Proof.
 intros G M N D;eapply export;[exact G|exact (proj2 type_of_source _ _ _ _ M G)|apply Paper.source_rep,M|apply Paper.source_rep,N|exact (translate _ _ _ _ G M N D)].
Qed.
Theorem captured_key : equation [TCase TBool] (TAllV TObs) (Local.seal eqB) (TLamV (Halt VFls)).
Proof. apply native,Nominal.captured_key. Qed.
Theorem miss Γ A B z yes no : Γ ⊢Fv z:TOSum -> A::TCase A::Γ ⊢Fc yes:B -> TCase A::Γ ⊢Fc no:B ->
 equation Γ B (New A (FreshMatch.inspect true z yes no)) (New A no).
Proof. intros;apply native,Nominal.apart;assumption. Qed.
Print Assumptions sound.
Print Assumptions wrapped_transfer.
Print Assumptions captured_key.
