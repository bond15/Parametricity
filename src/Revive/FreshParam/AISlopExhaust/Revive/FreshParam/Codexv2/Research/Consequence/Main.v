(* The target judgment has native assertions with typed program
   representatives. All application domains and logical sorts are explicit.
   This file states proof translation and equational adequacy together. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Values Congruence.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import LocalPrograms.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require
 Language Literal FreshFormulas Marked Presentation TypedDisplay Native.
From Revive.FreshParam.Codexv2.Research.Consequence Require Realization.
Import ListNotations.

Definition assertion Γ Δ := Native.assertion schematic Γ Δ.
Definition proves {Γ Δ} (H:list (assertion Γ Δ)) p := TypedDisplay.sequent H p.
Definition translate {Γ Δ} p t := Native.source_statement Γ Δ p t.
Definition assumptions {Γ Δ} H := Native.source_hypotheses Γ Δ H.

Theorem proof_translation Γ Δ H p PG PD TH Tp : Γ ⨾ Δ ⨾ H ⊩ p ->
 proves (@assumptions Γ Δ H PG PD TH) (@translate Γ Δ p LProp PG PD Tp eq_refl).
Proof. apply Native.translate. Qed.

Theorem native_soundness Γ B m n (p:assertion Γ []) :
 TypedDisplay.display p=PEqC B m n -> proves [] p ->
 ctx_equiv FPL Γ m n B.
Proof.
 intros Surface D. pose proof (TypedDisplay.exhibits p) as E;rewrite Surface in E.
 pose proof (Marked.forget id Γ [] [] (TypedDisplay.interpretation p) D) as K.
 unfold FreshFormulas.normalized_proves in K;rewrite Presentation.leaves_identity in K.
 apply Realization.sound,Realization.programs.
 inversion E;subst.
 do 2 eexists;split;[eapply Realization.observe_rep;eassumption|].
 split;[eapply Realization.observe_rep;eassumption|].
 apply Realization.force_uniform;cbn [Marked.surfaces map] in K;rewrite H2;exact K.
Qed.

Theorem contextual_transfer Γ B m n :
 Literal.pureG Γ -> Γ ⊢PLc m:B -> Γ ⊢PLc n:B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B m n ->
 ctx_equiv FPL Γ (elabC true m) (elabC true n) B.
Proof.
 intros G M N D. assert (T:Γ ⨾ [] ⊢ₗ PEqC B m n:LProp) by (apply L_Eq;constructor;assumption).
 eapply (native_soundness _ _ _ _ (@translate Γ [] (PEqC B m n) LProp G (Forall_nil _) T eq_refl));[reflexivity|].
 exact (proof_translation _ _ _ _ G (Forall_nil _) (Forall_nil _) T D).
Qed.
Print Assumptions proof_translation.
Print Assumptions native_soundness.
Print Assumptions contextual_transfer.
