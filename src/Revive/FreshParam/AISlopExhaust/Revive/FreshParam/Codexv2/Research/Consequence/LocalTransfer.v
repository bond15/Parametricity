(* Contextual transfer with the fresh abstraction elaborated locally.
   The program-context conclusion uses the ordinary interface and the
   original FPL observations. Logical conservativity is the earlier theorem. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLLogic CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import AlgebraAdequacy.
From Revive.FreshParam.Codex.Abstraction.Conservativity Require Transfer.
From Revive.FreshParam.Codexv2.Research.Parametric Require LocalPrograms.
Import ListNotations.

Theorem transfer Γ B m n :
 Forall (fun A=>plV A=true) Γ -> plC B=true ->
 Γ ⊢PLc m : B -> Γ ⊢PLc n : B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B m n ->
 ctx_equiv FPL Γ (LocalPrograms.elabC true m) (LocalPrograms.elabC true n) B.
Proof.
 intros HG HB M N D.
 eapply ctx_equiv_trans; [apply LocalPrograms.elaboration, (proj2 embed_typed _ _ _ _ M)|].
 eapply ctx_equiv_trans; [apply (Transfer.literal _ _ _ _ HG HB M N D)|].
 apply ctx_equiv_sym, LocalPrograms.elaboration, (proj2 embed_typed _ _ _ _ N).
Qed.
Print Assumptions transfer.
