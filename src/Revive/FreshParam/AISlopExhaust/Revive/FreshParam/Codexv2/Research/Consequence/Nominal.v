(* A modular native equational logic. Uniform specifications enter through
   Linked; freshness of an allocated key relative to an existing open sum
   enters through the native name model. Both rules can be used under any
   typed FPL program constructor. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv OblTests.
From Revive.FreshParam.Codex.Bridge Require Import Stacks.
From Revive.FreshParam.Codexv2.Research.Boundary Require Kernel Fusion.
From Revive.FreshParam.Codexv2.Research.Parametric Require FreshMatch Captured Local.
From Revive.FreshParam.Codexv2.Research.Consequence Require Linked Realization.
Import ListNotations.

Inductive equation : list vty -> cty -> cm -> cm -> Prop :=
| installed Γ B m n : Linked.equation Γ B m n -> equation Γ B m n
| apart Γ A B z yes no :
 FPL ∣ [] ∣ Γ ⊢v z:TOSum -> FPL ∣ [] ∣ A::TCase A::Γ ⊢c yes:B ->
 FPL ∣ [] ∣ TCase A::Γ ⊢c no:B ->
 equation Γ B (New A (FreshMatch.inspect true z yes no)) (New A no)
| symmetric Γ B m n : equation Γ B m n -> equation Γ B n m
| transitive Γ B m n k : equation Γ B m n -> equation Γ B n k -> equation Γ B m k
| congruent Γ B m n C Δ D : equation Γ B m n -> FPL ∣ Γ ⊢ B ⇝c C : Δ ⊢ D ->
   equation Δ D (cplug C m) (cplug C n).
Theorem sound Γ B m n : equation Γ B m n -> ctx_equiv FPL Γ m n B.
Proof.
 induction 1;eauto using Linked.sound,FreshMatch.miss,ctx_equiv_sym,ctx_equiv_trans,ctx_equiv_cong.
Qed.

Definition saved := VInj (var_vl 0) VTru.
Definition reduced := TLamV (New (var_vty 0)
 (FreshMatch.inspect true saved (Halt VTru) (Halt VFls))).
Lemma expose_test : Kernel.equation [TCase TBool] (TAllV TObs) (Local.seal eqB) reduced.
Proof.
 eapply (Kernel.context_rule _ _ _ _ (CTLamV (CNew (var_vty 0) CHole)));
   [|apply CT_TLamV,CT_New;[reflexivity|constructor]].
 apply Fusion.evaluate.
 - change (FPL ∣ [] ∣ Local.local_case::shiftV [TCase TBool] ⊢c
  App (TAppV (ren_cm unscoped.shift id unscoped.shift eqB) (var_vty 0)) (var_vl 0): TObs).
   eapply (T_App _ _ _ _ _ Local.local_case).
   + apply (T_TAppV _ _ _ _ (TArr Local.local_case TObs));[exact I|].
     cbn;apply T_TLamV,T_Lam;[exact I|].
     eapply T_RecOSum;[reflexivity|apply T_Var;reflexivity| |apply T_Halt,T_True|apply T_Halt,T_False].
     eapply T_Inj;[reflexivity|apply T_Var;reflexivity|apply T_True].
   + apply T_Var;reflexivity.
 - eapply PS_cons;[intro;apply S_App,S_BetaV|];eapply PS_cons;[intro;apply S_Beta|constructor].
Qed.
Theorem captured_key : equation [TCase TBool] (TAllV TObs) (Local.seal eqB) (TLamV (Halt VFls)).
Proof.
 eapply transitive;[apply installed,Linked.native,expose_test|].
 eapply (congruent _ _ _ _ (CTLamV CHole));[|constructor;constructor].
 eapply transitive;[apply apart|].
 - eapply T_Inj;[reflexivity|apply T_Var;reflexivity|apply T_True].
 - apply T_Halt,T_True.
 - apply T_Halt,T_False.
 - apply installed,Linked.native,Kernel.equation_rule.
   + apply T_New;[reflexivity|apply T_Halt,T_False].
   + apply T_Halt,T_False.
   + exact (Kernel.drop (var_vty 0) (Halt VFls)).
Qed.
Print Assumptions sound.
Print Assumptions captured_key.
