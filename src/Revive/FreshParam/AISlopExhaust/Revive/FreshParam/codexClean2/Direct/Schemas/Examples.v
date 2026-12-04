(* Both physical keys remain live. The Boolean receiver rejects the thunk
   packet, then each receiver accepts its own packet and the program calls
   the computation supplied at the hole. *)
From Stdlib Require Import List.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import PLRules Derived CtxEquiv.
From Revive.FreshParam.codexClean2.Direct.Schemas Require Import Sites Transfer.
Import ListNotations.
Definition thunk_type:=TU TObs.
Definition recover_thunk :=RecOSum (var_vl 1) (VInj (var_vl 1)(var_vl 3)) (Force(var_vl 0)) Err.
Definition use_bool:=RecOSum (var_vl 1) (VInj(var_vl 1)VTru)(RecB (var_vl 0) recover_thunk Err)Err.
Definition caller:=Lam thunk_type(New TBool(New thunk_type(RecOSum(var_vl 1)(VInj(var_vl 0)(var_vl 2))Err use_bool))).
Definition context:=CAppL (CLam TBool (CAppR caller (VCThunk CHole))) VTru.
Ltac typing := repeat first [
 reflexivity|exact Logic.I|apply T_True|eapply T_Var|apply T_Force|
 apply T_RecB|apply T_Err|eapply T_New|eapply T_RecOSum|eapply T_Inj|eapply T_Lam].
Lemma context_typing:ctx_typed FPL context [TBool] TObs.
Proof.
 unfold context;eapply CT_AppL with(A:=TBool);[|apply T_True]. eapply CT_Lam;[exact Logic.I|].
 eapply CT_AppR with (A:=thunk_type);[|apply VCT_Thunk,CT_Hole].
 unfold caller,use_bool,recover_thunk,thunk_type;typing.
Qed.
Example site_types:context_sites context = (TBool :: thunk_type :: nil).
Proof. reflexivity. Qed.
Lemma has_closed_sites:Forall Sites.closed(context_sites context).
Proof. apply accepts_context_spec;reflexivity. Qed.
Corollary respects_open_equations m n:
 [TBool] ⊢PLc m:TObs->[TBool] ⊢PLc n:TObs->[TBool] ⨾ [] ⨾ [] ⊩ PEqC TObs m n->
 same_outcome(cplug context m)(cplug context n).
Proof. intros M N E;eapply(closed_schema_transfer [TBool] TObs m n);[constructor;[reflexivity|constructor]|reflexivity|exact M|exact N|exact E|apply context_typing|apply has_closed_sites]. Qed.
Lemma computes:steps [] (cplug context (Halt(var_vl 0))) (TBool :: thunk_type :: nil) (Halt VTru).
Proof.
 unfold context,caller,use_bool,recover_thunk,thunk_type;cbn.
 repeat(eapply St_step;[first[apply S_Beta|apply S_New|apply S_NoMatch;discriminate|apply S_Match|apply S_RecTrue|apply S_Force]|cbn]);apply St_refl.
Qed.
Print Assumptions respects_open_equations.
