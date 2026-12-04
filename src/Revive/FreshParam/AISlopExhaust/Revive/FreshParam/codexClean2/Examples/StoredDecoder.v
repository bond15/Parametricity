(* An FPL context stores a packet and a function consuming packets. It
   recovers both and delivers the Boolean inside the packet to its hole. *)
From Stdlib Require Import List.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.Codexv2.Research.Worlds Require Edges.
From Revive.FreshParam.codexClean2.Target Require Encoding.
From Revive.FreshParam.codexClean2.Model Require Import DynamicPredicates LogicalTypes LogicalPrograms SchemaPrograms SchemaContexts.
Import ListNotations.

Definition decoder_type := TU (TArr TOSum TObs).
Definition callback_type := TU (TArr TBool TObs).
Definition decoder := VThunk (Lam TOSum (RecOSum (var_vl 3) (var_vl 0)
  (App (Force (var_vl 5)) (var_vl 0)) Err)).
Definition use_packet := RecOSum (var_vl 2) (VInj (var_vl 2) (VInj (var_vl 3) VTru))
  (App (Force (var_vl 1)) (var_vl 0)) Err.
Definition run := Lam callback_type (New TBool (New TOSum (New decoder_type
  (RecOSum (var_vl 0) (VInj (var_vl 0) decoder) use_packet Err)))).
Definition context := CAppR run (VCThunk (CLam TBool CHole)).

Local Ltac decoder_typing := repeat first [
 reflexivity|exact Logic.I|apply T_True|eapply T_Var|apply T_Force|apply T_Halt|apply T_Thunk|
 eapply T_Lam|eapply T_App|apply T_Err|eapply T_New|eapply T_RecOSum|eapply T_Inj].
Lemma context_typed : ctx_typed FPL context [TBool] TObs.
Proof.
 unfold context;eapply CT_AppR with (A:=callback_type).
 - unfold run,use_packet,decoder,callback_type,decoder_type;decoder_typing.
 - apply VCT_Thunk,CT_Lam;[exact Logic.I|apply CT_Hole].
Qed.
Example allocation_types : Encoding.context_sites context = (TBool :: TOSum :: decoder_type :: nil).
Proof. reflexivity. Qed.
Example native_schemas : accepts_native_context context = true.
Proof. reflexivity. Qed.
Example contains_FPL_schemas : forallb closed_PL_typeb (Encoding.context_sites context) = false.
Proof. reflexivity. Qed.

Theorem respects_open_equations left right :
  FPL ∣ [] ∣ [TBool] ⊢c left : TObs -> FPL ∣ [] ∣ [TBool] ⊢c right : TObs ->
  binary_c no_dynamic value_relation comp_relation (@valid) [TBool] (Edges.pair left right) TObs ->
  same_outcome (cplug context left) (cplug context right).
Proof.
 intros typed_left typed_right equation.
 assert (pure_env : Forall (fun A => plV A = true) [TBool]) by (constructor;[reflexivity|constructor]).
 pose proof (proj2 (proj2 (schema_contextual [TBool] TObs left right pure_env eq_refl typed_left typed_right equation))) as contextual.
 exact (contextual context context_typed (proj1 (accepts_native_context_spec context) native_schemas)).
Qed.

Lemma runs_decoder :
  steps [] (cplug context (Halt (var_vl 0))) [TBool; TOSum; decoder_type] (Halt VTru).
Proof.
 unfold context,run,use_packet,decoder,callback_type,decoder_type;cbn.
 repeat(eapply St_step;[first[apply S_New|apply S_Match|apply S_Beta|apply S_App,S_Force]|cbn]);apply St_refl.
Qed.
Print Assumptions respects_open_equations.
