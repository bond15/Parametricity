(* The older key packages a younger key. At the first cast the successor
   retains that younger key both in the payload and in the receiver's
   continuation. The second cast brings those two copies back together. *)
From Stdlib Require Import List PeanoNat Lia.
From Revive.FreshParam Require Import PLRules Erase OblTests.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Addresses Machine Bidirectional.
From Revive.FreshParam.codexClean2.Rendezvous Require Import Adequacy Journal.
From Revive.FreshParam.codexClean2.Examples Require Import HeadTests.
From Revive.FreshParam.codexClean2.Examples Require Computed.
From Revive.FreshParam.ClaudeTT Require TopTop.
From Revive.FreshParam.codexClean2.Rendezvous Require Observer.
Import ListNotations.

Definition yes_branch := Halt (var_vl 0).
Definition otherwise := Halt VFls.
Definition test2 (rv tx:vl) := RecOSum rv (VInj tx VTru) yes_branch otherwise.
Definition first_result (k:vl) := test2 k (var_vl 0).
Definition test1 (j k:vl) (success:cm) := RecOSum j (VInj j k) success otherwise.
Definition first_body j := test1 j (var_vl 0) (first_result (var_vl 1)).
Definition program0 := New (TCase TBool) (New TBool (first_body (var_vl 1))).
Lemma typed : [] ∣ [] ⊢FPLc program0:TObs.
Proof.
 apply T_New;[reflexivity|apply T_New;[reflexivity|]].
 eapply T_RecOSum with (A:=TCase TBool); [reflexivity|apply T_Var;reflexivity|
   eapply T_Inj with (A:=TCase TBool);[reflexivity|apply T_Var;reflexivity|apply T_Var;reflexivity]| |apply T_Halt,T_False].
 eapply T_RecOSum with (A:=TBool);[reflexivity|apply T_Var;reflexivity|
   eapply T_Inj with (A:=TBool);[reflexivity|apply T_Var;reflexivity|constructor]|apply T_Halt,T_Var;reflexivity|apply T_Halt,T_False].
Qed.

Definition root_site := Creation 0 [] [] (TCase TBool) (New TBool (first_body (var_vl 1))).
Definition younger j := Creation 0 [TCase TBool] [] TBool (first_body (VName j)).
Definition store := [TCase TBool;TBool].
Definition first_cast j k := Inspection 0 store [] j j (VName k) (first_result (VName k)) otherwise.
Definition second_cast rv tx := Inspection 1 store [] rv tx VTru yes_branch otherwise.

Lemma four_steps : TopTop.nsteps 4 [] program0 store (Halt VTru).
Proof.
  eapply TopTop.NS with (Σ':=[TCase TBool]) (M':=create_redex (younger 0));[constructor|].
  eapply TopTop.NS with (Σ':=store) (M':=cast_redex (first_cast 0 1));[constructor|].
  eapply TopTop.NS with (Σ':=store) (M':=cast_redex (second_cast 1 1));[constructor|].
  eapply TopTop.NS;[constructor|constructor].
Qed.

Definition generated := Observer.allocate (Observer.allocate
  (Observer.rendezvous receiver_side (Observer.allocate Observer.stop)
    (Observer.rendezvous receiver_side
      (Observer.rendezvous value_side (Observer.allocate Observer.stop) Observer.stop) Observer.stop))).

Example calculated : Computed.plan_for program0 4=generated.
Proof. vm_compute;reflexivity. Qed.

Example passes_generated :
 Observer.passes generated (NameTable.code NameTable.initial_names program0) (UHalt UTru).
Proof. rewrite <-calculated;exact (proj2 (Computed.computed_test _ typed yes 4 store four_steps)). Qed.

Theorem both_directions p : Observer.passes p (NameTable.code NameTable.initial_names program0) (UHalt UTru) ->
  uniform value_side p=false /\ uniform receiver_side p=false.
Proof.
 intro test;split; eapply (fails_fixed_side program0 typed _ 12);
   [vm_compute;reflexivity|exact test|vm_compute;reflexivity|exact test].
Qed.

Theorem exacting_client : (exists p, Observer.passes p (NameTable.code NameTable.initial_names program0) (UHalt UTru)) /\
 (forall p, Observer.passes p (NameTable.code NameTable.initial_names program0) (UHalt UTru) ->
  uniform value_side p=false /\ uniform receiver_side p=false).
Proof. split;[exists generated;exact passes_generated|apply both_directions]. Qed.

Print Assumptions exacting_client.
