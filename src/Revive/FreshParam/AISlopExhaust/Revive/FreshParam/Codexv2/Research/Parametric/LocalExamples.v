(* Native examples for the computational content of the local universal. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Derived OblTests.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codexv2.Research.Parametric Require Local.
Import ListNotations.

Definition generate := Local.abstract (ret Local.local_case (var_vl 0)).
Definition get := TAppV generate TBool.
Lemma generate_typed : [] ∣ [] ⊢FPLc generate : TAllV (FTy Local.local_case).
Proof. apply Local.introduce,T_Ret;[exact I|apply T_Var;reflexivity]. Qed.

(* One instantiation produces a reusable key. Two calls at the very same
   type produce distinguishable keys, even inside one native evaluation. *)
Theorem same_and_distinct :
 steps [] (once get) [TBool] (Halt VTru) /\
 steps [] (twice get) [TBool;TBool] (Halt VFls).
Proof. split; unfold once,twice,get,generate,Local.abstract,Local.local_case;run. Qed.

(* The explicit test in OblTests compares its key with a captured name.
   A caller at the explicit protocol can return true by passing the name.
   At the ordinary public universal it cannot supply that argument. *)
Definition pass_saved := New TBool (App (TAppV eqB TBool) (var_vl 0)).
Definition call_sealed := New TBool (TAppV (Local.seal eqB) TBool).
Theorem native_alias_test :
 steps [] pass_saved [TBool] (Halt VTru) /\
 steps [] call_sealed [TBool;TBool] (Halt VFls).
Proof. split;unfold pass_saved,call_sealed,Local.seal,Local.abstract,eqB;run. Qed.
Print Assumptions same_and_distinct.
Print Assumptions native_alias_test.
