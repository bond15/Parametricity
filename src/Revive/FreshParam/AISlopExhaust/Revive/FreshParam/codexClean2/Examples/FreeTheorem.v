(* A polymorphic native client receives a pair in one execution and a Bool
   in the other. PL's free theorem relates the two calls using the singleton
   relation between (true, false) and true. The client is a free variable. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLExamples CtxEquiv.
From Revive.FreshParam.codexClean2 Require Import Main.
Import ListNotations.

Definition bits := TProd TBool TBool.
Definition pair_input := VPair VTru VFls.
Definition first := VThunk (Lam bits (RecProd (var_vl 0) (Halt (var_vl 1)))).
Definition pair_call := App (App (TAppV (Force (var_vl 0)) bits) pair_input) first.
Definition bool_call := App (App (TAppV (Force (var_vl 0)) TBool) VTru)
  (VThunk (Lam TBool (App (Force first) pair_input))).

Lemma source_equation : [TU Tk] ⨾ [] ⨾ [] ⊩ PEqC TObs pair_call bool_call.
Proof.
  pose proof (D_AllTVE _ _ _ _ bits free_Tk eq_refl) as H. norm H.
  pose proof (D_AllVE _ _ _ _ _ pair_input H ltac:(tc)) as K. norm K.
  pose proof (D_AllVE _ _ _ _ _ first K ltac:(tc)) as eq. norm eq. exact eq.
Qed.

Theorem arbitrary_native_client : [TU Tk] ⊢FPL pair_call ≅ bool_call : TObs.
Proof.
  apply literal; [repeat constructor | reflexivity | unfold pair_call, first, bits, pair_input, Tk; tc
    | unfold bool_call, first, bits, pair_input, Tk; tc | exact source_equation].
Qed.
Print Assumptions arbitrary_native_client.
