(* Naturalizing the boundary wrapper by syntactic type substitution fails
   even for the generic open computation force x : Q. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Obl.
From Revive.FreshParam.Codex Require Import Oblivious.
Import ListNotations.

Definition xcomp := Force (var_vl 0).
Definition wrap_then_substitute B :=
  subst_cm var_vty (scons (trC B) var_cty) var_vl (Wc (var_cty 0) xcomp).
Definition substitute_then_wrap B :=
  Wc B (subst_cm var_vty (scons (trC B) var_cty) var_vl xcomp).

Definition probe B :=
  CAppL (CAppL (CLam (TU (trC B)) CHole) (VThunk shareCase)) (VThunk tyEq).

Lemma probe_typed :
  ctx_typed FPL (probe queryClient) [TU (trC queryClient)] (trC queryClient).
Proof.
  unfold probe, ctx_typed. eapply CT_AppL.
  - eapply CT_AppL; [apply CT_Lam; [exact I|constructor]|].
    apply T_Thunk, shareCase_typed.
  - apply T_Thunk, tyEq_typed.
Qed.

Theorem wrappers_are_not_substitution_natural :
  ~ (forall B, plC B = true ->
     [TU (trC B)] ⊢FPL substitute_then_wrap B ≅ wrap_then_substitute B : trC B).
Proof.
  intros H. destruct (H queryClient eq_refl) as [_ [_ agrees]].
  destruct (agrees _ probe_typed) as [booleans _].
  assert (raw : halts (cplug (probe queryClient) (wrap_then_substitute queryClient)) VTru)
    by (eexists; run).
  assert (protected : halts (cplug (probe queryClient) (substitute_then_wrap queryClient)) VFls)
    by (eexists; run).
  discriminate (halts_det _ _ _ (proj2 (booleans _) raw) protected).
Qed.

Print Assumptions wrappers_are_not_substitution_natural.

(* The same failure persists when both the free input and the output are
   wrapped by WG, precisely the paper's open boundary. *)
Definition generic_open :=
  WG [TU (var_cty 0)] (var_cty 0) xcomp.
Definition open_wrap_then_substitute B :=
  subst_cm var_vty (scons (trC B) var_cty) var_vl generic_open.
Definition open_substitute_then_wrap B :=
  WG [TU B] B (subst_cm var_vty (scons (trC B) var_cty) var_vl xcomp).

Theorem open_wrapper_not_substitution_natural :
  ~ (forall B, plC B = true ->
     [TU (trC B)] ⊢FPL open_substitute_then_wrap B ≅ open_wrap_then_substitute B : trC B).
Proof.
  intros H. destruct (H queryClient eq_refl) as [_ [_ agrees]].
  destruct (agrees _ probe_typed) as [booleans _].
  assert (raw : halts (cplug (probe queryClient) (open_wrap_then_substitute queryClient)) VTru)
    by (eexists; run).
  assert (protected : halts (cplug (probe queryClient) (open_substitute_then_wrap queryClient)) VFls)
    by (eexists; run).
  discriminate (halts_det _ _ _ (proj2 (booleans _) raw) protected).
Qed.
Print Assumptions open_wrapper_not_substitution_natural.
