(* Applying the unrestricted wrapped import at the problematic Church
   computation type. Its answer relation may inspect either endpoint twice
   through two separate, possibly allocating, stacks. *)
From Stdlib Require Import List Lia PeanoNat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import Testing Staging.
From Revive.FreshParam.Codex.Operational Require Import Approximants FreshStacks.
From Revive.FreshParam.Codexv2.Research.Target Require Import Admissible.
Import ListNotations.

Definition pair_of (m n:cm) (left:bool) := if left then m else n.
Definition program_at := FreshStacks.wrapped_name.
Definition project := FreshStacks.invoke.
Definition call := FreshStacks.apply_callback.

Theorem church_import s B C (R:family bool) k l :
  supported_v s k -> supported_v s l -> admissible R s ->
  (forall t, extends s t -> forall i, nth_error t i=Some TBool ->
    R t (pair_of (call k (VName i)) (call l (VName i)))) ->
  R s (pair_of (project program_at B k) (project program_at C l)).
Proof.
 intros Hk Hl HR Good.
 set (t:=s++[TBool]). assert (ext:extends s t) by (unfold extends,t;rewrite length_app;cbn;lia).
 assert (start:forall b, supported_c s ((pair_of (project program_at B k) (project program_at C l)) b)).
 { intros []; intros f F;unfold pair_of,project,invoke,program_at,wrapped_name;cbn;rewrite ?(Hk f F),?(Hl f F);reflexivity. }
 assert (end_:forall b, supported_c t ((pair_of (call k (VName (length s))) (call l (VName (length s)))) b)).
 { intros [];intros f F;unfold pair_of,call,apply_callback;cbn;f_equal.
   1,3: f_equal;first [apply Hk|apply Hl];intros i Hi;apply F;unfold t;rewrite length_app;cbn;lia.
   all:f_equal; apply F;unfold t;rewrite length_app;cbn;lia. }
 eapply (adm_prefix R s s t _ _ HR (Nat.le_refl _) ext start end_).
 - intros [];apply wrapped_prefix.
 - apply Good; [exact ext|unfold t; rewrite nth_error_app2, Nat.sub_diag;auto].
Qed.
Print Assumptions church_import.

Definition nonlinear : family bool := fun s v => nonlinear_family s (v true) (v false).
Theorem nonlinear_excluded : ~admissible nonlinear [].
Proof.
  intros HR.
  assert (E:nonlinear [] (pair_of direct direct)).
  { eapply (adm_prefix nonlinear [] [] [TBool] (pair_of direct direct)
      (pair_of (ret token (VName 0)) (ret token (VName 0)))).
    - exact HR.
    - apply Nat.le_refl.
    - unfold extends;cbn;lia.
    - intros [] f F;reflexivity.
    - intros [] f F;unfold pair_of,ret,token;cbn; rewrite F by (cbn;lia); reflexivity.
    - intros []; cbn [pair_of]; refine (St_step _ _ _ _ _ _ (S_New [] TBool _) (St_refl _ _)); reflexivity.
    - apply returned_pair. }
  pose proof (proj1 (E (boolean true))) as T.
  assert (once_true : halts (once direct) VTru) by (eexists;unfold once,direct;run).
  assert (twice_false : halts (twice direct) VFls) by (eexists;unfold twice,direct;run).
  discriminate (halts_det _ _ _ (T once_true) twice_false).
Qed.
Print Assumptions nonlinear_excluded.
