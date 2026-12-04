(* The observation axiom printed in the prelim is not a theorem of the
   repository's PL. Use the actual validity theorem on the instance at error. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic Adequacy.
From Revive.FreshParam.CodexSound Require Import PrintedObs.
Import ListNotations.

Lemma error_instance_is_false eta gamma delta : Dwf delta ->
  ~holds eta gamma delta (printed_relation (Force (VThunk Err)) (Force (VThunk Err))).
Proof.
  intros D H. unfold printed_relation in H.
  apply holds_PExV in H as [b [_ H]]; [|exact D].
  apply holds_PExV in H as [c [_ H]]; [|exact D].
  apply holds_PAnd in H as [E _]; [|exact D].
  apply holds_PEqC in E.
  pose proof (E [] [] perp_obs UErr ltac:(right;right;reflexivity)) as K.
  change (UForce (UThunk UErr) ⇓ UErr <-> UHalt b ⇓ UErr) in K.
  assert (L : UForce (UThunk UErr) ⇓ UErr) by (split; [eapply USt_step; [constructor|constructor]|constructor]).
  assert (R : UHalt b ⇓ UHalt b) by (split; constructor).
  discriminate (ueval_det _ _ _ (proj1 K L) R).
Qed.

Lemma printed_iep_is_false eta gamma delta : Dwf delta -> ~holds eta gamma delta printed_iep.
Proof.
  intros D H. apply (error_instance_is_false eta gamma delta D).
  apply (soundness _ _ _ _ printed_error_derivation eta gamma delta D).
  - intros [|i] A E; discriminate.
  - intros [|i] t E; discriminate.
  - intros p [<-|[]]; exact H.
Qed.

Theorem current_PL_rejects_printed_iep : ~([] ⨾ [] ⨾ [] ⊩ printed_iep).
Proof.
  intro A. set (eta := PEnv (fun _ => boolPER) (fun _ => obsC)).
  apply (printed_iep_is_false eta var_uv δ0 Dwf_δ0).
  apply (soundness _ _ _ _ A eta var_uv δ0 Dwf_δ0).
  - intros [|i] T E; discriminate.
  - intros [|i] t E; discriminate.
  - intros p [].
Qed.
Print Assumptions current_PL_rejects_printed_iep.
