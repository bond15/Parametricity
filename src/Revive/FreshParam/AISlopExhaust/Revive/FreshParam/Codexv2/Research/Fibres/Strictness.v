(* Native divergence is preserved by every strict CBPV elimination.
   This follows from its two-step operational cycle under every closing
   substitution and every test stack. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Stacks WrapperSubst TTCompat TTSound.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
Import ListNotations.

Definition cyclic m := exists next,forall s,step s m s next /\ step s next s m.
Definition open_cycle m := forall ζ,cyclic (comp ζ m).
Lemma loop_cycle B : open_cycle (loop B).
Proof.
 intros ζ;exists (Force (VThunk (comp ζ (loop B))));intro s;split;[apply (S_Fix s _ (Force (var_vl 0)))|apply S_Force].
Qed.
Lemma argument_cycle m v : open_cycle m -> open_cycle (App m v).
Proof. intros H ζ;destruct (H ζ) as [n E];exists (App n (value ζ v));intro s;split;apply S_App;apply E. Qed.
Lemma vtype_cycle m A : open_cycle m -> open_cycle (TAppV m A).
Proof. intros H ζ;destruct (H ζ) as [n E];exists (TAppV n (subst_vty (WrapperSubst.tv ζ) (WrapperSubst.tc ζ) A));intro s;split;apply S_AppV;apply E. Qed.
Lemma ctype_cycle m B : open_cycle m -> open_cycle (TAppC m B).
Proof. intros H ζ;destruct (H ζ) as [n E];exists (TAppC n (subst_cty (WrapperSubst.tv ζ) (WrapperSubst.tc ζ) B));intro s;split;apply S_AppC;apply E. Qed.
Section observations.
Context `{fplG Σ}.
Lemma nonconvergence m n : cyclic m -> ⊢ OE m n.
Proof.
 intros [p St];iLöb as "IH". iApply OE_expand_step;[intro s;exact (proj1 (St s))|].
 iNext;iApply OE_expand_step;[intro s;exact (proj2 (St s))|]. iNext;iExact "IH".
Qed.
Lemma cycle_test G B m n : open_cycle m -> ⊢ qC true G m n B.
Proof.
 intros Cycle;iIntros "!>" (δ ζ ξ) "_". iIntros "!>" (a b) "_".
 iApply nonconvergence;destruct (Cycle ζ) as [p S];exists (run a p);intro u;split;apply run_step,S.
Qed.
End observations.
Theorem same_loop G B m n : FPL ∣ [] ∣ G ⊢c m:B -> FPL ∣ [] ∣ G ⊢c n:B ->
 open_cycle m -> open_cycle n -> ctx_equiv FPL G m n B.
Proof. intros M N E F;apply native_sound;[exact M|exact N|intros;apply cycle_test,E|intros;apply cycle_test,F]. Qed.
Print Assumptions same_loop.
