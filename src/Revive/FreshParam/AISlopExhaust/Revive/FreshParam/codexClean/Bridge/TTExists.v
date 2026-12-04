(* Shared syntax for ∃ in the Bridge: stacks, ret into a continuation, and the
   stack relation for a continuation [Y̲] k on top of K-related stacks. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate Derived FPLSubst.
From Revive.FreshParam.codexClean.Bridge Require Import TTBoundary.
From Revive.FreshParam.codexClean.Bridge Require Export TTSubst WrapperSubst.

Lemma run_app s0 s M : run s (run s0 M) = run (s0 ++ s) M.
Proof. revert M; induction s0; intros; cbn; auto. Qed.

(* ret u into the stack [Y̲] k runs (force k) u *)
Lemma ret_run T u Y k s :
  pure_steps (run (TAppCCtx Y :: AppCtx k :: s) (ret T u)) (run s (App (Force k) u)).
Proof.
  unfold ret.
  change (run (TAppCCtx Y :: AppCtx k :: s) ?M) with (run (AppCtx k :: s) (TAppC M Y)).
  eapply pure_comp; [apply run_pure, pure_tbeta|].
  unfold tsubstC. cbn [subst_cm].
  change (run (AppCtx k :: s) ?M) with (run s (App M k)).
  eapply pure_comp; [apply run_pure, pure_beta|].
  unfold vsubst1. cbn [subst_cm subst_vl].
  match goal with |- pure_steps (run s (App (Force ?a) ?b)) _ =>
    replace a with k by reflexivity; replace b with u by (timeout 30 (asimpl; reflexivity)) end.
  constructor.
Qed.

Lemma comp_ret ζ T u : comp (push ζ u) (ret T (var_vl 0)) = ret (subst_vty (WrapperSubst.tv ζ) (WrapperSubst.tc ζ) T) u.
Proof.
  unfold comp, push, ret. cbn [WrapperSubst.tv WrapperSubst.tc WrapperSubst.val]. cbn. f_equal. f_equal.
  - do 2 f_equal. rewrite renSubst_vty substRen_vty. apply ext_vty; intros; reflexivity.
  - f_equal. unfold up_vl_vl, up_cty_vl, funcomp. cbn. rewrite renRen_vl. apply extRen_vl; intros; reflexivity.
Qed.

Section rel.
Context `{fplG Σ}.
(* the stack [Y̲] k on top of K-related stacks *)
Definition under_ret Y Y' k k' (K : spine * spine → iProp Σ) : spine * spine → iProp Σ := λ q,
  (∃ s0 t0, ⌜q = (TAppCCtx Y :: AppCtx k :: s0, TAppCCtx Y' :: AppCtx k' :: t0)⌝ ∗ □ K (s0,t0))%I.
Global Instance under_ret_persist Y Y' k k' K q : Persistent (under_ret Y Y' k k' K q).
Proof. apply _. Qed.
End rel.
