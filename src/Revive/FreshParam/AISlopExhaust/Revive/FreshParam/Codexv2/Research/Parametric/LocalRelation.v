(* A heterogeneous relational rule for the local public universal.
   The two instantiation types and their payload relation are independent.
   Allocation supplies a capability tying the two private case names. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Bridge Require Import TTSound WrapperSubst.
From Revive.FreshParam.Codexv2.Research.Parametric Require Local.

Section rules.
Context `{fplG Σ}.
Definition guarded_call (δ:kenv) B f g : iProp Σ :=
 □ ∀ A A' (R:VR) n m,
   named n m (tV true (var_vty 0) (kconsV R δ)) -∗
   tC true B (kconsV R δ) (App (TAppV f A) (VName n))
                           (App (TAppV g A') (VName m)).

Theorem seal_intro δ B f g :
 guarded_call δ B f g ⊢ tC true (TAllV B) δ (Local.seal f) (Local.seal g).
Proof.
 iIntros "#H". rewrite tC_allV_raw. iIntros "!>" (A A' R).
 iApply (TT_expand _ _ _ (fresh_app f A) (fresh_app g A')).
 - eapply PS_cons;[intro h;apply Local.seal_beta|constructor].
 - eapply PS_cons;[intro h;apply Local.seal_beta|constructor].
 - iApply (TT_new _ (tV true (var_vty 0) (kconsV R δ))).
   iIntros "!>" (n m) "#nm". rewrite !fresh_step. iApply ("H" with "nm").
Qed.

Theorem tagged_supplies_guard δ B f g :
 tC true (TAllV (TArr Local.local_case B)) δ f g ⊢ guarded_call δ B f g.
Proof.
 rewrite tC_allV_raw. setoid_rewrite tC_arr. iIntros "#H !>" (A A' R n m) "#nm".
 iPoseProof ("H" $! A A' R) as "#G".
 iApply "G". iExists n,m. iSplit;[done|iExact "nm"].
Qed.
End rules.
Print Assumptions seal_intro.
Print Assumptions tagged_supplies_guard.
