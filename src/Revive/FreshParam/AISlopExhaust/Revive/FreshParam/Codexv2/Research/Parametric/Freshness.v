(* Fresh quantification over a finite set of known keys. The physical
   allocation index is beyond every registered name in either execution. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre lifting.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv OblTests.
From Revive.FreshParam.Codex.Bridge Require Import TTSound Observation.
From Revive.FreshParam.Codexv2.Research.Parametric Require Local.
Import ListNotations.

Definition apart (known:list (nat*nat)) n m :=
 forall a b, In (a,b) known -> n <> a /\ m <> b.

Section freshness.
Context `{fplG Σ}.
Fixpoint registered (known:list (nat*nat)) : iProp Σ := match known with
| []=>True%I | (a,b)::more=>(gset_bij_own_elem γB a b ∗ registered more)%I end.
Global Instance persistent_registered known : Persistent (registered known).
Proof. induction known as [|[a b] more];cbn;apply _. Qed.
Lemma registered_in Bs known :
 gset_bij_own_auth γB (DfracOwn 1) Bs -∗ registered known -∗
 ⌜forall a b, In (a,b) known -> (a,b) ∈ Bs⌝.
Proof.
 induction known as [|[a b] more IH];cbn.
 - iIntros "_ _". iPureIntro;intuition.
 - iIntros "B [#p #ps]". iDestruct (gset_bij_elem_of with "B p") as %P.
   iDestruct (IH with "B ps") as %Q. iPureIntro. intros i j [E|I];[injection E as <- <-;exact P|apply Q,I].
Qed.

Lemma allocate_apart known (s t : spine) (R : VR) A A' M N :
  registered known -∗
  (∀ n m, ⌜apart known n m⌝ -∗ named n m R -∗ OE (run s (vsubst1 M (VName n))) (run t (vsubst1 N (VName m)))) -∗
  OE (run s (New A M)) (run t (New A' N)).
Proof.
  iIntros "#known HM" (ρ σ Hle) "Hs".
  iApply wp_lift_step; [apply run_new_nonterminal|]. iIntros (σ1 ns κ κs nt) "Hσ".
  iApply fupd_mask_intro; [set_solver|]. iIntros "Hclose". iSplit.
  { iPureIntro. do 4 eexists. apply step_prim_step, run_step, S_New. }
  iNext. iIntros (e2 σ2 efs Hstep) "_". iMod "Hclose" as "_".
  pose proof (prim_step_step _ _ _ _ _ _ Hstep) as Hoper.
  destruct (step_det _ _ _ _ Hoper _ _ (run_step s _ _ _ _ (S_New σ1 A M))) as [-> ->].
  assert (efs = []) as -> by (destruct Hstep as [K e e' H1 H2 Hb]; inversion Hb; auto).
  iDestruct "Hσ" as (ρ' Bs Pm) "(HsR & Hbij & Hmap & %Hbound & %Hdom)".
  iDestruct (ghost_var_agree with "Hs HsR") as %<-.
  set (n := length σ1). set (m := length σ).
  iDestruct (registered_in with "Hbij known") as %Old.
  assert (Fresh : apart known n m).
  { intros a b D. destruct (Hbound a b (Old a b D));unfold n,m;lia. }
  iMod (saved_pred_alloc R DfracDiscarded) as (g) "#Hg"; [done |].
  iMod (gset_bij_own_extend n m with "Hbij") as "[Hbij #Hb]".
  { intros b' Hin. destruct (Hbound _ _ Hin) as [Hlt _]. unfold n in Hlt. lia. }
  { intros a' Hin. destruct (Hbound _ _ Hin) as [_ Hlt]. unfold m in Hlt. lia. }
  iMod (ghost_map_insert_persist (n, m) g with "Hmap") as "[Hmap #Hp]".
  { destruct (Pm !! (n, m)) eqn:Ep; [| reflexivity]. exfalso.
    destruct (Hbound _ _ (Hdom (n, m) ltac:(rewrite Ep; eauto))) as [Hlt _]. unfold n in Hlt. lia. }
  iMod (ghost_var_update_halves (σ ++ [A']) with "Hs HsR") as "[Hs HsR]".
  iModIntro. iSplitL "HsR Hbij Hmap".
  { iExists (σ ++ [A']), ({[(n, m)]} ∪ Bs), (<[(n, m) := g]> Pm). iFrame.
    iPureIntro. split.
    - intros n0 m0 Hin. rewrite !length_app /=.
      apply elem_of_union in Hin as [Hin | Hin].
      + apply elem_of_singleton in Hin. injection Hin as -> ->. unfold n, m. lia.
      + destruct (Hbound _ _ Hin). lia.
    - intros nm Hnm. destruct (decide (nm = (n, m))) as [-> | Hne]; [set_solver |].
      rewrite lookup_insert_ne in Hnm; [| congruence]. apply elem_of_union_r, Hdom, Hnm. }
  iSplitL; [|done]. iApply (wp_wand with "[Hs HM]").
  { iDestruct ("HM" $! n m with "[%] []") as "Hx"; [exact Fresh|iExists g; iFrame "Hb Hp Hg"|].
    iApply ("Hx" $! (σ ++ [A']) (σ ++ [A']) with "[%] Hs"). lia. }
  iIntros (x) "%Hx". iPureIntro. eapply witnesses_prefix; [econstructor; [apply run_step,S_New|constructor]|exact Hx].
Qed.

Theorem fresh_binder known K (R:VR) A A' M N :
 registered known -∗
 □ (∀ n m, ⌜apart known n m⌝ -∗ named n m R -∗
   TT K (vsubst1 M (VName n)) (vsubst1 N (VName m))) -∗
 TT K (New A M) (New A' N).
Proof.
 iIntros "#old #H !>" (s t) "S". iApply (allocate_apart known _ _ R with "old [S]").
 iIntros (n m) "%F #nm". iApply ("H" with "[%] nm S");exact F.
Qed.

Definition fresh_calls known (δ:kenv) B f g : iProp Σ :=
 □ ∀ A A' (R:VR) n m, ⌜apart known n m⌝ -∗
    named n m (tV true (var_vty 0) (kconsV R δ)) -∗
    tC true B (kconsV R δ) (App (TAppV f A) (VName n)) (App (TAppV g A') (VName m)).

Theorem seal_fresh known δ B f g :
 registered known -∗ fresh_calls known δ B f g -∗
 tC true (TAllV B) δ (Local.seal f) (Local.seal g).
Proof.
 iIntros "#old #H". rewrite tC_allV_raw. iIntros "!>" (A A' R).
 iApply (TT_expand _ _ _ (fresh_app f A) (fresh_app g A')).
 - econstructor;[intro h;apply Local.seal_beta|constructor].
 - econstructor;[intro h;apply Local.seal_beta|constructor].
 - iApply (fresh_binder known _ (tV true (var_vty 0) (kconsV R δ)) with "old []").
   iIntros "!>" (n m) "%F #nm". rewrite !fresh_step. iApply ("H" with "[%] nm");exact F.
Qed.
End freshness.
Print Assumptions fresh_binder.
Print Assumptions seal_fresh.
