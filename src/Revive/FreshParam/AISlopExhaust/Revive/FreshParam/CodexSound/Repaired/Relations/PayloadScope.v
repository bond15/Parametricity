(* Exact constraint on the payload relation a two-run world may assign
   to a captured key. Any relation can occur in a singleton heap world.
   Reusing its left name in that world forces pointwise agreement. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
From Revive.FreshParam Require Import FPLSound.
Import ListNotations.

Section keys.
Context `{fplG Σ}.
Lemma shared_key_payload i j k (R S : VR) p :
  named i j R -∗ named i k S -∗ ⌜j = k⌝ ∗ ▷ (R p ≡ S p).
Proof.
  iIntros "H1 H2".
  iDestruct "H1" as (g1) "(#B1 & #P1 & #S1)".
  iDestruct "H2" as (g2) "(#B2 & #P2 & #S2)".
  iDestruct (gset_bij_own_elem_agree with "B1 B2") as %Hagree.
  assert (j = k) as <- by (apply Hagree; reflexivity).
  iDestruct (ghost_map_elem_agree with "P1 P2") as %<-.
  iSplit; [done |].
  iApply (saved_pred_agree _ _ _ R S p with "S1 S2").
Qed.

End keys.

(* The tag comparison in each program sees only the addresses. The choice of
   payload relation is genuine model data even for a one-key Boolean heap. *)
Lemma singleton_payload_world `{fplG Σ} (R : @VR Σ) : ⊢ |==> ∃ HG : fplG Σ,
  @sinterp _ HG [TBool] ∗ @spec _ HG [TBool] ∗ @named _ HG 0 0 R.
Proof.
  iMod (ghost_var_alloc [TBool]) as (gs) "[Hs Hr]".
  iMod (gset_bij_own_alloc_empty (A:=nat) (B:=nat)) as (gb) "Hb".
  iMod (ghost_map_alloc_empty (K:=nat*nat) (V:=gname)) as (gp) "Hp".
  pose (HG := FplG Σ fpl_invG fpl_specG fpl_bijG fpl_mapG fpl_predG gs gb gp).
  iMod (saved_pred_alloc R DfracDiscarded) as (s) "#Hs0"; [done |].
  iMod (gset_bij_own_extend 0 0 with "Hb") as "[Hb #Hb0]"; [set_solver | set_solver |].
  iMod (ghost_map_insert_persist (0,0) s with "Hp") as "[Hp #Hp0]"; [done |].
  iModIntro. iExists HG. iSplitL "Hs Hb Hp".
  - iExists [TBool],_,_. iFrame "Hs Hb Hp". iPureIntro; split.
    + intros i j Hin. apply elem_of_union in Hin as [Hpair|Hempty].
      * apply elem_of_singleton in Hpair. injection Hpair as -> ->. simpl. lia.
      * by apply not_elem_of_empty in Hempty.
    + intros z [g E]. destruct (decide (z=(0,0))) as [->|N]; [set_solver|].
      rewrite lookup_insert_ne in E; [rewrite lookup_empty in E; discriminate|congruence].
  - iFrame "Hr". iExists s. iFrame "Hb0 Hp0 Hs0".
Qed.

Print Assumptions shared_key_payload.
Print Assumptions singleton_payload_world.
