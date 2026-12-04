(* A fresh abstract value type may be instantiated by the concrete native
   type Case Bool. Two copies of the SAME native endpoint type are still
   compared in an arbitrary heap correspondence. Symmetrizing this one
   correspondence does not give a PER to interpret equality in PL. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import FPLSound.
From Revive.FreshParam.Codex.Bridge Require Import TTModel.
From Revive.FreshParam.Codex.Logic.Worlds Require Import Pairwise.
Import ListNotations.

Definition heap := [TBool;TBool].
Section interpretation.
Context `{fplG Σ}.
Definition empty := @KEnv Σ (fun _ _=>False%I) (fun _ _=>False%I).
Definition equality_candidate i j :=
 let δ:=kconsV (tV true (TCase TBool) empty) empty in
 (tV true (var_vty 0) δ (VName i,VName j) ∧
  tV true (var_vty 0) δ (VName j,VName i))%I.
Definition variable i j := tV true (var_vty 0) (kconsV (tV true (TCase TBool) empty) empty) (VName i,VName j).
Lemma variable_case i j : variable i j ⊣⊢ cap i j.
Proof. change (□ cap i j ⊣⊢ cap i j). iSplit;iIntros "#C";[iExact "C"|iModIntro;iExact "C"]. Qed.
Lemma symmetric_case i j : equality_candidate i j ⊣⊢ cap i j ∧ cap j i.
Proof. change ((variable i j ∧ variable j i) ⊣⊢ (cap i j ∧ cap j i))%I. rewrite !variable_case;reflexivity. Qed.
End interpretation.

Lemma permutation_world `{fplG Σ} : ⊢ |==> ∃ HG:fplG Σ,
 @sinterp _ HG heap ∗ @spec _ HG heap ∗ @cap _ HG 0 1 ∗ @cap _ HG 1 0.
Proof.
 iMod (ghost_var_alloc heap) as (gs) "[Hs HR]".
 iMod (gset_bij_own_alloc_empty (A:=nat) (B:=nat)) as (gb) "Hb".
 iMod (ghost_map_alloc_empty (K:=nat*nat) (V:=gname)) as (gp) "Hp".
 pose (HG:=FplG Σ fpl_invG fpl_specG fpl_bijG fpl_mapG fpl_predG gs gb gp).
 pose (R:=@iV _ HG TBool (@δ0 _ HG)).
 iMod (saved_pred_alloc R DfracDiscarded) as (s) "#Hs0";[done|].
 iMod (saved_pred_alloc R DfracDiscarded) as (t) "#Hs1";[done|].
 iMod (gset_bij_own_extend 0 1 with "Hb") as "[Hb #Hb0]";[set_solver|set_solver|].
 iMod (gset_bij_own_extend 1 0 with "Hb") as "[Hb #Hb1]";[set_solver|set_solver|].
 iMod (ghost_map_insert_persist (0,1) s with "Hp") as "[Hp #Hp0]";[done|].
 iMod (ghost_map_insert_persist (1,0) t with "Hp") as "[Hp #Hp1]";[done|].
 iModIntro. iExists HG. iSplitL "Hs Hb Hp".
 - iExists heap,_,_. iFrame "Hs Hb Hp". iPureIntro;split.
   + intros i j Hin;simpl;set_solver.
   + intros z [g E]. destruct (decide (z=(1,0))) as [->|N];[set_solver|].
     rewrite lookup_insert_ne in E;[|congruence].
     destruct (decide (z=(0,1))) as [->|N'];[set_solver|].
     rewrite lookup_insert_ne in E;[rewrite lookup_empty in E;discriminate|congruence].
 - iFrame "HR";iSplit.
   + iExists 0,1;iSplit;[done|];iExists s;iFrame "Hb0 Hp0 Hs0".
   + iExists 1,0;iSplit;[done|];iExists t;iFrame "Hb1 Hp1 Hs1".
Qed.

Theorem no_single_world_equality :
 ~ (forall Σ (HG:fplG Σ), @sinterp _ HG heap -∗ @spec _ HG heap -∗
   @equality_candidate _ HG 0 1 -∗ @equality_candidate _ HG 1 0 -∗ @equality_candidate _ HG 0 0).
Proof.
 intro H.
 assert (Ebad:forall Σ `{fplG Σ}, ⊢ E (iC TObs δ0) (Halt VTru) (Halt VFls)).
 { intros. iIntros (L) "_". iApply wp_fupd. iApply (wp_value' _ _ _ (TVHalt VTru)).
   iMod permutation_world as (HG) "(W & S & #A & #B)".
   iPoseProof (H _ HG with "W S [A B] [A B]") as "C".
   - rewrite symmetric_case;iSplit;done.
   - rewrite symmetric_case;iSplit;done.
   - rewrite symmetric_case;iDestruct "C" as "[C _]".
     iExFalso;iApply (@cap_conflict _ HG 0 1 0 ltac:(congruence) with "A C"). }
 destruct (proj1 (M_outcome _ _ Ebad) VTru ltac:(exists [];constructor)) as (h & F).
 inversion F;subst. match goal with T:step _ (Halt _) _ _ |- _ => inversion T end.
Qed.
Print Assumptions no_single_world_equality.
