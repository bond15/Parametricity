(* A scoped quantifier relative to the keys already known by both runs.
   The payload relations R and S in exchange are independent. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
From Stdlib Require Import List.
From Revive.FreshParam.Codex.Bridge Require Import TTSound.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import Freshness.
Import ListNotations.

Lemma apart_cons W n m a b :
 apart ((a,b)::W) n m <-> (n<>a /\ m<>b) /\ apart W n m.
Proof.
 split;[intros H;split;[apply (H a b);left;reflexivity|intros i j I;apply H;right;exact I]|].
 intros [D H] i j [E|I];[injection E as <- <-;exact D|apply H,I].
Qed.
Section rules.
Context `{fplG Σ}.
Definition fresh (W:list (nat*nat)) (R:VR) (P:nat->nat->iProp Σ) : iProp Σ :=
 □ ∀ n m, ⌜apart W n m⌝ -∗ named n m R -∗ P n m.
Global Instance persistent_fresh W R P : Persistent (fresh W R P).
Proof. apply _. Qed.

Theorem monotone W R (P Q:nat->nat->iProp Σ) :
 (forall n m, P n m ⊢ Q n m) -> fresh W R P ⊢ fresh W R Q.
Proof. intros PQ;iIntros "#P !>" (n m) "%D #K";iApply PQ;iApply ("P" with "[%] K");exact D. Qed.
Theorem exchange W R S (P:nat->nat->nat->nat->iProp Σ) :
 fresh W R (fun a b=>fresh ((a,b)::W) S (P a b)) ⊣⊢
 fresh W S (fun c d=>fresh ((c,d)::W) R (fun a b=>P a b c d)).
Proof.
 iSplit.
 - iIntros "#F !>" (c d) "%Dc #C". iIntros "!>" (a b) "%Da #A".
   destruct (proj1 (apart_cons _ _ _ _ _) Da) as [[L K] Da0].
   iPoseProof ("F" $! a b with "[%] A") as "#T";[exact Da0|].
   iApply ("T" with "[%] C");apply apart_cons;split;[split;congruence|exact Dc].
 - iIntros "#F !>" (a b) "%Da #A". iIntros "!>" (c d) "%Dc #C".
   destruct (proj1 (apart_cons _ _ _ _ _) Dc) as [[L K] Dc0].
   iPoseProof ("F" $! c d with "[%] C") as "#T";[exact Dc0|].
   iApply ("T" with "[%] A");apply apart_cons;split;[split;congruence|exact Da].
Qed.
Theorem frame W R P (P0:iProp Σ) `{!Persistent P0} :
 P0 ∗ fresh W R P ⊢ fresh W R (fun n m=>P0 ∗ P n m)%I.
Proof. iIntros "[#H #P] !>" (n m) "%D #K";iFrame "#";iApply ("P" with "[%] K");exact D. Qed.
Theorem allocate W R K A A' M N : registered W -∗
 fresh W R (fun n m=>TT K (vsubst1 M (VName n)) (vsubst1 N (VName m))) -∗
 TT K (New A M) (New A' N).
Proof. exact (Freshness.fresh_binder W K R A A' M N). Qed.
End rules.
Print Assumptions exchange.
Print Assumptions allocate.
