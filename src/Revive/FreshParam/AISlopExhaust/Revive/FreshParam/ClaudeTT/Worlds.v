(* Layer 1 of the step-indexed Kripke ⊤⊤ model: worlds.

   A world records the case names allocated on each side (the stores Σ, Σ' of the two
   configurations) and a finite partial bijection between left and right names. Each
   pair (c, d) carries a relation on values, and those relations are themselves indexed
   by worlds. The circularity  World ≅ Names ⇀ Rel(World)  is broken by stratifying on a
   step count k, following Ahmed's type-world construction:

     SRel 0     = unit
     SRel (S k) = SRel k × (World k → vl → vl → Prop)
     World k    = list vty × list vty × list (nat × nat × SRel k)

   An  R : SRel k  gives a relation at every level  j < k , on worlds of level j
   ([at_ k R j]). It says nothing (True) at levels  ≥ k .

   A uniform relation  F : URel = ∀ j, World j → vl → vl → Prop  is stored at level k as
   [mk k F], its approximation below k.

   Future worlds  (k, w) ⊑ (j, w')  : fewer steps ( j ≤ k ), both stores extended, and
   every pair of w is still in w', carrying a relation that agrees with the old one at
   every level below j. *)

From Stdlib Require Import List PeanoNat Lia Eqdep_dec.
From Revive.FreshParam Require Import Syntax.
Import ListNotations.

(* ---------- Stratified relations and worlds ---------- *)

Fixpoint SRel (k : nat) : Type :=
  match k with
  | 0 => unit
  | S k => (SRel k * (list vty * list vty * list (nat * nat * SRel k) -> vl -> vl -> Prop))%type
  end.

Definition World (k : nat) : Type := (list vty * list vty * list (nat * nat * SRel k))%type.

Definition wL {k} (w : World k) : list vty := fst (fst w).
Definition wR {k} (w : World k) : list vty := snd (fst w).
Definition wT {k} (w : World k) : list (nat * nat * SRel k) := snd w.

(* relations on values at every level, over worlds of that level *)
Definition URel : Type := forall j, World j -> vl -> vl -> Prop.

(* the relation stored in R : SRel k, at level j; True from level k up *)
Fixpoint at_ (k : nat) : SRel k -> URel :=
  match k return SRel k -> URel with
  | 0 => fun _ _ _ _ _ => True
  | S k' => fun R j =>
      match Nat.eq_dec j k' with
      | left e => fun w => snd R (eq_rect j World w k' e)
      | right _ => at_ k' (fst R) j
      end
  end.

(* the approximation of a uniform relation below k *)
Fixpoint mk (k : nat) (F : URel) : SRel k :=
  match k return SRel k with
  | 0 => tt
  | S k' => (mk k' F, F k')
  end.

Lemma at_mk k F j : j < k -> at_ k (mk k F) j = F j.
Proof.
  induction k as [|k IH]; intros Hj; [lia |]. cbn.
  destruct (Nat.eq_dec j k) as [e | ne].
  - subst. reflexivity.
  - apply IH. lia.
Qed.

Lemma at_ge k R j : k <= j -> forall w v v', at_ k R j w v v'.
Proof.
  induction k as [|k IH]; intros Hj w v v'; cbn; [exact I |].
  destruct (Nat.eq_dec j k) as [e | ne]; [lia |]. apply IH. lia.
Qed.

(* two stored relations agree below level n *)
Definition agree (n : nat) {k k'} (R : SRel k) (R' : SRel k') : Prop :=
  forall i, i < n -> forall (u : World i) v v', at_ k R i u v v' <-> at_ k' R' i u v v'.

Lemma agree_refl n k (R : SRel k) : agree n R R.
Proof. intros i _ u v v'. reflexivity. Qed.

Lemma agree_sym n k k' (R : SRel k) (R' : SRel k') : agree n R R' -> agree n R' R.
Proof. intros H i Hi u v v'. symmetry. apply H, Hi. Qed.

Lemma agree_trans n k k' k'' (R : SRel k) (R' : SRel k') (R'' : SRel k'') :
  agree n R R' -> agree n R' R'' -> agree n R R''.
Proof. intros H H' i Hi u v v'. rewrite (H i Hi), (H' i Hi). reflexivity. Qed.

Lemma agree_le n m k k' (R : SRel k) (R' : SRel k') : m <= n -> agree n R R' -> agree m R R'.
Proof. intros Hm H i Hi. apply H. lia. Qed.

(* ---------- Truncation ---------- *)

Definition trunc (k j : nat) (R : SRel k) : SRel j := mk j (at_ k R).

Lemma trunc_agree k j (R : SRel k) : agree j (trunc k j R) R.
Proof. intros i Hi u v v'. unfold trunc. rewrite at_mk by exact Hi. reflexivity. Qed.

Definition wtrunc (k j : nat) (w : World k) : World j :=
  (wL w, wR w, map (fun '(c, d, R) => (c, d, trunc k j R)) (wT w)).

Lemma in_wtrunc k j (w : World k) c d R :
  In (c, d, R) (wT w) -> In (c, d, trunc k j R) (wT (wtrunc k j w)).
Proof.
  intros H. unfold wtrunc, wT at 1. cbn.
  apply (in_map (fun '(c, d, R) => (c, d, trunc k j R)) _ _ H).
Qed.

Lemma in_wtrunc_inv k j (w : World k) c d R' :
  In (c, d, R') (wT (wtrunc k j w)) -> exists R, In (c, d, R) (wT w) /\ R' = trunc k j R.
Proof.
  unfold wtrunc, wT at 1. cbn. intros H. apply in_map_iff in H.
  destruct H as [[[c0 d0] R] [Heq Hin]]. injection Heq as -> -> <-. eauto.
Qed.

(* ---------- Future worlds ---------- *)

Definition prefix (l l' : list vty) : Prop := exists r, l' = l ++ r.

Definition future {k j} (w : World k) (w' : World j) : Prop :=
  j <= k /\ prefix (wL w) (wL w') /\ prefix (wR w) (wR w') /\
  forall c d R, In (c, d, R) (wT w) -> exists R', In (c, d, R') (wT w') /\ agree j R R'.

Lemma prefix_refl l : prefix l l.
Proof. exists []. symmetry. apply app_nil_r. Qed.

Lemma prefix_trans l l' l'' : prefix l l' -> prefix l' l'' -> prefix l l''.
Proof. intros [r ->] [r' ->]. exists (r ++ r'). symmetry. apply app_assoc. Qed.

Lemma prefix_length l l' : prefix l l' -> length l <= length l'.
Proof. intros [r ->]. rewrite length_app. lia. Qed.

Lemma future_refl k (w : World k) : future w w.
Proof.
  repeat split; try apply prefix_refl; [lia |].
  intros c d R H. exists R. split; [exact H | apply agree_refl].
Qed.

Lemma future_trans k j i (w : World k) (w' : World j) (w'' : World i) :
  future w w' -> future w' w'' -> future w w''.
Proof.
  intros (Hj & HL & HR & HT) (Hi & HL' & HR' & HT').
  split; [lia |]. split; [eapply prefix_trans; eauto |].
  split; [eapply prefix_trans; eauto |].
  intros c d R H. destruct (HT _ _ _ H) as (R' & H' & Ha).
  destruct (HT' _ _ _ H') as (R'' & H'' & Ha').
  exists R''. split; [exact H'' |].
  eapply agree_trans; [eapply agree_le; [| exact Ha]; lia | exact Ha'].
Qed.

(* dropping to a lower level is a future *)
Lemma future_wtrunc k j (w : World k) : j <= k -> future w (wtrunc k j w).
Proof.
  intros Hj. split; [exact Hj |]. split; [apply prefix_refl |]. split; [apply prefix_refl |].
  intros c d R H. exists (trunc k j R). split; [apply in_wtrunc, H |].
  apply agree_sym, trunc_agree.
Qed.

(* truncation commutes with the future relation *)
Lemma future_wtrunc_mono k k' j (w : World k) (w' : World k') :
  future w w' -> j <= k' ->
  future (wtrunc k j w) (wtrunc k' j w').
Proof.
  intros (Hk & HL & HR & HT) Hj. split; [lia |]. split; [exact HL |]. split; [exact HR |].
  intros c d R0 H0. apply in_wtrunc_inv in H0 as (R & H & ->).
  destruct (HT _ _ _ H) as (R' & H' & Ha).
  exists (trunc k' j R'). split; [apply in_wtrunc, H' |].
  eapply agree_trans; [apply trunc_agree |].
  eapply agree_trans; [eapply agree_le; [| exact Ha]; exact Hj |].
  apply agree_sym, trunc_agree.
Qed.

(* ---------- Well-formed worlds ---------- *)

(* names are allocated, and pairs form a partial bijection, each with one relation.
   Stored relations need no monotonicity condition: the OSum clause of the logical
   relation reads them at every future world, so monotonicity is never needed. *)
Definition wf {k} (w : World k) : Prop :=
  (forall c d R, In (c, d, R) (wT w) -> c < length (wL w) /\ d < length (wR w)) /\
  (forall c d R c' d' R', In (c, d, R) (wT w) -> In (c', d', R') (wT w) ->
     (c = c' \/ d = d') -> c = c' /\ d = d' /\ R = R').

Lemma wf_wtrunc k j (w : World k) : wf w -> wf (wtrunc k j w).
Proof.
  intros (Hrange & Hbij). split.
  - intros c d R H. apply in_wtrunc_inv in H as (R0 & H & _). exact (Hrange _ _ _ H).
  - intros c d R c' d' R' H H' Heq.
    apply in_wtrunc_inv in H as (R0 & H & ->). apply in_wtrunc_inv in H' as (R0' & H' & ->).
    destruct (Hbij _ _ _ _ _ _ H H' Heq) as (-> & -> & ->). auto.
Qed.

(* ---------- Allocation: extending a world with a fresh pair ---------- *)

(* new_A on the left and new_A' on the right allocate |Σ| and |Σ'|; relate them at F *)
Definition walloc {k} (w : World k) (A A' : vty) (F : URel) : World k :=
  (wL w ++ [A], wR w ++ [A'], (length (wL w), length (wR w), mk k F) :: wT w).

Lemma future_walloc k (w : World k) A A' F : future w (walloc w A A' F).
Proof.
  split; [lia |]. split; [eexists; reflexivity |]. split; [eexists; reflexivity |].
  intros c d R H. exists R. split; [right; exact H | apply agree_refl].
Qed.

(* the uniform relations of the model: downward closed and Kripke monotone *)
Definition umono (F : URel) : Prop :=
  forall k j (w : World k) (w' : World j) v v', future w w' -> F k w v v' -> F j w' v v'.

Lemma wf_walloc k (w : World k) A A' F : wf w -> wf (walloc w A A' F).
Proof.
  destruct w as [[l r] t]. intros (Hrange & Hbij). unfold walloc, wf, wT, wL, wR in *; cbn in *.
  split.
  - intros c d R [H | H].
    + injection H as <- <- _. rewrite !length_app. cbn. lia.
    + destruct (Hrange _ _ _ H) as [Hc Hd]. rewrite !length_app. cbn. lia.
  - intros c d R c' d' R' [H | H] [H' | H'] Heq.
    + injection H as <- <- <-. injection H' as <- <- <-. auto.
    + injection H as <- <- <-. destruct (Hrange _ _ _ H') as [Hc Hd]. lia.
    + injection H' as <- <- <-. destruct (Hrange _ _ _ H) as [Hc Hd]. lia.
    + exact (Hbij _ _ _ _ _ _ H H' Heq).
Qed.

(* the empty world: nothing allocated *)
Definition wempty (k : nat) : World k := ([], [], []).

Lemma wf_wempty k : wf (wempty k).
Proof. split; cbn; intros; contradiction. Qed.
