(* Double orthogonality and its domain-relative version, as in FreshParam.TT.
   The evaluation of pure realizers is shared by all instances. Only the
   observations on which stacks must agree vary. *)
From Stdlib Require Import List.
From Revive.FreshParam.codexClean2.Source Require Export Observations.

Module Type OBSERVATIONS.
  Parameter experiments : observations.
End OBSERVATIONS.

Module Closure (O : OBSERVATIONS).

Definition obsEq (m n : uc) :=
  forall t : test O.experiments, accepts t m <-> accepts t n.
Definition perp (R : uc -> uc -> Prop) (k l : list uv) :=
  forall m n, R m n -> obsEq (plug k m) (plug l n).
Definition TT (R : uc -> uc -> Prop) (m n : uc) :=
  forall k l, perp R k l -> obsEq (plug k m) (plug l n).
Definition TTclosed (R : uc -> uc -> Prop) := forall m n, TT R m n -> R m n.

Lemma obsEq_steps k m n : m ⤳* n -> obsEq (plug k m) (plug k n).
Proof. intros H t. apply accepts_steps, plug_steps, H. Qed.

Lemma TT_expand R m n m' n' :
  TTclosed R -> m ⤳* n -> m' ⤳* n' -> R n n' -> R m m'.
Proof.
  intros closed left right related. apply closed. intros k l stable t.
  rewrite (obsEq_steps k _ _ left t), (obsEq_steps l _ _ right t).
  apply stable, related.
Qed.

Lemma TT_fix0 R m n : TTclosed R -> R (UFixN 0 m) (UFixN 0 n).
Proof.
  intro closed. apply closed. intros k l _ t.
  split; intro H; exfalso; eapply rejects_bottom; exact H.
Qed.

Definition crel : Type := uc -> uc -> Prop.

Lemma obsEq_refl M : obsEq M M.
Proof. intro O. reflexivity. Qed.
Lemma obsEq_sym M N : obsEq M N -> obsEq N M.
Proof. intros H O. symmetry. apply H. Qed.
Lemma obsEq_trans M N P : obsEq M N -> obsEq N P -> obsEq M P.
Proof. intros H1 H2 O. rewrite (H1 O). apply H2. Qed.

Lemma TT_incl S M M' : S M M' -> TT S M M'.
Proof. intros H k k' Hk. apply Hk, H. Qed.

Lemma perp_anti (S S' : crel) : (forall M M', S M M' -> S' M M') -> forall k k', perp S' k k' -> perp S k k'.
Proof. intros H k k' Hk M M' HM. apply Hk, H, HM. Qed.

Lemma TT_mono (S S' : crel) : (forall M M', S M M' -> S' M M') -> forall M M', TT S M M' -> TT S' M M'.
Proof. intros H M M' HT k k' Hk. apply HT. eapply perp_anti; eassumption. Qed.

(* the tests of TT S are those of S *)
Lemma perp_TT S k k' : perp S k k' -> perp (TT S) k k'.
Proof. intros Hk M M' HT. apply HT, Hk. Qed.

Lemma TT_idem S M M' : TT (TT S) M M' -> TT S M M'.
Proof. intros H k k' Hk. apply H, perp_TT, Hk. Qed.

Lemma TT_TTclosed S : TTclosed (TT S).
Proof. intros M M'. apply TT_idem. Qed.

(* converse *)
Definition cconv (S : crel) : crel := fun M M' => S M' M.

Lemma perp_conv S k k' : perp S k k' -> perp (cconv S) k' k.
Proof. intros Hk M M' HM. apply obsEq_sym, Hk, HM. Qed.

Lemma TT_conv S M M' : TT (cconv S) M M' <-> TT S M' M.
Proof.
  split; intros H k k' Hk.
  - apply obsEq_sym, H. intros N N' HN. apply obsEq_sym, Hk, HN.
  - apply obsEq_sym, H. apply perp_conv, Hk.
Qed.

(* a test pair of a PER is stable on each side *)
Lemma perp_diag_l (S : crel) :
  (forall M M', S M M' -> S M' M) -> (forall M M' M'', S M M' -> S M' M'' -> S M M'') ->
  forall k k', perp S k k' -> perp S k k.
Proof.
  intros Hsym Htr k k' Hk M M' HM.
  assert (HM' : S M' M') by (exact (Htr _ _ _ (Hsym _ _ HM) HM)).
  exact (obsEq_trans _ _ _ (Hk _ _ HM) (obsEq_sym _ _ (Hk _ _ HM'))).
Qed.

Lemma TT_sym (S : crel) : (forall M M', S M M' -> S M' M) -> forall M M', TT S M M' -> TT S M' M.
Proof.
  intros Hsym M M' H. apply TT_conv. revert H. apply TT_mono. intros N N' HN. apply Hsym, HN.
Qed.

Lemma TT_trans (S : crel) :
  (forall M M', S M M' -> S M' M) -> (forall M M' M'', S M M' -> S M' M'' -> S M M'') ->
  forall M M' M'', TT S M M' -> TT S M' M'' -> TT S M M''.
Proof.
  intros Hsym Htr M M' M'' H1 H2 k k' Hk.
  assert (Hk' : perp S k' k').
  { intros N N' HN. pose proof (Htr _ _ _ (Hsym _ _ HN) HN) as Hd.
    exact (obsEq_trans _ _ _ (obsEq_sym _ _ (Hk _ _ (Hsym _ _ HN))) (Hk _ _ Hd)). }
  exact (obsEq_trans _ _ _ (H1 _ _ Hk) (H2 _ _ Hk')).
Qed.

(* ---------- ⊤⊤ relative to the domains of two PERs ---------- *)

(* tests stable on P's domain on the left and Q's on the right *)
Definition dperp (P Q S : crel) (k k' : list uv) : Prop :=
  perp P k k /\ perp Q k' k' /\ perp S k k'.

Definition TTr (P Q S : crel) : crel := fun M M' =>
  forall k k', dperp P Q S k k' -> obsEq (plug k M) (plug k' M').

(* S : P ↔ Q is closed: it relates every pair, from the domains of P and Q, that its
   domain-stable tests cannot separate *)
Definition closedR (P Q S : crel) : Prop :=
  forall M M', P M M -> Q M' M' -> TTr P Q S M M' -> S M M'.

Lemma TTr_incl P Q S M M' : S M M' -> TTr P Q S M M'.
Proof. intros H k k' [_ [_ Hk]]. apply Hk, H. Qed.

Lemma TT_TTr P Q S M M' : TT S M M' -> TTr P Q S M M'.
Proof. intros H k k' [_ [_ Hk]]. apply H, Hk. Qed.


Lemma TTr_idem P Q S M M' : TTr P Q (TTr P Q S) M M' -> TTr P Q S M M'.
Proof.
  intros H k k' [HP [HQ Hk]]. apply H. split; [exact HP | split; [exact HQ |]].
  intros N N' HN. apply HN. exact (conj HP (conj HQ Hk)).
Qed.

Lemma TTr_mono P Q (S S' : crel) :
  (forall M M', S M M' -> S' M M') -> forall M M', TTr P Q S M M' -> TTr P Q S' M M'.
Proof. intros H M M' HT k k' [HP [HQ Hk]]. apply HT. exact (conj HP (conj HQ (perp_anti _ _ H _ _ Hk))). Qed.

Lemma TTr_sides (P Q P' Q' S : crel) :
  (forall M M', P M M' -> P' M M') -> (forall M M', Q M M' -> Q' M M') ->
  forall M M', TTr P Q S M M' -> TTr P' Q' S M M'.
Proof.
  intros HP HQ M M' HT k k' [H1 [H2 H3]]. apply HT.
  exact (conj (perp_anti _ _ HP _ _ H1) (conj (perp_anti _ _ HQ _ _ H2) H3)).
Qed.

Lemma TTr_conv P Q S M M' : TTr Q P (cconv S) M M' <-> TTr P Q S M' M.
Proof.
  split; intros H k k' [HP [HQ Hk]]; apply obsEq_sym, H.
  - refine (conj HQ (conj HP _)). intros N N' HN. apply obsEq_sym, Hk, HN.
  - exact (conj HQ (conj HP (perp_conv _ _ _ Hk))).
Qed.

(* closure under the PERs on each side (saturation) *)
Lemma TTr_left (P Q S : crel) M1 M M' : P M1 M -> TTr P Q S M M' -> TTr P Q S M1 M'.
Proof.
  intros H1 H k k' Hk. destruct Hk as [HP [HQ HS]].
  exact (obsEq_trans _ _ _ (HP _ _ H1) (H k k' (conj HP (conj HQ HS)))).
Qed.

Lemma TTr_right (P Q S : crel) M M' M1 : TTr P Q S M M' -> Q M' M1 -> TTr P Q S M M1.
Proof.
  intros H H1 k k' Hk. destruct Hk as [HP [HQ HS]].
  exact (obsEq_trans _ _ _ (H k k' (conj HP (conj HQ HS))) (HQ _ _ H1)).
Qed.

(* at the identity, the relative closure of a PER is its plain closure *)
Lemma TTr_id (X : crel) :
  (forall M M', X M M' -> X M' M) -> (forall M M' M'', X M M' -> X M' M'' -> X M M'') ->
  forall M M', TTr (TT X) (TT X) X M M' <-> TT X M M'.
Proof.
  intros Hsym Htr M M'. split; [| apply TT_TTr].
  intros H k k' Hk. apply H. split; [| split; [| exact Hk]].
  - apply perp_TT. exact (perp_diag_l X Hsym Htr k k' Hk).
  - apply perp_TT. apply (perp_diag_l X Hsym Htr k' k).
    intros N N' HN. apply obsEq_sym, Hk, Hsym, HN.
Qed.

Lemma TT_iff_gen (S S' : crel) : (forall M M', S M M' <-> S' M M') -> forall M M', TT S M M' <-> TT S' M M'.
Proof. intros E M M'. split; apply TT_mono; intros; apply E; assumption. Qed.

(* ---------- Closed relations: expansion, ℧, fixpoints ---------- *)

Lemma plug_err k : plug k UErr ⤳* UErr.
Proof.
  induction k as [|v k IH]; [constructor |]. cbn.
  econstructor; [apply plug_step, US_ErrApp | exact IH].
Qed.

Lemma ueval_usteps c T : c ⇓ T -> c ⤳* T.
Proof. intros [H _]. exact H. Qed.

Lemma obsEq_err k k' c c' : c ⇓ UErr -> c' ⇓ UErr -> obsEq (plug k c) (plug k' c').
Proof.
  intros H H' O.
  assert (E1 : plug k c ⤳* UErr) by (eapply usteps_trans; [apply plug_steps, ueval_usteps, H | apply plug_err]).
  assert (E2 : plug k' c' ⤳* UErr) by (eapply usteps_trans; [apply plug_steps, ueval_usteps, H' | apply plug_err]).
  rewrite (accepts_steps O _ _ E1), (accepts_steps O _ _ E2). reflexivity.
Qed.

Lemma TTr_expand P Q S M N M' N' : M ⤳* N -> M' ⤳* N' -> TTr P Q S N N' -> TTr P Q S M M'.
Proof.
  intros H H' HN k k' Hk O.
  pose proof (obsEq_steps k _ _ H O). pose proof (obsEq_steps k' _ _ H' O).
  pose proof (HN k k' Hk O). tauto.
Qed.

Lemma closedR_expand P Q S M N M' N' :
  closedR P Q S -> P M M -> Q M' M' -> M ⤳* N -> M' ⤳* N' -> S N N' -> S M M'.
Proof. intros HC HM HM' H H' HN. apply HC; [assumption | assumption |]. eapply TTr_expand; [eassumption | eassumption | apply TTr_incl, HN]. Qed.

Lemma closedR_err P Q S : closedR P Q S -> P UErr UErr -> Q UErr UErr -> S UErr UErr.
Proof.
  intros HC H1 H2. apply HC; [assumption | assumption |].
  intros k k' _. apply obsEq_err; split; constructor.
Qed.

Lemma closedR_fix0 P Q S M M' :
  closedR P Q S -> P (UFixN 0 M) (UFixN 0 M) -> Q (UFixN 0 M') (UFixN 0 M') -> S (UFixN 0 M) (UFixN 0 M').
Proof.
  intros HC H1 H2. apply HC; [assumption | assumption |].
  intros k k' _ t; split; intro H; exfalso; eapply rejects_bottom; exact H.
Qed.

(* fixpoints are the limit of their approximants *)
Lemma closedR_fix_approx P Q S M M' :
  closedR P Q S -> P (UFix M) (UFix M) -> Q (UFix M') (UFix M') ->
  (forall n, S (UFixN n M) (UFixN n M')) -> S (UFix M) (UFix M').
Proof.
  intros HC H1 H2 Happ. apply HC; [assumption | assumption |].
  intros k k' (_ & _ & Hk) t. rewrite !accepts_fix.
  split; intros [n Hn]; exists n; apply (Hk _ _ (Happ n) t), Hn.
Qed.

Lemma TT_fix_approx S M M' : TTclosed S -> (forall n, S (UFixN n M) (UFixN n M')) -> S (UFix M) (UFix M').
Proof.
  intros HS Happ. apply HS. intros k k' Hk t. rewrite !accepts_fix.
  split; intros [n Hn]; exists n; apply (Hk _ _ (Happ n) t), Hn.
Qed.

End Closure.
