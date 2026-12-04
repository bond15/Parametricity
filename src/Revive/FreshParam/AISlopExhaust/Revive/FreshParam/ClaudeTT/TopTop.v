(* Layer 2: observations and the step-indexed Kripke ⊤⊤-closure over stacks.

   Stacks are the evaluation contexts of OpSem: frames  [·] V ,  [·][A] ,  [·][B̲] .
   There is no F/return in this CBPV, so the closure is over *terminals*: the
   head-normal computations (λ, Λ, halt) that a stack consumes.

   Observation at level k, in world w (both stores read off w):
     O_k w (M, M')  :=  if ⟨Σ_L ∣ M⟩ reaches outcome o in ≤ k steps,
                        then ⟨Σ_R ∣ M'⟩ reaches o (in any number of steps).

   For a terminal relation R:
     (k, w, K, K') ∈ R^⊤   iff  ∀ (j, w') ⊒ (k, w) wf, ∀ (j, w', T, T') ∈ R,  O_j w' (K[T], K'[T'])
     (k, w, M, M') ∈ R^⊤⊤  iff  M : B̲_L over Σ_L(w), M' : B̲_R over Σ_R(w), and
                              ∀ (j, w') ⊒ (k, w) wf, ∀ typed (j, w', K, K') ∈ R^⊤,
                                O_j w' (K[M], K'[M'])
   The closure is typed: [tt BL BR R] carries the closed computation types of the two
   sides, its members are typed over the world's stores, and tests are typed stacks
   ([styped]). This is what lets completeness go through CIU: a test is then something a
   context can express.

   Deviation from the outline: there, the closure only tests at (k, w) itself. Without
   also quantifying over future worlds, R^⊤⊤ is not Kripke monotone, because O reads the
   stores of the world. Both quantifiers are included here, so tt R is monotone for
   every R ([tt_mono]). *)

From Stdlib Require Import List PeanoNat Lia.
From Revive.FreshParam Require Import OpSem.
From Revive.FreshParam.ClaudeTT Require Export Worlds Typed.
Import ListNotations.

(* ---------- Determinism ---------- *)

Lemma halt_stuck Σ b Σ' M : ~ ⟨Σ ∣ Halt b⟩ ↦ ⟨Σ' ∣ M⟩.
Proof. intros H. inversion H. Qed.

Lemma err_stuck Σ Σ' M : ~ ⟨Σ ∣ Err⟩ ↦ ⟨Σ' ∣ M⟩.
Proof. intros H. inversion H. Qed.

Lemma step_det Σ M Σ1 M1 :
  ⟨Σ ∣ M⟩ ↦ ⟨Σ1 ∣ M1⟩ -> forall Σ2 M2, ⟨Σ ∣ M⟩ ↦ ⟨Σ2 ∣ M2⟩ -> Σ1 = Σ2 /\ M1 = M2.
Proof.
  induction 1; intros Σ2 M2 H2; inversion H2; subst;
    try (split; reflexivity); try congruence;
    try (match goal with H : step _ _ _ _ |- _ => solve [inversion H] end);
    try (edestruct IHstep as [-> ->]; [eassumption | split; reflexivity]).
Qed.

(* ---------- Stacks ---------- *)

Lemma splug_step K : forall Σ M Σ' M',
  ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> ⟨Σ ∣ splug K M⟩ ↦ ⟨Σ' ∣ splug K M'⟩.
Proof.
  induction K as [| [V | A | B] K IH]; intros Σ M Σ' M' H; cbn; [exact H | ..];
    apply IH; constructor; exact H.
Qed.

Lemma steps_trans Σ M Σ' M' Σ'' M'' :
  ⟨Σ ∣ M⟩ ↦* ⟨Σ' ∣ M'⟩ -> ⟨Σ' ∣ M'⟩ ↦* ⟨Σ'' ∣ M''⟩ -> ⟨Σ ∣ M⟩ ↦* ⟨Σ'' ∣ M''⟩.
Proof. induction 1; intros Hrest; [exact Hrest | econstructor; eauto]. Qed.

Lemma splug_err K Σ : ⟨Σ ∣ splug K Err⟩ ↦* ⟨Σ ∣ Err⟩.
Proof.
  induction K as [| f K IH]; cbn; [constructor |].
  econstructor; [apply splug_step | exact IH].
  destruct f; constructor.
Qed.

(* ---------- Counted runs and outcomes ---------- *)

Inductive nsteps : nat -> list vty -> cm -> list vty -> cm -> Prop :=
| N0 Σ M : nsteps 0 Σ M Σ M
| NS n Σ M Σ' M' Σ'' M'' :
    ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> nsteps n Σ' M' Σ'' M'' -> nsteps (S n) Σ M Σ'' M''.

Inductive outcome : Type := OHalt (b : vl) | OErr.

Definition oterm (o : outcome) : cm :=
  match o with OHalt b => Halt b | OErr => Err end.

Lemma oterm_stuck o Σ Σ' M : ~ ⟨Σ ∣ oterm o⟩ ↦ ⟨Σ' ∣ M⟩.
Proof. destruct o; [apply halt_stuck | apply err_stuck]. Qed.

Lemma oterm_inj o o' : oterm o = oterm o' -> o = o'.
Proof. destruct o, o'; cbn; congruence. Qed.

(* reaches o within n steps *)
Definition within (n : nat) (Σ : list vty) (M : cm) (o : outcome) : Prop :=
  exists i Σ', i <= n /\ nsteps i Σ M Σ' (oterm o).

Definition reaches (Σ : list vty) (M : cm) (o : outcome) : Prop :=
  exists Σ', ⟨Σ ∣ M⟩ ↦* ⟨Σ' ∣ oterm o⟩.

Lemma nsteps_steps n Σ M Σ' M' : nsteps n Σ M Σ' M' -> ⟨Σ ∣ M⟩ ↦* ⟨Σ' ∣ M'⟩.
Proof. induction 1; econstructor; eauto. Qed.

Lemma within_reaches n Σ M o : within n Σ M o -> reaches Σ M o.
Proof. intros (i & Σ' & _ & H). exists Σ'. eapply nsteps_steps, H. Qed.

(* a run that ends in an outcome determines it *)
Lemma nsteps_outcome_unique n Σ M Σ1 o :
  nsteps n Σ M Σ1 (oterm o) -> forall Σ2 o', ⟨Σ ∣ M⟩ ↦* ⟨Σ2 ∣ oterm o'⟩ -> o = o'.
Proof.
  intros Hn. remember (oterm o) as T eqn:ET.
  induction Hn as [Σ M | n Σ M Σ' M' Σ'' M'' Hs Hn IH]; intros Σ2 o' H;
    remember (oterm o') as T' eqn:ET'; destruct H as [Σx Mx | Σx Mx Σy My Σz Mz Hs' Hr].
  - subst. apply oterm_inj, ET'.
  - subst. exfalso. eapply oterm_stuck; exact Hs'.
  - subst. exfalso. eapply oterm_stuck; exact Hs.
  - destruct (step_det _ _ _ _ Hs _ _ Hs') as [<- <-]. subst. eapply IH; [reflexivity | exact Hr].
Qed.

(* the first step of a run is forced *)
Lemma within_step n Σ M Σ' N o :
  ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ N⟩ -> within (S n) Σ M o -> within n Σ' N o.
Proof.
  intros Hs (i & Σ1 & Hi & H). inversion H; subst.
  - exfalso. eapply oterm_stuck; eassumption.
  - match goal with H1 : step _ _ _ _ |- _ => destruct (step_det _ _ _ _ Hs _ _ H1) as [-> ->] end.
    exists n0, Σ1. split; [lia | assumption].
Qed.

Lemma within_le n m Σ M o : n <= m -> within n Σ M o -> within m Σ M o.
Proof. intros Hnm (i & Σ' & Hi & H). exists i, Σ'. split; [lia | exact H]. Qed.

Lemma within_0_step Σ M Σ' N o : ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ N⟩ -> ~ within 0 Σ M o.
Proof.
  intros Hs (i & Σ1 & Hi & H). assert (i = 0) as -> by lia. inversion H; subst.
  eapply oterm_stuck; eassumption.
Qed.

(* ---------- Observation ---------- *)

Definition Obs {k} (w : World k) (M M' : cm) : Prop :=
  forall o, within k (wL w) M o -> reaches (wR w) M' o.

(* ---------- ⊤ and ⊤⊤ ---------- *)

(* relations on terminal computations *)
Definition TRel : Type := forall k, World k -> cm -> cm -> Prop.

Definition tmono (R : TRel) : Prop :=
  forall k j (w : World k) (w' : World j) M M', future w w' -> R k w M M' -> R j w' M M'.

(* R relates terms typed at BL on the left and BR on the right *)
Definition rtyped (BL BR : cty) (R : TRel) : Prop :=
  forall k (w : World k) M M', R k w M M' -> tyc (wL w) M BL /\ tyc (wR w) M' BR.

Definition perp (R : TRel) (k : nat) (w : World k) (K K' : stack) : Prop :=
  forall j (w' : World j), future w w' -> wf w' ->
    forall T T', R j w' T T' -> Obs w' (splug K T) (splug K' T').

Definition tt (BL BR : cty) (R : TRel) : TRel := fun k w M M' =>
  tyc (wL w) M BL /\ tyc (wR w) M' BR /\
  forall j (w' : World j), future w w' -> wf w' ->
    forall K K', styped (wL w') K BL -> styped (wR w') K' BR ->
      perp R j w' K K' -> Obs w' (splug K M) (splug K' M').

(* ---------- Typing along futures ---------- *)

Lemma tyv_futureL k j (w : World k) (w' : World j) V A : future w w' -> tyv (wL w) V A -> tyv (wL w') V A.
Proof. intros (_ & [r ->] & _) H. apply tyv_store, H. Qed.
Lemma tyv_futureR k j (w : World k) (w' : World j) V A : future w w' -> tyv (wR w) V A -> tyv (wR w') V A.
Proof. intros (_ & _ & [r ->] & _) H. apply tyv_store, H. Qed.
Lemma tyc_futureL k j (w : World k) (w' : World j) M B : future w w' -> tyc (wL w) M B -> tyc (wL w') M B.
Proof. intros (_ & [r ->] & _) H. apply tyc_store, H. Qed.
Lemma tyc_futureR k j (w : World k) (w' : World j) M B : future w w' -> tyc (wR w) M B -> tyc (wR w') M B.
Proof. intros (_ & _ & [r ->] & _) H. apply tyc_store, H. Qed.
Lemma styped_futureL k j (w : World k) (w' : World j) K B : future w w' -> styped (wL w) K B -> styped (wL w') K B.
Proof. intros (_ & [r ->] & _) H. apply styped_store, H. Qed.
Lemma styped_futureR k j (w : World k) (w' : World j) K B : future w w' -> styped (wR w) K B -> styped (wR w') K B.
Proof. intros (_ & _ & [r ->] & _) H. apply styped_store, H. Qed.

(* ---------- Basic properties ---------- *)

Lemma perp_mono R k j (w : World k) (w' : World j) K K' :
  future w w' -> perp R k w K K' -> perp R j w' K K'.
Proof.
  intros Hf HK i u Hu Hwf T T' HT. eapply HK; [eapply future_trans; eauto | exact Hwf | exact HT].
Qed.

Lemma tt_mono BL BR R : tmono (tt BL BR R).
Proof.
  intros k j w w' M M' Hf (HL & HR & HM). split; [eapply tyc_futureL; eauto |].
  split; [eapply tyc_futureR; eauto |].
  intros i u Hu Hwf K K' HK HK' HKK.
  eapply HM; [eapply future_trans; eauto | exact Hwf | exact HK | exact HK' | exact HKK].
Qed.

(* R ⊆ R^⊤⊤ *)
Lemma tt_unit BL BR R k (w : World k) T T' :
  rtyped BL BR R -> tmono R -> R k w T T' -> tt BL BR R k w T T'.
Proof.
  intros Hty Hmono HT. destruct (Hty _ _ _ _ HT) as [HL HR].
  split; [exact HL |]. split; [exact HR |].
  intros j w' Hf Hwf K K' _ _ HK.
  apply (HK j w' (future_refl _ _) Hwf). exact (Hmono _ _ _ _ _ _ Hf HT).
Qed.

(* ℧ is related to ℧ in every closure *)
Lemma tt_err BL BR R k (w : World k) : tt BL BR R k w Err Err.
Proof.
  split; [constructor; exact I |]. split; [constructor; exact I |].
  intros j w' _ _ K K' _ _ _ o Ho.
  pose proof (splug_err K (wL w')) as HL.
  destruct Ho as (i & Σ1 & _ & Hn).
  pose proof (nsteps_outcome_unique _ _ _ _ _ Hn _ OErr HL) as ->.
  exists (wR w'). apply splug_err.
Qed.

(* ---------- Anti-reduction ---------- *)

Definition pure_step (M N : cm) : Prop := forall Σ, ⟨Σ ∣ M⟩ ↦ ⟨Σ ∣ N⟩.

Lemma tt_expand_l BL BR R k (w : World k) M N M' :
  pure_step M N -> tyc (wL w) M BL -> tt BL BR R k w N M' -> tt BL BR R k w M M'.
Proof.
  intros Hs HtM (_ & HR & HN). split; [exact HtM |]. split; [exact HR |].
  intros j w' Hf Hwf K K' HK HK' HKK o Ho.
  apply (HN j w' Hf Hwf K K' HK HK' HKK o).
  destruct j as [| j]; [exfalso; eapply within_0_step; [apply splug_step, Hs | exact Ho] |].
  eapply within_le; [| eapply within_step; [apply splug_step, Hs | exact Ho]]. lia.
Qed.

Lemma tt_expand_r BL BR R k (w : World k) M M' N' :
  pure_step M' N' -> tyc (wR w) M' BR -> tt BL BR R k w M N' -> tt BL BR R k w M M'.
Proof.
  intros Hs HtM' (HL & _ & HN). split; [exact HL |]. split; [exact HtM' |].
  intros j w' Hf Hwf K K' HK HK' HKK o Ho.
  destruct (HN j w' Hf Hwf K K' HK HK' HKK o Ho) as [Σ' H].
  exists Σ'. econstructor; [apply splug_step, Hs | exact H].
Qed.

(* the step taken on the left pays for a drop of one level: this is what lets the
   fix compatibility lemma go by induction on k instead of by an unwinding theorem *)
Lemma tt_later_l BL BR R k (w : World k) M N M' :
  pure_step M N -> tyc (wL w) M BL -> tyc (wR w) M' BR ->
  (forall j (w' : World j), future w w' -> wf w' -> j < k -> tt BL BR R j w' N M') ->
  tt BL BR R k w M M'.
Proof.
  intros Hs HtM HtM' HN. split; [exact HtM |]. split; [exact HtM' |].
  intros j w' Hf Hwf K K' HK HK' HKK o Ho.
  destruct j as [| j]; [exfalso; eapply within_0_step; [apply splug_step, Hs | exact Ho] |].
  set (u := wtrunc (S j) j w').
  assert (Hu : future w' u) by (apply future_wtrunc; lia).
  assert (Hfu : future w u) by (eapply future_trans; eauto).
  assert (Hwfu : wf u) by (apply wf_wtrunc, Hwf).
  destruct Hf as [Hjk _].
  destruct (HN j u Hfu Hwfu ltac:(lia)) as (_ & _ & HN').
  apply (HN' j u (future_refl _ _) Hwfu K K' HK HK' (perp_mono _ _ _ _ _ _ _ Hu HKK) o).
  exact (within_step _ _ _ _ _ _ (splug_step _ _ _ _ _ (Hs _)) Ho).
Qed.

(* anti-reduction for a single observation, inside stacks *)
Lemma obs_expand k (w : World k) K K' M N M' N' :
  pure_step M N -> pure_step M' N' ->
  Obs w (splug K N) (splug K' N') -> Obs w (splug K M) (splug K' M').
Proof.
  intros Hs Hs' HN o Ho.
  destruct k as [| k]; [exfalso; eapply within_0_step; [apply splug_step, Hs | exact Ho] |].
  destruct (HN o) as [Σ' H].
  - eapply within_le; [| eapply within_step; [apply splug_step, Hs | exact Ho]]. lia.
  - exists Σ'. econstructor; [apply splug_step, Hs' | exact H].
Qed.

(* anti-reduction across a step that may allocate: the two worlds share a level, and the
   stores of the second are the stores the steps produce *)
Lemma obs_step k (w w2 : World k) K K' M N M' N' :
  ⟨(wL w) ∣ M⟩ ↦ ⟨(wL w2) ∣ N⟩ -> ⟨(wR w) ∣ M'⟩ ↦ ⟨(wR w2) ∣ N'⟩ ->
  Obs w2 (splug K N) (splug K' N') -> Obs w (splug K M) (splug K' M').
Proof.
  intros Hs Hs' HN o Ho.
  destruct k as [| k]; [exfalso; eapply within_0_step; [apply splug_step, Hs | exact Ho] |].
  destruct (HN o) as [Σ' H].
  - eapply within_le; [| eapply within_step; [apply splug_step, Hs | exact Ho]]. lia.
  - exists Σ'. econstructor; [apply splug_step, Hs' | exact H].
Qed.
