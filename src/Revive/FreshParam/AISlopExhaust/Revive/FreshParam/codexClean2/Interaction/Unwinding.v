(* External operations inspect their ground tags and preserve the structure
   of every argument and continuation. A terminating observation therefore
   uses only finitely many unfoldings of any PL fixpoint. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam.codexClean2.Interaction Require Export Machine.
From Revive.FreshParam.codexClean2.Source Require Import Observations.
Require Revive.FreshParam.codexClean2.Interaction.Protocol.
Import ListNotations.

Lemma numeral_left d n v : apV d (numeral n) v -> v = numeral n.
Proof.
  revert v; induction n; cbn; intros v H; inversion H; subst; auto.
  match goal with H : apV _ UTru _ |- _ => inversion H; subst end.
  f_equal; auto.
Qed.

Lemma numeral_right d n v : apV d v (numeral n) -> v = numeral n.
Proof.
  revert v; induction n; cbn; intros v H; inversion H; subst; auto.
  match goal with H : apV _ _ UTru |- _ => inversion H; subst end.
  f_equal; auto.
Qed.

Definition related_stacks d := Forall2 (apV d).

Lemma replug d k j m p : related_stacks d k j -> apC d m p ->
  apC d (plug k m) (plug j p).
Proof. intros K; revert m p; induction K; cbn; eauto using AC_App. Qed.

Lemma escape_ap d k j : related_stacks d k j -> apV d (escape k) (escape j).
Proof.
  intro K. repeat constructor.
  apply replug; [|repeat constructor].
  induction K; cbn; constructor; auto. apply (proj1 (ap_ren d)), H.
Qed.

Ltac expose_approx :=
  repeat match goal with
  | H : apC _ (UForce _) _ |- _ => inversion H; subst; clear H
  | H : apC _ _ (UForce _) |- _ => inversion H; subst; clear H
  | H : apC _ (UApp _ _) _ |- _ => inversion H; subst; clear H
  | H : apC _ _ (UApp _ _) |- _ => inversion H; subst; clear H
  | H : apV _ (UPair _ _) _ |- _ => inversion H; subst; clear H
  | H : apV _ _ (UPair _ _) |- _ => inversion H; subst; clear H
  | H : apV _ (UThunk _) _ |- _ => inversion H; subst; clear H
  | H : apV _ _ (UThunk _) |- _ => inversion H; subst; clear H
  | H : apV _ UFls ?v |- _ => is_var v; inversion H; subst; clear H
  | H : apV _ UTru ?v |- _ => is_var v; inversion H; subst; clear H
  | H : apV _ ?v UFls |- _ => is_var v; inversion H; subst; clear H
  | H : apV _ ?v UTru |- _ => is_var v; inversion H; subst; clear H
  | H : apV _ (numeral _) ?v |- _ => is_var v; apply numeral_left in H; subst v
  | H : apV _ ?v (numeral _) |- _ => is_var v; apply numeral_right in H; subst v
  end.

Lemma external_forward s k m t n : external s k m t n -> forall d j p,
  related_stacks d k j -> apC d m p ->
  exists q, external s j p t q /\ apC d n q.
Proof.
  induction 1; intros d j p K A;
    unfold emit, supply_label, branch, capture, abandon, request in A;
    expose_approx.
  - eexists. split; [apply E_mark|eapply replug; eassumption].
  - eexists. split; [apply E_supply|apply replug; [assumption|]].
    apply AC_App; [constructor; assumption|apply ap_refl].
  - eexists. split; [apply E_answer|apply replug; [assumption|]].
    destruct b; assumption.
  - eexists. split; [apply E_capture|apply replug; [assumption|]].
    apply AC_App; [constructor; assumption|apply escape_ap; assumption].
  - eexists. split; [apply E_abandon|assumption].
  - edestruct IHexternal as (q & step & rel); [constructor; eassumption|eassumption|].
    exists q. auto using E_app.
Qed.

Lemma external_backward s j p t q : external s j p t q -> forall d k m,
  related_stacks d k j -> apC d m p ->
  exists n, external s k m t n /\ apC d n q.
Proof.
  induction 1; intros d k' m' K A;
    unfold emit, supply_label, branch, capture, abandon, request in A;
    expose_approx.
  - eexists. split; [apply E_mark|eapply replug; eassumption].
  - eexists. split; [apply E_supply|apply replug; [assumption|]].
    apply AC_App; [constructor; assumption|apply ap_refl].
  - eexists. split; [apply E_answer|apply replug; [assumption|]].
    destruct b; assumption.
  - eexists. split; [apply E_capture|apply replug; [assumption|]].
    apply AC_App; [constructor; assumption|apply escape_ap; assumption].
  - eexists. split; [apply E_abandon|assumption].
  - edestruct IHexternal as (n' & step & rel); [constructor; eassumption|eassumption|].
    exists n'. auto using E_app.
Qed.

Lemma run_forward d s m o : executes d s m o -> obs o ->
  forall p, apC d m p -> observes s p o.
Proof.
  induction 1; intros O p A.
  - rewrite (ap_obs _ _ O A). exists 0; constructor; assumption.
  - destruct (ap_fwd _ _ H _ _ A) as [q [step rel]].
    apply (pure_step _ _ step), IHexecutes; assumption.
  - destruct (external_forward _ _ _ _ _ H d [] p) as [q [step rel]];
      [constructor|eapply ap_mono; [exact A|lia]|].
    apply (external_step _ _ _ _ step), IHexecutes; assumption.
Qed.

Lemma run_backward d s p o : executes d s p o -> obs o ->
  forall m, apC 0 m p -> observes s m o.
Proof.
  induction 1; intros O m' A.
  - rewrite (ap_obs_r _ _ O A). exists 0; constructor; assumption.
  - destruct (ap_bwd _ _ H _ A) as [q [[step| ->] rel]].
    + apply (pure_step _ _ step), IHexecutes; assumption.
    + apply IHexecutes; assumption.
  - destruct (external_backward _ _ _ _ _ H 0 [] m' (Forall2_nil _) A) as [q [step rel]].
    apply (external_step _ _ _ _ step), IHexecutes; assumption.
Qed.

Lemma fix_observation s k m o : obs o ->
  (observes s (plug k (UFix m)) o <-> exists n, observes s (plug k (UFixN n m)) o).
Proof.
  intros O. split.
  - intros [d R]. exists d. eapply run_forward; [exact R|assumption|].
    apply ap_plug, AC_Approx; [lia|apply ap_refl].
  - intros [n [d R]]. eapply run_backward; [exact R|assumption|].
    apply ap_plug, AC_Approx; [lia|apply ap_refl].
Qed.

Lemma silent_loop m : m ⤳ m -> udiv m.
Proof.
  intros L p R. induction R as [q | q r p step _ IH].
  - eauto.
  - pose proof (ustep_det _ _ _ L step) as E. subst r. apply IH, L.
Qed.

Definition finite_observations : observations.
Proof.
  refine {| test := (tape * {o : uc | obs o})%type;
            accepts := fun t m => observes (fst t) m (proj1_sig (snd t)) |}.
  - intros [s [o O]] m n P. apply pure_step, P.
  - intros [s [o O]] k m. apply diverges_silently, silent_loop, plug_step, US_Fix0.
  - intros [s [o O]] k m. apply fix_observation, O.
Defined.


Record experiment := Experiment {
  states : Type;
  observer : Protocol.protocol states;
  initial_state : states;
  seeks : { o : uc | obs o }
}.

Definition interactive_observations : observations.
Proof.
  refine {| test := experiment;
            accepts := fun t m => Protocol.runs (observer t) (initial_state t) m (proj1_sig (seeks t)) |}.
  - intros [S P i [o O]] m n step;cbn. rewrite !Protocol.transcript.
    setoid_rewrite (pure_step _ _ step);reflexivity.
  - intros [S P i [o O]] k m H. apply Protocol.transcript in H as (s & R & H).
    exact (@rejects_bottom finite_observations (s,exist _ o O) k m H).
  - intros [S P i [o O]] k m;cbn;rewrite Protocol.transcript;split.
    + intros (s & R & H);apply (fix_observation _ _ _ _ O) in H as [n H].
      exists n;apply Protocol.transcript;eauto.
    + intros [n H];apply Protocol.transcript in H as (s & R & H).
      exists s;split;[exact R|apply (fix_observation _ _ _ _ O);eauto].
Defined.
