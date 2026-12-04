(* The realizer model validates capture and resumption at every answer type. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam.codexClean.ScriptReplay Require Import Soundness.
From Revive.FreshParam Require Import Derived PLRules.
Import ListNotations.

Definition escapeTy (c : cty) := TU (TAllC (TArr (TU (ren_cty id shift c)) (var_cty 0))).
Definition consumerTy (c : cty) := TU (TArr (escapeTy c) c).
Definition controlTy := TU (TAllC (TArr (consumerTy (var_cty 0)) (var_cty 0))).

Definition resume k := ULam (UAbort (plug (map (ren_uv shift) k) (UForce (var_uv 0)))).
Lemma resume_obs h k m : obsEq (plug h (UApp (resume k) (UThunk m))) (plug k m).
Proof.
  intros o _. unfold resume.
  rewrite (pure_prefix _ _ (plug_step h _ _ (US_Beta _ _))), escape_beta.
  rewrite (jump_prefix _ _ (transfer_at h _ _ (discard_stack _ _))).
  apply pure_prefix, plug_step, US_Force.
Qed.

Lemma resumed_in_domain (P : CPER) k m : P (UApp (resume k) (UThunk m)) (UApp (resume k) (UThunk m)).
Proof.
  apply cper_closed. intros h h' _.
  exact (obsEq_trans _ _ _ (resume_obs h k m) (obsEq_sym _ _ (resume_obs h' k m))).
Qed.

Lemma resumed_related (P Q : CPER) R k k' m m' :
  closedR P Q R -> obsEq (plug k m) (plug k' m') ->
  R (UApp (resume k) (UThunk m)) (UApp (resume k') (UThunk m')).
Proof.
  intros H E. apply H; [apply resumed_in_domain|apply resumed_in_domain|]. intros h h' _.
  exact (obsEq_trans _ _ _ (resume_obs h k m)
    (obsEq_trans _ _ _ E (obsEq_sym _ _ (resume_obs h' k' m')))).
Qed.

Lemma escape_related (ρ : Model.renv) (P Q : CPER) R k k' :
  perp R k k' -> Model.tRV (semV (escapeTy (var_cty 0))) (rconsC P Q R ρ) (escape k) (escape k').
Proof.
  intros H. exists (resume k),(resume k'). split; [reflexivity|]. split; [reflexivity|].
  intros V W S HS HC v w _ _ (m & n & -> & -> & E).
  eapply resumed_related; [exact HC|apply H, E].
Qed.

Lemma escape_in_domain η (P : CPER) k : perp P k k ->
  vdom (Model.tPV (semV (escapeTy (var_cty 0))) (pconsC P η)) (escape k).
Proof.
  intros H. exists (resume k),(resume k). split; [reflexivity|]. split; [reflexivity|].
  intros V W S HS HC v w _ _ (m & n & -> & -> & E).
  eapply resumed_related; [exact HC|apply H, E].
Qed.

Definition capture := ULam (UCatch (UApp (UForce (var_uv 1)) (var_uv 0))).
Definition control := UThunk capture.

Lemma capture_obs k f : obsEq (plug k (UApp capture (UThunk f))) (plug k (UApp f (escape k))).
Proof.
  intros o _. unfold capture. rewrite (pure_prefix _ _ (plug_step k _ _ (US_Beta _ _))).
  cbn [usubst1 subst_uc up_uv_uv subst_uv].
  rewrite (jump_prefix _ _ (transfer_at k _ _ (take_stack _ _))).
  unfold usubst1. cbn. rewrite renSubst_uc. rewrite (idSubst_uc _ (fun n => eq_refl)).
  apply pure_prefix. apply plug_step, US_App, US_Force.
Qed.

Lemma capture_in_domain η (P : CPER) f :
  vdom (Model.tPV (semV (consumerTy (var_cty 0))) (pconsC P η)) (UThunk f) ->
  P (UApp capture (UThunk f)) (UApp capture (UThunk f)).
Proof.
  intros (fl & fr & E & F & H). injection E as <-. injection F as <-.
  apply cper_closed. intros k k' K.
  pose proof (perp_diag_l P (cper_sym P) (cper_trans P) _ _ K) as KL.
  assert (KR : perp P k' k').
  { apply (perp_diag_l P (cper_sym P) (cper_trans P) k' k).
    intros m n M. apply obsEq_sym, K, cper_sym, M. }
  eapply obsEq_trans; [apply capture_obs|].
  eapply obsEq_trans; [|apply obsEq_sym, capture_obs].
  apply K, H; try (apply escape_in_domain; assumption).
  exists (resume k),(resume k'). split; [reflexivity|]. split; [reflexivity|].
  intros V W S HS HC v w _ _ (m & n & -> & -> & E).
  eapply resumed_related; [exact HC|apply K, E].
Qed.

Lemma control_typed η : vdom (Model.tPV (semV controlTy) η) control.
Proof.
  exists capture,capture. split; [reflexivity|]. split; [reflexivity|].
  intros P Q R HR HC fl fr L D (f & g & -> & -> & rel).
  apply HC; [exact (capture_in_domain η _ _ L)|exact (capture_in_domain η _ _ D)|].
  intros k k' (KP & KQ & KR).
  eapply obsEq_trans; [apply capture_obs|]. eapply obsEq_trans; [|apply obsEq_sym, capture_obs].
  apply KR, rel.
  - apply escape_in_domain, KP.
  - apply escape_in_domain, KQ.
  - apply escape_related, KR.
Qed.

Lemma empty_stack : perp (Lift obs_rel) [] [].
Proof.
  intros c d [[Dc Dd] | [[[Ec _] [Ed _]] | (t & u & [Ec _] & [Ed _] & _ & _ & (b & -> & -> & _))]] o _.
  - split; intro H; exfalso; [exact (no_divergent_outcome c o Dc H)|exact (no_divergent_outcome d o Dd H)].
  - exact (iff_trans (pure_prefixes _ _ Ec o) (iff_sym (pure_prefixes _ _ Ed o))).
  - exact (iff_trans (pure_prefixes _ _ Ec o) (iff_sym (pure_prefixes _ _ Ed o))).
Qed.
