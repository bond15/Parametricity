From Stdlib Require Import List.
From Revive.FreshParam Require Import PLLogic Translate CtxEquiv.
From Revive.FreshParam.codexClean Require Import Roadmap ObservationTests.
From Revive.FreshParam.codexClean Require Inclusion.
From Revive.FreshParam.codexClean.Bridge Require Import OpenAdapters Reentry OpenCharacterization.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Abstraction.Conservativity Require Import Link TwinCommands.
From Revive.FreshParam.codexClean.ScriptReplay Require LiteralTransfer TypedInterface TwinRealization TwinAdequacy Emission Erase RawTerms CaseTypes.
Import ListNotations.

(* A native observation has a certified dialogue. Realization runs the
   corresponding model test, and reflection recovers a native observation
   from an accepting test, even if it consumes only a prefix of its input. *)
Theorem ground_characterization : adequate test.
Proof.
  intros P Ptyped o. split.
  - intro native. apply (native_iff_public_dialogue _ _ Ptyped) in native.
    destruct native as (word & last & valid & run & answer).
    exists (exist _ word valid).
    exact (TwinRealization.realize _ _ _ _ Ptyped valid run answer).
  - intros [[word valid] accepts].
    destruct (TwinAdequacy.reflect _ _ _ Ptyped valid accepts) as (last & rest & run & answer).
    exact (native_dialogue _ _ _ _ _ Ptyped run valid answer).
Qed.

(* The observation of a target client is pulled back along the wrapper.
   The resulting native context depends on the client's binders and the
   interface. It is the same context for every program at that interface. *)
Definition client C Γ B := hoisted C false true Γ B.

Lemma client_typed C Γ B :
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  ctx_typed FPL C (map trV Γ) (trC B) -> ctx_typed FPL (client C Γ B) Γ B.
Proof.
  intros HG HB HC. pose proof (hoisted_typed C false true Γ B HG HB HC) as typed.
  now rewrite plain_map in typed.
Qed.

Lemma client_observations C Γ B M :
  Forall (fun A => plV A = true) Γ -> plC B = true -> Γ ⊢PLc M : B ->
  ctx_typed FPL C (map trV Γ) (trC B) ->
  same_outcome (cplug (client C Γ B) M) (cplug C (WG Γ B (trc M))).
Proof.
  intros HG HB HM HC.
  pose proof (reopened_client C false true Γ B M HG HB) as reopen.
  rewrite plain_map in reopen.
  pose proof (proj2 Inclusion.embed_typed _ _ _ _ HM) as native.
  pose proof (wrapped_is_open_boundary Γ B M HG HB HM) as boundary.
  exact (outcome_trans _ _ _ (reopen native HC) (proj2 (proj2 boundary) C HC)).
Qed.

(* A target observer denotes a predicate on open source realizers. *)
Definition experiment C Γ B (i : certificate) p o :=
  run_test (proj1_sig i) (LiteralTransfer.contextC (client C Γ B) p) o.

Definition observer C Γ B p o := exists i, experiment C Γ B i p o.

Theorem observer_adequacy C Γ B M :
  Forall (fun A => plV A = true) Γ -> plC B = true -> Γ ⊢PLc M : B ->
  ctx_typed FPL C (map trV Γ) (trC B) -> forall o,
  reaches [] (cplug C (WG Γ B (trc M))) o <-> observer C Γ B (Erase.erc M) o.
Proof.
  intros HG HB HM HC o.
  rewrite <- (outcome_observation _ _ (client_observations C Γ B M HG HB HM HC) o).
  pose proof (proj1 (plug_typed _ _ _ _ (proj2 Inclusion.embed_typed _ _ _ _ HM))
    _ [] TObs (client_typed C Γ B HG HB HC)) as typed.
  rewrite (ground_characterization _ typed o).
  unfold observer, experiment, test, observes_commands.
  now rewrite (proj1 (LiteralTransfer.interpret_plug M)), (proj2 Emission.source_emission _ _ _ _ HM).
Qed.

(* This uses only the compositional target interpretation and its ground
   relation. No source derivation or operational adequacy enters here. *)
Lemma fixed_test_congruence Γ B M N :
  TypedInterface.output Γ B M N -> forall K, ctx_typed FPL K Γ B ->
  forall i o, test i (cplug K M) o <-> test i (cplug K N) o.
Proof.
  intros related K typed i o. unfold test, observes_commands.
  rewrite (proj1 (LiteralTransfer.interpret_plug M)), (proj1 (LiteralTransfer.interpret_plug N)).
  apply LiteralTransfer.ground_tests.
  exact (proj1 (LiteralTransfer.contexts _ _ _ _ related) K [] TObs typed).
Qed.

Theorem native_model_adequacy Γ B M N :
  FPL ∣ [] ∣ Γ ⊢c M : B -> FPL ∣ [] ∣ Γ ⊢c N : B ->
  TypedInterface.output Γ B M N -> Γ ⊢FPL M ≅ N : B.
Proof.
  intros HM HN related. split; [exact HM | split; [exact HN |]].
  intros K HK. apply (adequacy_implies_agreement test _ _ ground_characterization).
  - exact (proj1 (plug_typed _ _ _ _ HM) K [] TObs HK).
  - exact (proj1 (plug_typed _ _ _ _ HN) K [] TObs HK).
  - exact (fixed_test_congruence _ _ _ _ related K HK).
Qed.

(* The observer acts on arbitrary related realizers, including ones that
   have no source term. This property is independent of native adequacy. *)
Lemma experiment_extensional C Γ B p q :
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  ctx_typed FPL C (map trV Γ) (trC B) -> RawTerms.rawC Γ p q B ->
  forall i o, experiment C Γ B i p o <-> experiment C Γ B i q o.
Proof.
  intros HG HB HC related i o. apply LiteralTransfer.ground_tests.
  assert (at_interface : RawTerms.rawC (CaseTypes.handleG Γ) p q (CaseTypes.handleC B)).
  { now rewrite (CaseTypes.source_env _ HG), (proj2 CaseTypes.source_types _ HB). }
  exact (proj1 (LiteralTransfer.contexts Γ B p q at_interface)
    _ [] TObs (client_typed C Γ B HG HB HC)).
Qed.

Theorem observer_extensional C Γ B p q :
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  ctx_typed FPL C (map trV Γ) (trC B) -> RawTerms.rawC Γ p q B ->
  forall o, observer C Γ B p o <-> observer C Γ B q o.
Proof.
  intros HG HB HC related o.
  pose proof (experiment_extensional C Γ B p q HG HB HC related) as agree.
  split; intros [i accepts]; exists i; apply (agree i o); exact accepts.
Qed.

Print Assumptions observer_adequacy.
Print Assumptions observer_extensional.
