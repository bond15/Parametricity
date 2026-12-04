(* The same pair witnesses the limit of transfer and the incompleteness
   of source deduction for source contextual equivalence. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLLogic Translate CtxEquiv.
From Revive.FreshParam.codexClean Require Inclusion.
From Revive.FreshParam.codexClean.Bridge Require OpenCharacterization.
From Revive.FreshParam.codexClean.Operational Require Import ChurchDictionary.
From Revive.FreshParam.codexClean.Pure Require Contexts.
From Revive.FreshParam.codexClean Require Main.
Import ListNotations.

(* The operational semantics is shared. Every well-typed PL context can
   therefore be used as an FPL test of the same source terms. *)
Local Lemma context_inclusion Γ B :
  (forall C Δ D, PL ∣ Γ ⊢ B ⇝c C : Δ ⊢ D -> FPL ∣ Γ ⊢ B ⇝c C : Δ ⊢ D) /\
  (forall C Δ A, PL ∣ Γ ⊢ B ⇝v C : Δ ⊢ A -> FPL ∣ Γ ⊢ B ⇝v C : Δ ⊢ A).
Proof.
  destruct Inclusion.embed_typed as [values computations].
  apply ctx_typed_ind; intros; try discriminate; econstructor; eauto; exact I.
Qed.

Theorem wrapped_reflects Γ B M N :
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  Γ ⊢PLc M : B -> Γ ⊢PLc N : B ->
  map trV Γ ⊢FPL WG Γ B (trc M) ≅ WG Γ B (trc N) : trC B ->
  Γ ⊢PL M ≅ N : B.
Proof.
  intros types result left right wrapped.
  destruct (proj1 (OpenCharacterization.wrapped_iff_literal Γ B M N
                     types result left right) wrapped) as [_ [_ agreement]].
  split; [exact left|]. split; [exact right|].
  intros C typed. apply agreement.
  exact (proj1 (context_inclusion Γ B) C [] TObs typed).
Qed.

Theorem dictionary_equation_not_derivable :
  ~ ([] ⨾ [] ⨾ [] ⊩ PEqC interface (roundtrip VTru) (roundtrip VFls)).
Proof.
  intro equation. apply separates_roundtrips.
  exact (Main.wrapped [] interface _ _ (Forall_nil _) eq_refl
           roundtrip_typed_true roundtrip_typed_false equation).
Qed.

Theorem dictionary_boundary :
  ([] ⊢PL roundtrip VTru ≅ roundtrip VFls : interface) /\
  ~ ([] ⨾ [] ⨾ [] ⊩ PEqC interface (roundtrip VTru) (roundtrip VFls)) /\
  ~ ctx_equiv FPL [] (wrapped VTru) (wrapped VFls) (trC interface).
Proof.
  split; [exact Contexts.source_contextual|].
  split; [exact dictionary_equation_not_derivable|exact separates_roundtrips].
Qed.

Print Assumptions wrapped_reflects.
Print Assumptions dictionary_boundary.

From Revive.FreshParam.codexClean.Nominal Require Replay.
From Revive.FreshParam.codexClean Require ObservationTests.

(* Even for this one client and the single target outcome true, choosing
   among arbitrary ordinary PL contexts cannot represent the observation.
   Each test may specify its own accepting source outcome. *)
Theorem dictionary_observer_has_no_PL_tests :
  ~ exists accepts : cctx -> Replay.observed -> Prop,
    forall M, [] ⊢PLc M : interface ->
      (halts (cplug observe (WG [] interface (trc M))) VTru <->
       exists K o, ctx_typed PL K [] interface /\ accepts K o /\
                   Replay.reaches [] (cplug K M) o).
Proof.
  intros [accepts specification].
  destruct (proj1 (specification _ roundtrip_typed_true) observes_true)
    as (K & o & typed & chosen & reached).
  pose proof (proj2 (proj2 Contexts.source_contextual) K typed) as agreement.
  apply (ObservationTests.outcome_observation _ _ agreement o) in reached.
  assert (halts (cplug observe (wrapped VFls)) VTru) as accepted.
  { apply (proj2 (specification _ roundtrip_typed_false)).
    exists K, o. auto. }
  discriminate (OblTests.halts_det _ _ _ accepted observes_false).
Qed.

Print Assumptions dictionary_observer_has_no_PL_tests.
