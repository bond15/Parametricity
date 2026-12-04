(* A source derivation supplies equality in the PL model. Each native
   closing context denotes an extensional observation on that model. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLLogic Translate CtxEquiv.
From Revive.FreshParam.codexClean Require Import Roadmap ObservationTests ObserverModel.
From Revive.FreshParam.codexClean.Bridge Require OpenCharacterization.
From Revive.FreshParam.codexClean.ScriptReplay Require Soundness LiteralTransfer.
Import ListNotations.

Theorem model_wrapping Γ B M N :
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  Γ ⊢PLc M : B -> Γ ⊢PLc N : B ->
  Soundness.valid Γ [] [] (PEqC B M N) ->
  map trV Γ ⊢FPL WG Γ B (trc M) ≅ WG Γ B (trc N) : trC B.
Proof.
  intros HG HB HM HN valid.
  pose proof (trW_typed Γ M B HM) as WM.
  pose proof (trW_typed Γ N B HN) as WN.
  split; [exact WM | split; [exact WN |]]. intros C HC.
  apply observations_determine_outcome.
  - exact (proj1 (plug_typed _ _ _ _ WM) C [] TObs HC).
  - exact (proj1 (plug_typed _ _ _ _ WN) C [] TObs HC).
  - intro o. rewrite (observer_adequacy C Γ B M HG HB HM HC o),
                     (observer_adequacy C Γ B N HG HB HN HC o).
    exact (observer_extensional C Γ B _ _ HG HB HC
      (LiteralTransfer.model_pair Γ B M N HN valid) o).
Qed.

Theorem wrapped : wrapped_transfer.
Proof.
  intros Γ B M N HG HB HM HN derivation.
  apply (model_wrapping Γ B M N HG HB HM HN).
  exact (Soundness.soundness _ _ _ _ derivation).
Qed.

Print Assumptions model_wrapping.
Print Assumptions wrapped.

Theorem literal : literal_conservativity.
Proof. exact (proj1 OpenCharacterization.roadmap_iff_conservativity wrapped). Qed.
