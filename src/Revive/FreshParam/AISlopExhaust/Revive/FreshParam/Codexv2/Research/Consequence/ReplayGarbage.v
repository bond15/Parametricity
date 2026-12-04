(* Native observations hide a private allocation. Pointwise comparison
   against the same finite replay word can observe its request for a name. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.Codex.Nominal Require Replay.
From Revive.FreshParam.Codex.ScriptReplay Require Import ControlOps ControlTyped Emission RawTerms TypedInterface LiteralTransfer TwinPackets.
From Revive.FreshParam.Codex.Abstraction.Conservativity Require Link Transfer TwinCommands.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Incomplete.
Import ListNotations.

Lemma empty_certified : Link.accepted_bits [].
Proof. exists [];split;constructor. Qed.
Lemma empty_observes_return : observes [] (emitC Incomplete.finish) (observation_code Replay.yes).
Proof. exists 0;constructor;constructor. Qed.
Lemma empty_refuses_allocation : ~observes [] (emitC Incomplete.unused) (observation_code Replay.yes).
Proof. apply (new_refuses_end [] _ _ (valid_observation Replay.yes)). Qed.

Theorem native_garbage_separates_replay :
 ctx_equiv FPL [] Incomplete.unused Incomplete.finish TObs /\
 ~output [] TObs Incomplete.unused Incomplete.finish.
Proof.
 split;[apply Incomplete.native_law|intro R]. apply empty_refuses_allocation.
 apply (same_scripts _ _ R [] Replay.yes),empty_observes_return.
Qed.
Print Assumptions native_garbage_separates_replay.

(* Hiding scripts restores the observation, with necessarily different
   witnesses when the first program uses the empty script. *)
Corollary nonempty_replay_for_return : exists s, s <> [] /\ Link.accepted_bits s /\
 observes s (emitC Incomplete.unused) (observation_code Replay.yes).
Proof.
 assert (T : [] ∣ [] ⊢FPLc Incomplete.unused : TObs).
 { apply T_New;[reflexivity|apply T_Halt,T_True]. }
 assert (R : Replay.reaches [] Incomplete.unused Replay.yes).
 { exists [TBool];econstructor;[constructor|constructor]. }
 destruct (proj1 (Transfer.ground_characterization _ T _ ) R) as (s & A & O).
 exists s;split;[intros ->;apply empty_refuses_allocation,O|auto].
Qed.
Print Assumptions nonempty_replay_for_return.
