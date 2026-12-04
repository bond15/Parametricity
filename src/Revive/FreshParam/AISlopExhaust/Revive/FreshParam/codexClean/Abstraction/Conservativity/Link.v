(* Certified finite dialogues supply the witnesses for ObservationTests.
   Certification depends only on the dialogue, so one witness is available
   for both programs in any comparison. *)
From Stdlib Require Import List.
From Revive.FreshParam.codexClean.Abstraction.Conservativity Require Import TwinCommands.
From Revive.FreshParam.codexClean.ScriptReplay Require ControlOps Emission LiteralTransfer.
Import ListNotations.

Definition certificate := { word : list packet | certified word }.

Definition run_test word p o :=
  ControlOps.observes (encode word) p (LiteralTransfer.observation_code o).

Definition observes_commands P word o := run_test word (Emission.emitC P) o.

Definition test (i : certificate) P o := observes_commands P (proj1_sig i) o.
