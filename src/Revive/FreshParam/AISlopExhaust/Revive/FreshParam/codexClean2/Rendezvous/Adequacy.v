(* A finite native observation needs only nested rendezvous. Every saved
   endpoint is consumed once by the matching return of that same subtree. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import Erase OblTests.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Machine Bidirectional Charts Routing.
From Revive.FreshParam.codexClean.Logic.State Require Import NativeCharts.
From Revive.FreshParam.codexClean2.Interaction Require Import Packets.
From Revive.FreshParam.codexClean2.Target Require Import Operational.
From Revive.FreshParam.codexClean2.Rendezvous Require Export Schedule Realization.
From Revive.FreshParam.codexClean2.Rendezvous Require Observer.
Import ListNotations.

(* A test chooses only a finite nesting of attempts. The observer obtains its
   labels from the methods and computes the replies as it receives them. *)
Theorem native_iff_test m o : [] ∣ [] ⊢FPLc m:TObs ->
  (Replay.reaches [] m o <-> exists p,
   Observer.passes p (NameTable.code initial_names m) (erc (observation o))).
Proof.
  intro typed;split.
  - intro native;destruct (nested_schedule _ _ typed native) as (t & last & path & answer).
    exists (Observer.erase t);exact (target_observes_schedule _ _ typed _ _ path answer).
  - intros [p pass];exact (test_reflects _ _ typed p pass).
Qed.

Print Assumptions native_iff_test.
