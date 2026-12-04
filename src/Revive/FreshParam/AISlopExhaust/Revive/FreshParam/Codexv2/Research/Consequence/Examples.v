(* One source representation proof, and one target implementation that
   deliberately tries to recognize a previously generated tag. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLExamples CtxEquiv OblTests.
From Revive.FreshParam.Codex Require Import Representation.
From Revive.FreshParam.Codex.Abstraction Require Object.
From Revive.FreshParam.Codex.Abstraction.Conservativity Require Example.
From Revive.FreshParam.Codexv2.Research.Parametric Require Local LocalPrograms.
From Revive.FreshParam.Codexv2.Research.Consequence Require Nominal Realization.
Import ListNotations.

Theorem packages : Realization.theorem_at [] (existential Object.fields)
 (LocalPrograms.elabC true Example.left_package) (LocalPrograms.elabC true Example.right_package).
Proof.
 apply Realization.equality_translation;[intros [] ? E;discriminate|tc|tc|exact Example.source_eq].
Qed.
Theorem packages_contextual : ctx_equiv FPL []
 (LocalPrograms.elabC true Example.left_package) (LocalPrograms.elabC true Example.right_package)
 (existential Object.fields).
Proof. apply Realization.sound,packages. Qed.

Theorem captured_tag : ctx_equiv FPL [TCase TBool] (Local.seal eqB) (TLamV (Halt VFls)) (TAllV TObs).
Proof. apply Nominal.sound,Nominal.captured_key. Qed.
Print Assumptions packages.
Print Assumptions captured_tag.
