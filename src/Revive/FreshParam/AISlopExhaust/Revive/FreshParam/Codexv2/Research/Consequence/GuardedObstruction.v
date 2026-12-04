(* Even after closing the proof system under independent type annotations
   and cut, the garbage guard does not prove same-key matching. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Target Require Import GeneratorLaws.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import PureGarbage.
From Revive.FreshParam.Codexv2.Research.Consequence Require AnnotationLogic RawObstruction.
Import ListNotations.

Theorem guarded_sequent_missing :
 ~ AnnotationLogic.proof [abstract_generator] [] [guard] generic_hit.
Proof.
 intro D.
 assert (U : AnnotationLogic.proof [] [] [] (PAllV abstract_generator (PImp guard generic_hit))).
 { apply AnnotationLogic.value_intro,AnnotationLogic.implication_intro,D. }
 pose proof (AnnotationLogic.value_elim _ _ _ _ _ _ forged_gen_typed U) as S.
 change (AnnotationLogic.proof [] [] [] (PImp (instP_vl guard forged_gen) (instP_vl generic_hit forged_gen))) in S.
 rewrite forged_specializes_guard,specializes_hit in S.
 apply failure_separates,RawObstruction.valid_equation_adequate;[apply checked_instance|repeat constructor|].
 apply RawObstruction.ordinary_sound. eapply AnnotationLogic.implication_elim;[exact S|].
 apply AnnotationLogic.original,forged_law.
Qed.
Print Assumptions guarded_sequent_missing.
