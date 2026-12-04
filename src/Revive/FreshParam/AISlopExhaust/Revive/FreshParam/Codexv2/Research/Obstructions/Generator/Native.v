(* In the native assertion language, a representative at A is related
   to its displayed value by an equation at A in the FPL calculus. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra WrapperSubst.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL LocalPrograms.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Values.
From Revive.FreshParam.Codexv2.Research.Boundary Require LocalRules.
From Revive.FreshParam.Codexv2.Research.Consequence Require LocalEquations.
From Revive.FreshParam.Codexv2.Research.Boundary Require KernelSubstitution ValueSubstitution.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Reindex Marked TypeInstances TypedDisplay.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require StableValues DisplayedValues Equality Literal.
Import ListNotations.

Definition expression := TypedDisplay.expression vequation.
Definition assertion := TypedDisplay.assertion vequation.
Definition operand := TypedDisplay.operand vequation.
Definition sequent {e G D} := @TypedDisplay.sequent vequation e G D.
Lemma native_stable G A v w : vequation G A v w <-> StableValues.equal G A v w.
Proof.
 split;[|apply StableValues.native];intros E a b σ K T.
 exact (KernelSubstitution.value_substitution _ _ _ _ E (Close a b σ) K T).
Qed.
Lemma reindex : renames vequation.
Proof. intros G A v w E α β g K T;apply StableValues.native;eapply StableValues.renames_equal;[apply native_stable,E|exact T]. Qed.
Lemma retype : retypes vequation.
Proof. intros G A v w E a b;rewrite !(proj1 sv_sc);apply KernelSubstitution.value_types,E. Qed.
Definition substitute : substitutes vequation := ValueSubstitution.substitute_related.
Definition reflexive : reflexive_values vequation := value_refl.

Lemma source : source_operands vequation.
Proof.
 intros G A v V;destruct (proj1 LocalRules.total _ _ _ _ V) as [implementation T].
 exact (proj1 LocalEquations.introduced _ _ _ _ T).
Qed.
Definition source_hypotheses G D H PG PD := @TypedDisplay.origins vequation source G D H PG PD.
Definition source_statement G D p t PG PD T Pt := @TypedDisplay.origin vequation source G D p t PG PD T Pt.
Theorem translate G D H p PG PD TH Tp : G ⨾ D ⨾ H ⊩ p ->
 sequent (source_hypotheses G D H PG PD TH) (source_statement G D p LProp PG PD Tp eq_refl).
Proof. apply TypedDisplay.translate. Qed.
Definition inst_value {e G D A t} := @DisplayedValues.instance vequation e G D A t reflexive reindex substitute.
Definition inst_predicate {e G D t u} := @TypedDisplay.inst_predicate vequation e G D t u reindex.
Definition inst_vtype {e G D} := @TypedDisplay.inst_vtype vequation e G D retype.
Definition inst_ctype {e G D} := @TypedDisplay.inst_ctype vequation e G D retype.
Theorem value_elim {e G D A} E H (p:assertion e (A::G) D) (x:operand e G A) :
 sequent H (allV A E p) -> sequent H (inst_value p x).
Proof. apply DisplayedValues.value_elim. Qed.
Theorem predicate_elim {e G D t} E H (p:assertion e G (t::D)) (x:expression e G D t) :
 sequent H (allL t E p) -> sequent H (inst_predicate p x).
Proof. apply TypedDisplay.predicate_elim. Qed.
Theorem vtype_elim {e G D} E H (p:assertion (liftV e) (shiftV G) (shiftLV D)) A :
 sequent H (allTV p) -> sequent H (inst_vtype E p A).
Proof. apply TypedDisplay.vtype_elim. Qed.
Theorem ctype_elim {e G D} E H (p:assertion (liftC e) (shiftC G) (shiftLC D)) B :
 sequent H (allTC p) -> sequent H (inst_ctype E p B).
Proof. apply TypedDisplay.ctype_elim. Qed.
Theorem leibniz {e G D A} H (p:assertion e (A::G) D) (x y:operand e G A) :
 sequent H (Equality.equality x y) -> sequent H (inst_value p x) -> sequent H (inst_value p y).
Proof. apply Equality.substitution. Qed.
Theorem all_expressions e G D p t : plenv e -> G ⨾ D ⊢ₗF p:t -> exists x:expression e G D t,display x=p.
Proof. apply TypedDisplay.all_expressions,reflexive. Qed.
Theorem all_values e G v A : plenv e -> G ⊢Fv v:A -> exists x:operand e G A,term x=v.
Proof. apply TypedDisplay.all_values,reflexive. Qed.
Print Assumptions translate.
Print Assumptions leibniz.
