(* Substituting a native value acts on its declared logical domain.
   The native display, its representative, and the PL proof code each use
   ordinary capture-avoiding substitution. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Marked Reindex TypedDisplay StableValues.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import ValueInstantiation.
Import ListNotations.

Lemma related_cons R (V:reflexive_values R) (F:renames R) G K s t A : related_values R G K s t ->
 related_values R (A::G) (A::K) (up_vl_vl s) (up_vl_vl t).
Proof.
 intros S [|i] U H;[injection H as <-;apply V,T_Var;reflexivity|].
 change (R (A::K) U (ren_vl id id shift (s i)) (ren_vl id id shift (t i))).
 rewrite <-(rinstId'_vty U);eapply F;[exact (S _ _ H)|apply same_scope].
Qed.
Lemma related_v R (F:renames R) G K s t : related_values R G K s t ->
 related_values R (shiftV G) (shiftV K) (up_vty_vl s) (up_vty_vl t).
Proof.
 intros S i U H;unfold shiftV in H;rewrite nth_error_map in H;destruct (nth_error G i) as [A|] eqn:I;[injection H as <-|discriminate].
 eapply F;[apply (S _ _ I)|intro;apply nth_error_map].
Qed.
Lemma related_c R (F:renames R) G K s t : related_values R G K s t ->
 related_values R (shiftC G) (shiftC K) (up_cty_vl s) (up_cty_vl t).
Proof.
 intros S i U H;unfold shiftC in H;rewrite nth_error_map in H;destruct (nth_error G i) as [A|] eqn:I;[injection H as <-|discriminate].
 eapply F;[apply (S _ _ I)|intro;apply nth_error_map].
Qed.
Lemma shown_programs R (V:reflexive_values R) (F:renames R) (S:substitutes R) G D t x y : shown R G D t x y ->
 forall K s u,related_values R G K s u -> shown R K D t (ValueInstantiation.act s x) (ValueInstantiation.act u y).
Proof.
 induction 1;intros;cbn [ValueInstantiation.act subst_ltm];normalize_action;
 try solve [econstructor;eauto 7 using related_cons,related_v,related_c].
Qed.
Definition instance {R e G D A t} (V:reflexive_values R) (F:renames R) (S:substitutes R)
 (p:expression R e (A::G) D t) (x:TypedDisplay.operand R e G A) : expression R e G D t.
Proof.
 refine {|display:=instP_vl (display p) (term x);interpretation:=value_expression identity_laws (interpretation p) (operational x)|}.
 change (shown R G D t (instP_vl (display p) (term x)) (instP_vl (surface (interpretation p)) (native_value (operational x)))).
 eapply (shown_programs _ V F S);[apply exhibits|intros [|i] U T;[injection T as <-;apply value_proof|apply V,T_Var,T]].
Defined.
Theorem value_elim {R e G D A} V F S E H (p:assertion R e (A::G) D) (x:TypedDisplay.operand R e G A) :
 sequent H (allV A E p) -> sequent H (instance V F S p x).
Proof. apply value_elimination. Qed.
Theorem native_value_elim {e G D A} E H (p:assertion equal e (A::G) D) (x:TypedDisplay.operand equal e G A) :
 sequent H (allV A E p) -> sequent H (instance reflexive renames_equal substitutes_equal p x).
Proof. apply value_elim. Qed.

Theorem native_predicate_elim {e G D t} E H (p:assertion equal e G (t::D)) (x:expression equal e G D t) :
 sequent H (allL t E p) -> sequent H (inst_predicate renames_equal p x).
Proof. apply predicate_elim. Qed.
Theorem native_vtype_elim {e G D} E H (p:assertion equal (liftV e) (shiftV G) (shiftLV D)) A :
 sequent H (allTV p) -> sequent H (inst_vtype retypes_equal E p A).
Proof. apply vtype_elim. Qed.
Theorem native_ctype_elim {e G D} E H (p:assertion equal (liftC e) (shiftC G) (shiftLC D)) B :
 sequent H (allTC p) -> sequent H (inst_ctype retypes_equal E p B).
Proof. apply ctype_elim. Qed.
Print Assumptions native_value_elim.
Print Assumptions native_predicate_elim.
Print Assumptions native_vtype_elim.
Print Assumptions native_ctype_elim.
