(* Ordinary higher-order Leibniz substitution, at any native value type. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Marked TypedDisplay StableValues DisplayedValues.

Definition read_equality {e G D A} (x y:Marked.operand id e G A) : Marked.assertion id e G D.
Proof.
 refine {|surface:=PEq A (native_value x) (native_value y);
   code:=PEq (hV e A) (value e (marked_value x)) (value e (marked_value y))|}.
 - apply FL_Eq;apply value_formation.
 - apply I_eq;apply value_elaboration.
 - apply L_Eq;apply value_typing.
Defined.
Definition equality {R e G D A} (x y:TypedDisplay.operand R e G A) : TypedDisplay.assertion R e G D.
Proof.
 refine {|display:=PEq A (term x) (term y);interpretation:=read_equality (operational x) (operational y)|}.
 apply SEq;apply value_proof.
Defined.
Theorem reflexivity {R e G D A} (H:list (TypedDisplay.assertion R e G D)) (x:TypedDisplay.operand R e G A) :
 TypedDisplay.sequent H (equality x x).
Proof. apply D_Refl,value_typing. Qed.
Theorem substitution {R e G D A} (V:reflexive_values R) (F:renames R) (S:substitutes R)
 H (φ:TypedDisplay.assertion R e (A::G) D) (x y:TypedDisplay.operand R e G A) :
 TypedDisplay.sequent H (equality x y) -> TypedDisplay.sequent H (instance V F S φ x) ->
 TypedDisplay.sequent H (instance V F S φ y).
Proof.
 intros E P;eapply D_Subst;[exact (code_formation (interpretation φ))|exact E|exact P].
Qed.
Theorem leibniz {e G D A} H (φ:TypedDisplay.assertion equal e (A::G) D) (x y:TypedDisplay.operand equal e G A) :
 TypedDisplay.sequent H (equality x y) -> TypedDisplay.sequent H (instance StableValues.reflexive renames_equal substitutes_equal φ x) ->
 TypedDisplay.sequent H (instance StableValues.reflexive renames_equal substitutes_equal φ y).
Proof. apply substitution. Qed.
Print Assumptions leibniz.
