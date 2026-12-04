(* Native equational presentations of a split interface's value graph. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Adapters AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Marked TypedDisplay.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Native Equality.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Congruence Values Patterns Fusion Retraction Positive PositiveGraph.
Import ListNotations.
Definition present_operand {e G A} x (u:Marked.operand id e G A) (E:vequation G A x (native_value u)) : Native.operand e G A :=
 {|term:=x;operational:=u;value_proof:=E|}.

Theorem native_equation_mark e G D A v w : plenv e -> vequation G A v w ->
 exists q:Native.assertion e G D,display q=PEq A v w /\ forall H, Native.sequent H q.
Proof.
 intros E Q;pose proof (proj2 (veq_typed _ _ _ _ Q)) as T.
 destruct (Marked.all_values id e G A w (fun _ _ _ P=>P) E T) as [u Eq].
 assert (Qv:vequation G A v (native_value u)) by now rewrite Eq.
 assert (Qw:vequation G A w (native_value u)) by (rewrite Eq;apply value_refl,T).
 exists (Equality.equality (present_operand v u Qv) (present_operand w u Qw));split;[reflexivity|].
 intro H;apply D_Refl;apply value_typing.
Qed.

Lemma export_eq G A y : plV A=true -> G ⊢Fv y:A -> shaped A y ->
 equation G (FTy A) (return_map true false A (converted false true A y)) (ret A y).
Proof.
 intros P Y S;pose proof (converted_typed false true A G y P S Y) as X.
 eapply transitivity_rule.
 - apply evaluate;[exact (return_typed true false G A _ P X)|apply returned_reduction,converted_shape,S].
 - apply same_return;eapply value_trans;[apply (proj1 fusion A false true false G y P S Y)|apply (proj1 units A G y P S Y)].
Qed.
Lemma import_eq G A z : plV A=true -> G ⊢Fv z:trV A -> shaped A z ->
 equation G (FTy A) (return_map true false A z) (ret A (converted true false A z)).
Proof. intros P Z S;apply evaluate;[exact (return_typed true false G A z P Z)|apply returned_reduction,S]. Qed.
Theorem export_mark e G D A y : plenv e -> plV A=true -> G ⊢Fv y:A -> shaped A y ->
 exists q:Native.assertion e G D,display q=graph A (converted false true A y) y /\ forall H, Native.sequent H q.
Proof. intros E P Y S;apply native_equation_mark;[exact E|apply value_thunk,export_eq;assumption]. Qed.
Theorem import_mark e G D A z : plenv e -> plV A=true -> G ⊢Fv z:trV A -> shaped A z ->
 exists q:Native.assertion e G D,display q=graph A z (converted true false A z) /\ forall H, Native.sequent H q.
Proof. intros E P Z S;apply native_equation_mark;[exact E|apply value_thunk,import_eq;assumption]. Qed.
Corollary closed_export A y : plV A=true -> [] ⊢Fv y:A ->
 exists q:Native.assertion schematic [] [],display q=graph A (converted false true A y) y /\ Native.sequent [] q.
Proof. intros P Y;destruct (export_mark schematic [] [] A y basic_pl P Y (atom_value [] A y (Forall_nil _) Y)) as (q & Q & U).
 exists q;split;[exact Q|apply U]. Qed.
Corollary closed_import A z : plV A=true -> [] ⊢Fv z:trV A ->
 exists q:Native.assertion schematic [] [],display q=graph A z (converted true false A z) /\ Native.sequent [] q.
Proof.
 intros P Z;assert (S:shaped A z) by (apply (proj2 (shaped_view A true z));exact (atom_value [] (trV A) z (Forall_nil _) Z)).
 destruct (import_mark schematic [] [] A z basic_pl P Z S) as (q & Q & U). exists q;split;[exact Q|apply U].
Qed.
Print Assumptions closed_export.
Print Assumptions closed_import.
