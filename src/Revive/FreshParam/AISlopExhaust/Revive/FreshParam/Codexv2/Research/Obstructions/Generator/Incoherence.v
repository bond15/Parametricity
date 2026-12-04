(* An ordinary identity-extension proof uses its two operand marks
   consistently. Independently choosing representatives for repetitions
   of a displayed operand can change whether that marked assertion is
   derivable in the free allocator theory. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Values.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Marked TypedDisplay Native IdentityRule.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Equality Incomplete FreshFormulas Presentation.
Import ListNotations.

Local Notation A := (TU TObs).
Local Notation done := (VThunk Incomplete.finish).
Local Notation extra := (VThunk Incomplete.unused).
Lemma extra_eq : vequation [] A done extra.
Proof.
 apply value_sym,value_thunk,equation_rule;[apply T_New;[reflexivity|apply T_Halt,T_True]|apply T_Halt,T_True|].
 apply (drop TBool Incomplete.finish).
Qed.
Lemma operands : exists x z:Native.operand schematic [] A,
 term x=done /\ native_value (operational x)=done /\ term z=done /\ native_value (operational z)=extra.
Proof.
 destruct (Marked.all_values id schematic [] A done (fun _ _ _ T=>T) basic_pl
     ltac:(apply T_Thunk,T_Halt,T_True)) as [w W].
 destruct (Marked.all_values id schematic [] A extra (fun _ _ _ T=>T) basic_pl
     ltac:(apply T_Thunk,T_New;[reflexivity|apply T_Halt,T_True])) as [u U].
 exists {|term:=done;operational:=w;value_proof:=ltac:(rewrite W;apply value_refl,T_Thunk,T_Halt,T_True)|}.
 exists {|term:=done;operational:=u;value_proof:=ltac:(rewrite U;exact extra_eq)|}.
 repeat split;auto.
Qed.
Lemma fails_free (x z:Native.operand schematic [] A) :
 native_value (operational x)=done -> native_value (operational z)=extra ->
 ~Native.sequent [] (@Equality.equality vequation schematic [] [] A z x).
Proof.
 intros X Z D;apply Incomplete.private_allocation_missing.
 pose proof (Marked.forget id [] [] [] (interpretation (@Equality.equality vequation schematic [] [] A z x)) D) as E.
 change (FreshFormulas.normalized_proves id [] [] [] (PEq A (native_value (operational z)) (native_value (operational x)))) in E.
 unfold FreshFormulas.normalized_proves in E;rewrite Presentation.leaves_identity,X,Z in E;exact E.
Qed.
Theorem reflexivity_marks : exists p q:Native.assertion schematic [] [],
 display p=PEq A done done /\ display q=PEq A done done /\ Native.sequent [] p /\ ~Native.sequent [] q.
Proof.
 destruct operands as (x&z&X&Y&Z&U);exists (Equality.equality x x),(Equality.equality z x).
 split;[change (PEq A (term x) (term x)=PEq A done done);now rewrite X|].
 split;[change (PEq A (term z) (term x)=PEq A done done);now rewrite X,Z|].
 split;[apply Equality.reflexivity|apply fails_free;assumption].
Qed.

Definition identity_law := PIff (app2 (relV A eqEnv) done done) (PEq A done done).
Theorem identity_marks : exists p q:Native.assertion schematic [] [],
 display p=identity_law /\ display q=identity_law /\ Native.sequent [] p /\ ~Native.sequent [] q.
Proof.
 destruct operands as (x&z&X&Y&Z&U).
 destruct (ordinary_value [] [] A eq_refl x x) as (p&P&DP).
 destruct (value_relation [] [] A eq_refl (ordinary_formation [] [] A eq_refl)) as (r&R&C).
 set (rel:=value_apply (value_apply r x) x). set (mixed:=@Equality.equality vequation schematic [] [] A z x).
 exists p,(equivalence basic_pl rel mixed);split;[rewrite P,X;reflexivity|].
 split;[rewrite equivalence_display;change (PIff (app2 (display r) (term x) (term x)) (PEq A (term z) (term x))=identity_law);rewrite R,X,Z;reflexivity|].
 split;[apply DP|]. intro D;apply (fails_free x z Y U).
 apply (D_IffE1 _ _ _ (code (interpretation rel)) (code (interpretation mixed))).
 - exact D.
 - exact (code_formation (interpretation mixed)).
 - change (hG schematic [] ⨾ [] ⨾ [] ⊩ app2 (code (interpretation r)) (value schematic (Marked.marked_value (operational x)))
    (value schematic (Marked.marked_value (operational x)))).
   rewrite C;eapply D_ConvB;[|apply eqR_conv];apply D_Refl;exact (value_typing (operational x)).
Qed.
Print Assumptions reflexivity_marks.
Print Assumptions identity_marks.
