(* PL equational evidence can be used under every formula constructor
   of finite-type, observable higher-order logic at the public interface. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLRules Translate CtxEquiv.
From Revive.FreshParam.Codex.Abstraction.Conservativity Require Transfer.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import PublicPredicates KeylessHOL ProgramPredicates.
Import ListNotations.
Section program.
Context (G:list vty) (B:cty) (PG:Forall (fun A=>plV A=true) G) (PB:plC B=true).
Local Notation S := (interface G B PG PB).
Definition hat {D} m (M:G ⊢PLc m:B) : term D S :=
 @TConst D S (source G B m M) (translated G B m M) (hat_represents G B PG PB m M).
Definition test := map (public S) truth.
Theorem all_tests m n (M:G ⊢PLc m:B) (N:G ⊢PLc n:B) :
 G ⨾ [] ⨾ [] ⊩ PEqC B m n -> forall p:test,
 run p (translated G B m M) <-> run p (translated G B n N).
Proof.
 intros D p;apply (respects p),public_equality.
 exact (Transfer.wrapped G B m n PG PB M N D).
Qed.
Theorem public_substitution {D} (p:term (product D S) (identical truth)) m n
 (M:G ⊢PLc m:B) (N:G ⊢PLc n:B) : G ⨾ [] ⨾ [] ⊩ PEqC B m n ->
 forall h,public_truth p (h,translated G B m M) <-> public_truth p (h,translated G B n N).
Proof.
 intros E h;apply (respects (public_denotation (interpret p))).
 split;[apply reflex|apply public_equality;exact (Transfer.wrapped G B m n PG PB M N E)].
Qed.
Theorem transfer_in_logic {D} m n (M:G ⊢PLc m:B) (N:G ⊢PLc n:B) H :
 G ⨾ [] ⨾ [] ⊩ PEqC B m n -> public_consequence H (@TEq D S (hat m M) (hat n N)).
Proof. intros E h _;apply public_equality;exact (Transfer.wrapped G B m n PG PB M N E). Qed.
End program.
Print Assumptions all_tests.
Print Assumptions public_substitution.
Print Assumptions transfer_in_logic.
