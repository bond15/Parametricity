(* A source type-beta step creates an unused key on its translated left
   side. A fixed certificate can observe the resulting request for input. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLLogic Translate.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Abstraction.Conservativity Require Import Link.
From Revive.FreshParam.codexClean.ScriptReplay Require Import
  Soundness TypedInterface LiteralTransfer TwinMethods Exposure.
Import ListNotations.

Definition redex := TAppV (TLamV (Halt VTru)) TBool.
Definition result := Halt VTru.
Definition published m := WG [] TObs (trc m).

Lemma source_types : [] ⊢PLc redex : TObs /\ [] ⊢PLc result : TObs.
Proof.
  split.
  - exact (T_TAppV PL [] [] _ TObs TBool eq_refl
      (T_TLamV PL [] [] _ TObs (T_Halt _ _ _ _ (T_True _ _ _)))).
  - apply T_Halt, T_True.
Qed.

Lemma type_beta : [] ⨾ [] ⨾ [] ⊩ PEqC TObs redex result.
Proof.
  exact (D_BetaTV [] [] [] (Halt VTru) TObs TBool
    (T_Halt _ _ _ _ (T_True _ _ _)) eq_refl).
Qed.

Definition empty_certificate : certificate.
Proof. exists []; constructor. Defined.

Lemma empty_separates :
  test empty_certificate (published result) yes /\
  ~ test empty_certificate (published redex) yes.
Proof.
  split.
  - exact (end_reached [] yes).
  - apply (create_refuses_end _ [] _ (valid_observation yes)).
Qed.

Theorem fixed_script_shortcut_fails :
  valid [] [] [] (PEqC TObs redex result) /\
  ~ output [] TObs (published redex) (published result).
Proof.
  split; [apply soundness, type_beta | ].
  intros related. destruct empty_separates as [accepts rejects].
  apply rejects. apply (proj2 (ground_tests _ _ related [] yes)). exact accepts.
Qed.

Print Assumptions fixed_script_shortcut_fails.
