(* A PL equation is preserved by each FPL client. The only property of
   native execution used here is the characterization of its observations. *)
From Stdlib Require Import List.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import PLLogic PLRules Derived CtxEquiv Erase.
From Revive.FreshParam.codexClean Require Import Roadmap Inclusion ObservationTests.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean2.Interaction Require Import Dictionary.
From Revive.FreshParam.codexClean2.Target Require Import Observational.
From Revive.FreshParam.codexClean2.Rendezvous Require Import Simulation.
Import ListNotations.

Definition native : interpretation (fun _ => True) :=
  Interpretation Model.guard (fun _ => Dictionary.actual) NameTable.initial_names eq_refl eq_refl
    (fun G A _ => supplies_dictionaries G (hV Model.guard A)).

Lemma native_observation : adequate native Runtime.observer (Protocol.ready Runtime.empty).
Proof. intros m o typed _; destruct o; exact (ordinary_observation _ _ typed). Qed.

Theorem literal : literal_conservativity.
Proof.
  intros Γ B m n G T M N D. split; [exact (proj2 embed_typed _ _ _ _ M)|].
  split; [exact (proj2 embed_typed _ _ _ _ N)|]. intros K typed.
  apply (transfer_context _ _ _ native_observation Γ B m n G T M N D K typed).
  apply Forall_forall; trivial.
Qed.

(* A value is observed by returning it to a continuation. The same source
   equality can therefore be used at the project's computation boundary. *)
Local Lemma return_variable A V :
  subst_vl var_vty var_cty (scons V var_vl)
    (VThunk (ret A (var_vl 0))) = VThunk (ret A V).
Proof.
  unfold ret. cbn. f_equal. f_equal. f_equal.
  - apply f_equal with (f := fun X => TU (TArr X (var_cty 0))).
    rewrite renSubst_vty. rewrite rinstInst'_vty. apply ext_vty; reflexivity.
  - f_equal. rewrite renRen_vl. apply extRen_vl; reflexivity.
Qed.

Lemma return_equality Γ Δ Φ A V W :
  plV A = true -> Γ ⊢PLv V : A -> Γ ⨾ Δ ⨾ Φ ⊩ PEq A V W ->
  Γ ⨾ Δ ⨾ Φ ⊩ PEqC (FTy A) (ret A V) (ret A W).
Proof.
  intros HA HV equal.
  pose proof (eq_cong Γ Δ Φ A (TU (FTy A))
    (VThunk (ret A (var_vl 0))) V W) as congruence.
  rewrite !return_variable in congruence. apply congruence.
  - apply T_Thunk, T_Ret; [exact HA | apply T_Var; reflexivity].
  - apply T_Thunk, T_Ret; assumption.
  - exact equal.
Qed.

Lemma pure_return A : plV A = true -> plC (FTy A) = true.
Proof. unfold FTy; cbn; rewrite (proj1 pl_ren); intros ->; reflexivity. Qed.

Theorem literal_values Γ A v w :
  Forall (fun X => plV X = true) Γ -> plV A = true ->
  Γ ⊢PLv v : A -> Γ ⊢PLv w : A -> Γ ⨾ [] ⨾ [] ⊩ PEq A v w ->
  ctx_equiv_v FPL Γ v w A.
Proof.
  intros G T V W D. unfold ctx_equiv_v.
  apply (literal _ _ _ _ G (pure_return _ T) (T_Ret PL [] Γ A v T V) (T_Ret PL [] Γ A w T W)).
  exact (return_equality _ _ _ _ _ _ T V D).
Qed.

Print Assumptions literal.
Print Assumptions literal_values.
