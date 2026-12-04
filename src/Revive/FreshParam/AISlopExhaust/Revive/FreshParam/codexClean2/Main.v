(* The wrapped interface is obtained by applying the boundary adapters to
   literal contextual equivalence. Literal.v can be checked independently. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLLogic PLRules Derived Translate CtxEquiv.
From Revive.FreshParam.codexClean Require Import Roadmap.
From Revive.FreshParam.codexClean2 Require Import Literal Boundary.
Import ListNotations.

Definition literal := Literal.literal.
Definition literal_values := Literal.literal_values.

Theorem wrapped : wrapped_transfer.
Proof.
  intros Γ B m n G T M N D.
  apply (publish Γ B m n G T M N), (literal Γ B m n G T M N D).
Qed.

Theorem wrapped_values Γ A v w :
  Forall (fun X => plV X = true) Γ -> plV A = true ->
  Γ ⊢PLv v : A -> Γ ⊢PLv w : A -> Γ ⨾ [] ⨾ [] ⊩ PEq A v w ->
  map trV Γ ⊢FPL WG Γ (FTy A) (trc (ret A v)) ≅ WG Γ (FTy A) (trc (ret A w)) : trC (FTy A).
Proof.
  intros G T V W D.
  apply (publish _ _ _ _ G (pure_return _ T) (T_Ret PL [] Γ A v T V) (T_Ret PL [] Γ A w T W)).
  exact (literal_values _ _ _ _ G T V W D).
Qed.

Print Assumptions literal.
Print Assumptions wrapped.
Print Assumptions literal_values.
Print Assumptions wrapped_values.
