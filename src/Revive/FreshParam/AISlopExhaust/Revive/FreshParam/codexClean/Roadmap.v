(* The transfer problem, stated entirely in the object languages. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLLogic Translate CtxEquiv.
Import ListNotations.

Definition wrapped_transfer : Prop :=
  forall Γ B M N,
    Forall (fun A => plV A = true) Γ -> plC B = true ->
    Γ ⊢PLc M : B -> Γ ⊢PLc N : B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B M N ->
    map trV Γ ⊢FPL WG Γ B (trc M) ≅ WG Γ B (trc N) : trC B.

Definition literal_conservativity : Prop :=
  forall Γ B M N,
    Forall (fun A => plV A = true) Γ -> plC B = true ->
    Γ ⊢PLc M : B -> Γ ⊢PLc N : B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B M N ->
    Γ ⊢FPL M ≅ N : B.
