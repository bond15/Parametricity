(* Logical core over the repository's FPL terms. Program-specific principles
   are parameters of the sequent calculus. Empty theory suffices for the
   allocation algebra elimination below. The rule names follow the existing
   FPLLogic reference to make the source of the logical rules auditable. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export PLLogic.
Import ListNotations.

Notation "Γ ⊢Fv V : A" := (vtyped FPL [] Γ V A) (at level 70, V at next level).
Notation "Γ ⊢Fc M : B" := (ctyped FPL [] Γ M B) (at level 70, M at next level).

Reserved Notation "Γ ⨾ Δ ⊢ₗF e : τ" (at level 70, Δ at next level, e at next level).
Reserved Notation "Γ ⨾ Δ ⨾ Φ ⊩F φ" (at level 70, Δ at next level, Φ at next level, φ at level 98).

Inductive fltyped : list vty -> list lty -> ltm -> lty -> Prop :=
| FL_Var Γ Δ i τ :
    nth_error Δ i = Some τ ->
    Γ ⨾ Δ ⊢ₗF var_ltm i : τ
| FL_LamV Γ Δ A e τ :
    A :: Γ ⨾ Δ ⊢ₗF e : τ ->
    Γ ⨾ Δ ⊢ₗF LLamV A e : LArrV A τ
| FL_AppV Γ Δ A e V τ :
    Γ ⨾ Δ ⊢ₗF e : LArrV A τ -> Γ ⊢Fv V : A ->
    Γ ⨾ Δ ⊢ₗF LAppV e V : τ
| FL_LamL Γ Δ τ e σ :
    Γ ⨾ τ :: Δ ⊢ₗF e : σ ->
    Γ ⨾ Δ ⊢ₗF LLamL τ e : LArrL τ σ
| FL_AppL Γ Δ τ σ e e' :
    Γ ⨾ Δ ⊢ₗF e : LArrL τ σ -> Γ ⨾ Δ ⊢ₗF e' : τ ->
    Γ ⨾ Δ ⊢ₗF LAppL e e' : σ
| FL_Eq Γ Δ A V W :
    Γ ⊢Fv V : A -> Γ ⊢Fv W : A ->
    Γ ⨾ Δ ⊢ₗF (V =[A] W) : LProp
| FL_Imp Γ Δ φ ψ :
    Γ ⨾ Δ ⊢ₗF φ : LProp -> Γ ⨾ Δ ⊢ₗF ψ : LProp ->
    Γ ⨾ Δ ⊢ₗF (φ ⇒ ψ) : LProp
| FL_AllV Γ Δ A φ :
    A :: Γ ⨾ Δ ⊢ₗF φ : LProp ->
    Γ ⨾ Δ ⊢ₗF (∀ᵥ A, φ) : LProp
| FL_AllL Γ Δ τ φ :
    Γ ⨾ τ :: Δ ⊢ₗF φ : LProp ->
    Γ ⨾ Δ ⊢ₗF (∀ₗ τ, φ) : LProp
| FL_AllTV Γ Δ φ :
    shiftV Γ ⨾ shiftLV Δ ⊢ₗF φ : LProp ->
    Γ ⨾ Δ ⊢ₗF PAllTV φ : LProp
| FL_AllTC Γ Δ φ :
    shiftC Γ ⨾ shiftLC Δ ⊢ₗF φ : LProp ->
    Γ ⨾ Δ ⊢ₗF PAllTC φ : LProp
| FL_Adm Γ Δ B B' R :
    Γ ⨾ Δ ⊢ₗF R : CRel B B' ->
    Γ ⨾ Δ ⊢ₗF PAdm B B' R : LProp
where "Γ ⨾ Δ ⊢ₗF e : τ" := (fltyped Γ Δ e τ).

Definition axiom_family := list vty -> list lty -> ltm -> Prop.
Section deduction.
Variable axioms : axiom_family.
Inductive fderiv : list vty -> list lty -> list ltm -> ltm -> Prop :=
| F_Axiom Γ Δ Φ φ : axioms Γ Δ φ -> Γ ⨾ Δ ⨾ Φ ⊩F φ
| F_Hyp Γ Δ Φ φ :
    In φ Φ ->
    Γ ⨾ Δ ⨾ Φ ⊩F φ
| F_Conv Γ Δ Φ φ ψ :
    Γ ⨾ Δ ⨾ Φ ⊩F φ -> lconv φ ψ ->
    Γ ⨾ Δ ⨾ Φ ⊩F ψ
(* implication *)
| F_ImpI Γ Δ Φ φ ψ :  Γ ⨾ Δ ⨾ φ :: Φ ⊩F ψ -> Γ ⨾ Δ ⨾ Φ ⊩F φ ⇒ ψ
| F_ImpE Γ Δ Φ φ ψ :  Γ ⨾ Δ ⨾ Φ ⊩F φ ⇒ ψ -> Γ ⨾ Δ ⨾ Φ ⊩F φ -> Γ ⨾ Δ ⨾ Φ ⊩F ψ
(* ∀ over values *)
| F_AllVI Γ Δ Φ A φ :
    A :: Γ ⨾ Δ ⨾ map lift_vl Φ ⊩F φ ->
    Γ ⨾ Δ ⨾ Φ ⊩F ∀ᵥ A, φ
| F_AllVE Γ Δ Φ A φ V :
    Γ ⨾ Δ ⨾ Φ ⊩F ∀ᵥ A, φ -> Γ ⊢Fv V : A ->
    Γ ⨾ Δ ⨾ Φ ⊩F instP_vl φ V
(* ∀ over logical terms *)
| F_AllLI Γ Δ Φ τ φ :
    Γ ⨾ τ :: Δ ⨾ map lift_ltm Φ ⊩F φ ->
    Γ ⨾ Δ ⨾ Φ ⊩F ∀ₗ τ, φ
| F_AllLE Γ Δ Φ τ φ e :
    Γ ⨾ Δ ⨾ Φ ⊩F ∀ₗ τ, φ -> Γ ⨾ Δ ⊢ₗF e : τ ->
    Γ ⨾ Δ ⨾ Φ ⊩F instP_ltm φ e
(* ∀ over value types and computation types *)
| F_AllTVI Γ Δ Φ φ :
    shiftV Γ ⨾ shiftLV Δ ⨾ map lift_vty Φ ⊩F φ ->
    Γ ⨾ Δ ⨾ Φ ⊩F PAllTV φ
| F_AllTVE Γ Δ Φ φ A :
    Γ ⨾ Δ ⨾ Φ ⊩F PAllTV φ ->
    Γ ⨾ Δ ⨾ Φ ⊩F instP_vty φ A
| F_AllTCI Γ Δ Φ φ :
    shiftC Γ ⨾ shiftLC Δ ⨾ map lift_cty Φ ⊩F φ ->
    Γ ⨾ Δ ⨾ Φ ⊩F PAllTC φ
| F_AllTCE Γ Δ Φ φ B :
    Γ ⨾ Δ ⨾ Φ ⊩F PAllTC φ ->
    Γ ⨾ Δ ⨾ Φ ⊩F instP_cty φ B
(* equality of values: reflexivity and Leibniz substitution *)
| F_Refl Γ Δ Φ A V :
    Γ ⊢Fv V : A ->
    Γ ⨾ Δ ⨾ Φ ⊩F V =[A] V
| F_Subst Γ Δ Φ A V W φ :
    A :: Γ ⨾ Δ ⊢ₗF φ : LProp ->
    Γ ⨾ Δ ⨾ Φ ⊩F V =[A] W -> Γ ⨾ Δ ⨾ Φ ⊩F instP_vl φ V ->
    Γ ⨾ Δ ⨾ Φ ⊩F instP_vl φ W
where "Γ ⨾ Δ ⨾ Φ ⊩F φ" := (fderiv Γ Δ Φ φ).
End deduction.
Definition empty : axiom_family := fun _ _ _ => False.
Notation "Γ ⨾ Δ ⨾ Φ ⊩₀ φ" := (fderiv empty Γ Δ Φ φ)
 (at level 70, Δ at next level, Φ at next level, φ at level 98).
