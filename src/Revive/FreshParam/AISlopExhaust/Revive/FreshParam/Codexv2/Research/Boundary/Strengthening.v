(* Inverse typing for an injective context weakening. No inhabitant of
   a discarded type is needed, including at an abstract Case type. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv PLRules.
From Revive.FreshParam.Codex.Bridge Require Import WrapperSubst.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Patterns.
Import ListNotations.
Lemma fits_binder r Γ Δ A : fits r Γ Δ -> fits (up_ren r) (A::Γ) (A::Δ).
Proof. intros H [|i];[reflexivity|apply H]. Qed.
Lemma fits_type_binder r Γ Δ (f:vty->vty) : fits r Γ Δ -> fits r (map f Γ) (map f Δ).
Proof. intros H j;rewrite !nth_error_map H;reflexivity. Qed.
Lemma val_binder_ren r m : ren_cm (upRen_vty_vty id) (upRen_vty_cty id) (upRen_vty_vl r) m=ren_cm id id r m.
Proof. apply extRen_cm;intros [|i];reflexivity. Qed.
Lemma comp_binder_ren r m : ren_cm (upRen_cty_vty id) (upRen_cty_cty id) (upRen_cty_vl r) m=ren_cm id id r m.
Proof. apply extRen_cm;intros [|i];reflexivity. Qed.
Theorem reflect_variables :
 (forall v S Γ Δ r A, fits r Γ Δ -> FPL ∣ S ∣ Δ ⊢v ren_vl id id r v:A -> FPL ∣ S ∣ Γ ⊢v v:A) /\
 (forall m S Γ Δ r B, fits r Γ Δ -> FPL ∣ S ∣ Δ ⊢c ren_cm id id r m:B -> FPL ∣ S ∣ Γ ⊢c m:B).
Proof.
 apply vl_cm_ind;intros;match goal with T : FPL ∣ _ ∣ _ ⊢v _ : _ |- _ => cbn [ren_vl] in T;rewrite ?rinstId'_vty in T;inversion T;subst
 | T : FPL ∣ _ ∣ _ ⊢c _ : _ |- _ => cbn [ren_cm] in T;rewrite ?rinstId'_vty ?rinstId'_cty val_binder_ren in T || idtac;
 rewrite ?rinstId'_vty ?rinstId'_cty ?val_binder_ren ?comp_binder_ren in T;inversion T;subst end.
 all:try solve [match goal with H:fits ?r ?Γ ?Δ, E:nth_error ?Δ (?r ?i)=Some ?A |- _ => apply T_Var;rewrite -(H i);exact E end].
 all:try solve [econstructor;first [reflexivity|exact I|eassumption]].
 all:try solve [econstructor;eauto 8 using fits_binder,fits_type_binder].
 all:cbv beta iota zeta delta [upRen_vl_vl upRen_vl_vty upRen_vl_cty] in *;try solve [econstructor;eauto 8 using fits_binder,fits_type_binder].
Qed.
Lemma drop_variable Γ A m B : FPL ∣ [] ∣ A::Γ ⊢c ren_cm id id unscoped.shift m:B -> FPL ∣ [] ∣ Γ ⊢c m:B.
Proof. apply (proj2 reflect_variables m [] Γ (A::Γ));intros i;reflexivity. Qed.
