(* The same native syntax is used in the operational theorem and the
   conditional deep proof rule. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export Translate.
Import ListNotations.

Definition consumer B := TAllV (TArr (TCase (var_vty 0)) (TArr (var_vty 0) (ren_cty unscoped.shift id B))).
Definition application f A := New A (App (TAppV (ren_cm id id unscoped.shift f) A) (var_vl 0)).
Definition consume f A v := App (application f A) v.
Lemma unused_result B A : vinst (ren_cty unscoped.shift id B) A = B.
Proof. unfold vinst;rewrite renSubst_cty;apply idSubst_cty;reflexivity. Qed.
Lemma consume_typed Γ B f A v : FPL ∣ [] ∣ Γ ⊢c f:consumer B -> FPL ∣ [] ∣ Γ ⊢v v:A ->
 FPL ∣ [] ∣ Γ ⊢c consume f A v:B.
Proof.
 intros F V. unfold consume. eapply T_App;[|exact V]. apply T_New;[reflexivity|].
 eapply T_App;[|apply T_Var;reflexivity].
 replace (TArr (TCase A) (TArr A B)) with
 (vinst (TArr (TCase (var_vty 0)) (TArr (var_vty 0) (ren_cty unscoped.shift id B))) A).
 - apply T_TAppV;[exact I|apply typed_cwk;exact F].
 - cbn [vinst subst_cty subst_vty];rewrite <- (unused_result B A) at 2;reflexivity.
Qed.

