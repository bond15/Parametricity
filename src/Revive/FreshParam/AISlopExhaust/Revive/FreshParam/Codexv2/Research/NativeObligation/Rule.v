(* Native allocation can discharge a locally supplied case when the
   conclusion is an equation about computations already in scope.
   The allocation schemas are Drop and the internalized XiNew rule.
   The ordinary force/thunk beta equation lets an answer be any program. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
Import ListNotations.
Local Notation wk := (ren_cm id id shift).

Inductive allocation : axiom_family :=
| force_thunk Γ Δ B m : Γ ⊢Fc m:B -> allocation Γ Δ (PEqC B (Force (VThunk m)) m)
| drop Γ Δ A B m : Γ ⊢Fc m:B ->
  allocation Γ Δ (PEqC B (New A (wk m)) m)
| scope Γ Δ A B m n : TCase A::Γ ⊢Fc m:B -> TCase A::Γ ⊢Fc n:B ->
  allocation Γ Δ (PImp (PAllV (TCase A) (PEqC B m n)) (PEqC B (New A m) (New A n))).

Definition proves := fderiv allocation.
Definition predicate (G:list vty) (D:list lty) (p:ltm) := fltyped G D p LProp.

Lemma lift_eq B m n : lift_vl (PEqC B m n) = PEqC B (wk m) (wk n).
Proof. unfold lift_vl,PEqC;cbn [ren_ltm ren_vl ren_vty];now rewrite rinstId'_cty. Qed.
Lemma instantiate_lift p v : instP_vl (lift_vl p) v=p.
Proof. unfold instP_vl,lift_vl;rewrite renSubst_ltm;apply idSubst_ltm;reflexivity. Qed.
Lemma instantiate_top A v : instP_vl (PEq A (var_vl 0) (var_vl 0)) v = PEq A v v.
Proof. unfold instP_vl;cbn [subst_ltm subst_vl];now rewrite instId'_vty. Qed.
Lemma wk_typed G A B m : G ⊢Fc m:B -> A::G ⊢Fc wk m:B.
Proof. intro T;pose proof (typed_wk _ _ _ _ _ A (T_Thunk _ _ _ _ _ T)) as H;inversion H;subst;assumption. Qed.
Lemma wk_value G A X v : G ⊢Fv v:X -> A::G ⊢Fv ren_vl id id shift v:X.
Proof. apply typed_wk. Qed.

Lemma eq_sym G D H A v w : G ⊢Fv v:A -> proves G D H (PEq A v w) -> proves G D H (PEq A w v).
Proof.
 intros V E. pose proof (F_Subst allocation G D H A v w (PEq A (var_vl 0) (ren_vl id id shift v))
  ltac:(apply FL_Eq;[apply T_Var;reflexivity|apply wk_value,V]) E) as R.
 unfold instP_vl in R;cbn [subst_ltm subst_vl] in R;rewrite !instId'_vty,!subst_vl_shift in R.
 apply R,F_Refl,V.
Qed.
Lemma eq_trans G D H A u v w : G ⊢Fv u:A -> proves G D H (PEq A u v) ->
 proves G D H (PEq A v w) -> proves G D H (PEq A u w).
Proof.
 intros U E F. pose proof (F_Subst allocation G D H A v w (PEq A (ren_vl id id shift u) (var_vl 0))
  ltac:(apply FL_Eq;[apply wk_value,U|apply T_Var;reflexivity]) F) as R.
 unfold instP_vl in R;cbn [subst_ltm subst_vl] in R;rewrite !instId'_vty,!subst_vl_shift in R. apply R,E.
Qed.

Theorem descend G D H A B m n : G ⊢Fc m:B -> G ⊢Fc n:B ->
 proves (TCase A::G) D (map lift_vl H) (lift_vl (PEqC B m n)) -> proves G D H (PEqC B m n).
Proof.
 intros M N K. rewrite lift_eq in K.
 eapply eq_trans;[apply T_Thunk,M|apply eq_sym;[apply T_Thunk,T_New;[reflexivity|apply wk_typed,M]|apply F_Axiom,drop,M]|].
 eapply eq_trans;[apply T_Thunk,T_New;[reflexivity|apply wk_typed,M]| |apply F_Axiom,drop,N].
 eapply F_ImpE;[apply F_Axiom,scope;apply wk_typed;assumption|apply F_AllVI,K].
Qed.
Print Assumptions descend.
