(* A syntactic interpretation of higher-order assertions. Every free
   predicate is used at its stated sort. The only condition imposed at
   that sort is that its proposition-valued results admit fresh descent. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import Rule Modality Structural Quantifiers.
Import ListNotations.

Definition val_app f := LAppV (lift_vl f) (var_vl 0).
Definition pred_app f := LAppL (lift_ltm f) (var_ltm 0).
Fixpoint good t f :=
 match t with
 | LProp => PImp (J f) f
 | LArrV A t => PAllV A (good t (val_app f))
 | LArrL s t => PAllL s (PImp (good s (var_ltm 0)) (good t (pred_app f)))
 end.

Fixpoint translate e :=
 match e with
 | var_ltm i => var_ltm i
 | LLamV A e => LLamV A (translate e) | LAppV f v => LAppV (translate f) v
 | LLamL t e => LLamL t (translate e) | LAppL f e => LAppL (translate f) (translate e)
 | PEq A v w => J (PEq A v w)
 | PImp p q => PImp (translate p) (translate q)
 | PAllV A p => PAllV A (translate p)
 | PAllL t p => PAllL t (PImp (good t (var_ltm 0)) (translate p))
 | PAllTV p => PAllTV (under_case (var_vty 0) (translate p))
 | PAllTC p => PAllTC (translate p)
 | PAdm A B f => J (PAdm A B (translate f))
 end.

Lemma val_ren f a b g l : ren_ltm a b (up_ren g) l (val_app f) = val_app (ren_ltm a b g l f).
Proof. unfold val_app,lift_vl;cbn [ren_ltm ren_vl];rewrite !renRen_ltm;f_equal;apply extRen_ltm;reflexivity. Qed.
Lemma pred_ren f a b g l : ren_ltm a b g (up_ren l) (pred_app f) = pred_app (ren_ltm a b g l f).
Proof. unfold pred_app,lift_ltm;cbn [ren_ltm];rewrite !renRen_ltm;f_equal;apply extRen_ltm;reflexivity. Qed.
Lemma good_ren t : forall f a b g l,
 ren_ltm a b g l (good t f) = good (ren_lty a b t) (ren_ltm a b g l f).
Proof.
 induction t;intros;cbn [good ren_ltm ren_lty];rewrite ?J_ren;try reflexivity.
 - rewrite IHt,val_ren;reflexivity.
 - rewrite IHt1,IHt2,pred_ren;reflexivity.
Qed.
Lemma translate_ren e : forall a b g l,
 translate (ren_ltm a b g l e) = ren_ltm a b g l (translate e).
Proof.
 induction e;intros;cbn [translate ren_ltm];rewrite ?J_ren,?good_ren,?case_ren,?IHe,?IHe1,?IHe2;reflexivity.
Qed.

Lemma val_sub f a b g l :
 subst_ltm (up_vl_vty a) (up_vl_cty b) (up_vl_vl g) (up_vl_ltm l) (val_app f) =
 val_app (subst_ltm a b g l f).
Proof.
 unfold val_app,lift_vl;cbn [subst_ltm subst_vl]. rewrite renSubst_ltm,substRen_ltm;f_equal;apply ext_ltm;reflexivity.
Qed.
Lemma pred_sub f a b g l :
 subst_ltm (up_ltm_vty a) (up_ltm_cty b) (up_ltm_vl g) (up_ltm_ltm l) (pred_app f) =
 pred_app (subst_ltm a b g l f).
Proof.
 unfold pred_app,lift_ltm;cbn [subst_ltm]. rewrite renSubst_ltm,substRen_ltm;f_equal;apply ext_ltm;reflexivity.
Qed.
Lemma good_sub t : forall f a b g l,
 subst_ltm a b g l (good t f) = good (subst_lty a b t) (subst_ltm a b g l f).
Proof.
 induction t;intros;cbn [good subst_ltm subst_lty];rewrite ?J_sub;try reflexivity.
 - rewrite IHt,val_sub;f_equal. f_equal. apply ext_lty;intro i;
   unfold up_vl_vty,up_vl_cty,funcomp;rewrite ?rinstId'_vty,?rinstId'_cty;reflexivity.
 - rewrite IHt1,IHt2,pred_sub;f_equal;f_equal;f_equal;apply ext_lty;intro i;
   unfold up_ltm_vty,up_ltm_cty,funcomp;rewrite ?rinstId'_vty,?rinstId'_cty;reflexivity.
Qed.
Lemma case_sub A p a b g l : subst_ltm a b g l (under_case A p) = under_case (subst_vty a b A) (subst_ltm a b g l p).
Proof.
 unfold under_case,lift_vl;cbn [subst_ltm subst_vty];rewrite renSubst_ltm,substRen_ltm;f_equal;apply ext_ltm;reflexivity.
Qed.

Ltac lifted_assignment :=
 apply ext_ltm;intros [|i];unfold up_vl_ltm,up_ltm_ltm,up_vty_ltm,up_cty_ltm,funcomp,scons;
 cbn;rewrite ?translate_ren;reflexivity.
Theorem translate_sub e : forall a b g l,
 translate (subst_ltm a b g l e) = subst_ltm a b g (fun i=>translate (l i)) (translate e).
Proof.
 induction e;intros;cbn [translate subst_ltm];rewrite ?J_sub,?good_sub,?case_sub,?IHe,?IHe1,?IHe2;
 repeat first [reflexivity|solve [lifted_assignment]|
   solve [apply ext_lty;intro i;unfold up_ltm_vty,up_ltm_cty,funcomp;rewrite ?rinstId'_vty,?rinstId'_cty;reflexivity]|f_equal].
Qed.
Lemma at_value p x : translate (instP_vl p x) = instP_vl (translate p) x.
Proof. unfold instP_vl;rewrite translate_sub;reflexivity. Qed.
Lemma at_predicate p x : translate (instP_ltm p x) = instP_ltm (translate p) (translate x).
Proof. unfold instP_ltm;rewrite translate_sub;apply ext_ltm;intros [|i];reflexivity. Qed.
Lemma at_type p A : translate (instP_vty p A) = instP_vty (translate p) A.
Proof. unfold instP_vty;rewrite translate_sub;reflexivity. Qed.
Lemma at_ctype p B : translate (instP_cty p B) = instP_cty (translate p) B.
Proof. unfold instP_cty;rewrite translate_sub;reflexivity. Qed.
Print Assumptions translate_sub.
