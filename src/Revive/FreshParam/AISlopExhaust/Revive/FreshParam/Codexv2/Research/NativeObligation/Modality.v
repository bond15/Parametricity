(* A proposition may be used by a continuation returning any native
   computation equation. Answer computations cannot mention a fresh
   case introduced while establishing that proposition. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import Rule.
Import ListNotations.

Definition shift_answer := ren_ltm id shift sh2 id.
Definition answer := PEqC (var_cty 0) (Force (var_vl 1)) (Force (var_vl 0)).
Definition testing p e := PImp (PImp p e) e.
Definition J p := PAllTC (PAllV (TU (var_cty 0)) (PAllV (TU (var_cty 0))
  (testing (shift_answer p) answer))).
Definition lifting p := lift_vl (lift_vl (lift_cty p)).
Lemma lifting_is_shift p : lifting p=shift_answer p.
Proof. unfold lifting,lift_vl,lift_cty,shift_answer;rewrite !renRen_ltm;apply extRen_ltm;reflexivity. Qed.

(* Simultaneous substitution applies to all four variable classes. *)
Lemma J_ren p a b g l : ren_ltm a b g l (J p) = J (ren_ltm a b g l p).
Proof. unfold J,testing,answer,shift_answer,PEqC;cbn [ren_ltm ren_vty ren_cty ren_vl ren_cm].
 rewrite !renRen_ltm;f_equal;f_equal;f_equal;f_equal;f_equal;apply extRen_ltm;reflexivity. Qed.
Lemma J_sub p a b g l : subst_ltm a b g l (J p) = J (subst_ltm a b g l p).
Proof.
 unfold J,testing,answer,shift_answer,PEqC;cbn [subst_ltm subst_vty subst_cty subst_vl subst_cm].
 rewrite renSubst_ltm,substRen_ltm;f_equal;f_equal;f_equal;f_equal;f_equal;apply ext_ltm;intro i;
 unfold sh2,up_cty_ltm,up_cty_vl,up_vl_ltm,up_vl_cty,up_vl_vty,up_ltm_vl,up_vl_vl,
 up_cty_cty,up_cty_vty,funcomp,scons;cbn;rewrite ?renRen_ltm,?renRen_vl;
 try first [reflexivity|apply extRen_ltm;reflexivity|apply extRen_vl;reflexivity].
 all:now rewrite ?rinstId'_vty,?rinstId'_cty.
Qed.

Lemma lifted_member p H : In p H ->
 In (shift_answer p) (map lift_vl (map lift_vl (map lift_cty H))).
Proof. intros I;rewrite <-lifting_is_shift;unfold lifting;repeat apply in_map;exact I. Qed.

Theorem unit G D H p : proves G D H (PImp p (J p)).
Proof.
 apply F_ImpI,F_AllTCI,F_AllVI,F_AllVI,F_ImpI.
 eapply F_ImpE;[apply F_Hyp;left;reflexivity|].
 apply F_Hyp;right;apply lifted_member;left;reflexivity.
Qed.

Definition observe B x y := PEqC B (Force x) (Force y).
Definition body p := match p with PAllV _ t | PAllTC t => t | _ => p end.
Definition openV p v := instP_vl (body p) v.
Definition openC p B := instP_cty (body p) B.
Lemma specialize_test p B x y : openV (openV (openC (J p) B) x) y = testing p (observe B x y).
Proof.
 unfold openV,openC,instP_vl,instP_cty,J,testing,shift_answer,answer,observe,PEqC.
 cbn [body subst_ltm subst_vty subst_cty subst_vl subst_cm].
 rewrite renSubst_ltm,!substSubst_ltm.
 cbn [up_vl_vl up_vl_ltm up_cty_ltm up_vl_vty up_vl_cty funcomp scons subst_vl].
 rewrite ?renSubst_vl,?instId'_cty,?rinstId'_cty,?instId'_cty.
 repeat first [reflexivity|solve [apply idSubst_ltm;reflexivity]|solve [apply idSubst_vl;reflexivity]|f_equal].
 all:unfold up_vl_cty,up_vl_vl,funcomp,scons;cbn;rewrite ?rinstId'_cty,?subst_vl_shift;try reflexivity;rewrite renSubst_vl;apply idSubst_vl;reflexivity.
Qed.

Theorem test_at G D H p B x y : G ⊢Fv x:TU B -> G ⊢Fv y:TU B ->
 proves G D H (J p) -> proves G D H (testing p (observe B x y)).
Proof.
 intros X Y L. rewrite <-specialize_test.
 pose proof (F_AllTCE _ _ _ _ _ B L) as T.
 pose proof (F_AllVE _ _ _ _ _ _ x T X) as U.
 eapply F_AllVE;[exact U|].
 change (G ⊢Fv y:TU (subst_cty var_vty var_cty (ren_cty id id B))).
 now rewrite instId'_cty,rinstId'_cty.
Qed.
Lemma answer_shift_J p : shift_answer (J p) = J (shift_answer p).
Proof. apply J_ren. Qed.
Lemma lifted_head p (H:list ltm) : map lift_vl (map lift_vl (map lift_cty (p::H))) =
 shift_answer p :: map lift_vl (map lift_vl (map lift_cty H)).
Proof. cbn;now rewrite <-lifting_is_shift. Qed.

Theorem join G D H p : proves G D H (PImp (J (J p)) (J p)).
Proof.
 apply F_ImpI,F_AllTCI,F_AllVI,F_AllVI,F_ImpI.
 rewrite lifted_head,!answer_shift_J.
 set (G':=TU (var_cty 0)::TU (var_cty 0)::shiftC G).
 assert (X:G' ⊢Fv var_vl 1:TU (var_cty 0)) by (apply T_Var;reflexivity).
 assert (Y:G' ⊢Fv var_vl 0:TU (var_cty 0)) by (apply T_Var;reflexivity).
 unfold answer at 1 2. fold (observe (var_cty 0) (var_vl 1) (var_vl 0)).
 eapply F_ImpE.
 - eapply (test_at _ _ _ (J (shift_answer p)) _ _ _ X Y),F_Hyp;right;left;reflexivity.
 - apply F_ImpI. eapply F_ImpE;[eapply (test_at _ _ _ (shift_answer p) _ _ _ X Y),F_Hyp;left;reflexivity|].
   apply F_Hyp;right;left;reflexivity.
Qed.

Definition under_case A p := PAllV (TCase A) (lift_vl p).
Lemma case_ren A p a b g l : ren_ltm a b g l (under_case A p) =
 under_case (ren_vty a b A) (ren_ltm a b g l p).
Proof.
 unfold under_case,lift_vl;cbn [ren_ltm ren_vty];rewrite !renRen_ltm.
 f_equal;apply extRen_ltm;reflexivity.
Qed.
Lemma case_elim G D H A p v : G ⊢Fv v:TCase A -> proves G D H (under_case A p) -> proves G D H p.
Proof. intros V L;pose proof (F_AllVE _ _ _ _ _ _ _ L V) as R;now rewrite instantiate_lift in R. Qed.

Theorem fresh G D H A p : proves G D H (PImp (under_case A p) (J p)).
Proof.
 apply F_ImpI,F_AllTCI,F_AllVI,F_AllVI,F_ImpI;rewrite lifted_head.
 unfold shift_answer at 2;rewrite case_ren.
 set (K:=TU (var_cty 0)::TU (var_cty 0)::shiftC G).
 set (A':=ren_vty id shift A).
 apply (descend K _ _ A' (var_cty 0) (Force (var_vl 1)) (Force (var_vl 0)));
 [apply T_Force,T_Var;reflexivity|apply T_Force,T_Var;reflexivity|].
 eapply F_ImpE;[apply F_Hyp;left;reflexivity|].
 apply (case_elim _ _ _ A' _ (var_vl 0));[apply T_Var;reflexivity|].
 apply F_Hyp;right;left;cbn [map];unfold lift_vl at 1;rewrite case_ren,rinstId'_vty;reflexivity.
Qed.
Print Assumptions fresh.
Print Assumptions join.
Print Assumptions J_sub.
