(* The local elaboration commutes with a simultaneous substitution of
   value types, computation types and program values, as syntax. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import LocalPrograms.

Lemma insert_ren active m a b r : a 0=0 ->
 ren_cm a b r (insert active m) = insert active (ren_cm a b r m).
Proof.
 intros E;destruct active;[|reflexivity].
 cbn [insert ren_cm ren_vty]. rewrite E. f_equal.
 rewrite !renRen_cm. apply extRen_cm;reflexivity.
Qed.
Theorem commute_ren active :
 (forall v a b r, elabV active (ren_vl a b r v)=ren_vl a b r (elabV active v)) /\
 (forall m a b r, elabC active (ren_cm a b r m)=ren_cm a b r (elabC active m)).
Proof.
 apply syntax_induction;intros; cbn [elabV elabC ren_vl ren_cm]; f_equal;try congruence;try solve [auto].
 rewrite insert_ren by reflexivity. f_equal;auto.
Qed.

Lemma insert_sub active m a b r : a 0=var_vty 0 ->
 subst_cm a b r (insert active m) = insert active (subst_cm a b r m).
Proof.
 intros E;destruct active;[|reflexivity].
 cbn [insert subst_cm subst_vty]. rewrite E. f_equal.
 rewrite renSubst_cm, substRen_cm. apply ext_cm;reflexivity.
Qed.
Theorem commute_sub active :
 (forall v a b σ, elabV active (subst_vl a b σ v)=subst_vl a b (fun i=>elabV active (σ i)) (elabV active v)) /\
 (forall m a b σ, elabC active (subst_cm a b σ m)=subst_cm a b (fun i=>elabV active (σ i)) (elabC active m)).
Proof.
 apply syntax_induction;intros;cbn [subst_vl subst_cm elabV elabC];
   try rewrite insert_sub by reflexivity;
   repeat match goal with H: forall _ _ _, _ = _ |- _ => rewrite H;clear H end;
   try reflexivity; f_equal; try match goal with |- insert _ _ = insert _ _ => f_equal end; apply ext_cm;try reflexivity;
   intros [|[|i]];unfold up_vl_vl,up_vty_vl,up_cty_vl,funcomp;
   cbn;rewrite ?(proj1 (commute_ren active));reflexivity.
Qed.
Print Assumptions commute_sub.
