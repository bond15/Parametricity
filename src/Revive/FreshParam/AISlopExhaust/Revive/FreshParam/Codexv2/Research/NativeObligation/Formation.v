From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Reindex.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import Rule Modality Translation.
Import ListNotations.

Lemma weaken_value G D e t A : G ⨾ D ⊢ₗF e:t -> A::G ⨾ D ⊢ₗF lift_vl e:t.
Proof. intro T;rewrite <-(rinstId'_lty t);apply (retype_native _ _ _ _ T);
 [apply same_scope|apply lscope_id]. Qed.
Lemma weaken_pred G D e t A : G ⨾ D ⊢ₗF e:t -> G ⨾ A::D ⊢ₗF lift_ltm e:t.
Proof. intro T;rewrite <-(rinstId'_lty t);apply (retype_native _ _ _ _ T);
 [apply same_scope|apply lscope_wk]. Qed.
Lemma weaken_ctype G D e t : G ⨾ D ⊢ₗF e:t -> shiftC G ⨾ shiftLC D ⊢ₗF lift_cty e:ren_lty id shift t.
Proof. intro T;apply (retype_native _ _ _ _ T);[intro;apply nth_error_map|apply lscope_Cwk]. Qed.
Lemma J_formation G D p : G ⨾ D ⊢ₗF p:LProp -> G ⨾ D ⊢ₗF J p:LProp.
Proof.
 intro P;apply FL_AllTC,FL_AllV,FL_AllV,FL_Imp;[apply FL_Imp|].
 - rewrite <-lifting_is_shift. apply weaken_value,weaken_value,(weaken_ctype _ _ _ _ P).
 - apply FL_Eq;apply T_Thunk,T_Force,T_Var;reflexivity.
 - apply FL_Eq;apply T_Thunk,T_Force,T_Var;reflexivity.
Qed.
Lemma good_formation t : forall G D f,G ⨾ D ⊢ₗF f:t -> G ⨾ D ⊢ₗF good t f:LProp.
Proof.
 induction t;intros G D f T;cbn [good].
 - apply FL_Imp;[apply J_formation|];assumption.
 - apply FL_AllV,IHt;eapply FL_AppV;[apply weaken_value,T|apply T_Var;reflexivity].
 - apply FL_AllL,FL_Imp;[apply IHt1,FL_Var;reflexivity|].
   apply IHt2;eapply FL_AppL;[apply weaken_pred,T|apply FL_Var;reflexivity].
Qed.
Theorem formation G D p t : G ⨾ D ⊢ₗF p:t -> G ⨾ D ⊢ₗF translate p:t.
Proof.
 induction 1;cbn [translate];try solve [econstructor;eauto].
 - apply J_formation,FL_Eq;assumption.
 - apply FL_AllL,FL_Imp;[apply good_formation,FL_Var;reflexivity|assumption].
 - apply FL_AllTV,FL_AllV,weaken_value;assumption.
 - apply J_formation,FL_Adm;assumption.
Qed.
Print Assumptions formation.
