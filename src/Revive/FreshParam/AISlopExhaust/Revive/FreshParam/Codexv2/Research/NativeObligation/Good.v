(* Formation of stable predicates. The paper quantifies over relations on
   program values and computations. Predicate-taking abstractions are the
   only extra formation case requiring logical-function beta. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import Rule Modality Structural Quantifiers Translation Conversion Formation.
Import ListNotations.
Definition assumptions D H := forall i t,nth_error D i=Some t -> In (good t (var_ltm i)) H.
Lemma assumptions_more D H p : assumptions D H -> assumptions D (p::H).
Proof. intros S i t E;right;apply S,E. Qed.
Lemma assume_value D H : assumptions D H -> assumptions D (map lift_vl H).
Proof.
 intros S i t E. replace (good t (var_ltm i)) with (lift_vl (good t (var_ltm i))).
 - apply in_map,S,E.
 - unfold lift_vl;rewrite good_ren,rinstId'_lty;reflexivity.
Qed.
Lemma assume_predicate D H u : assumptions D H ->
 assumptions (u::D) (good u (var_ltm 0)::map lift_ltm H).
Proof.
 intros W [|i] t E;[injection E as <-;left;reflexivity|]. right.
 replace (good t (var_ltm (S i))) with (lift_ltm (good t (var_ltm i))).
 - apply in_map,W,E.
 - unfold lift_ltm;rewrite good_ren,rinstId'_lty;reflexivity.
Qed.
Lemma assume_type D H : assumptions D H -> assumptions (shiftLV D) (map lift_vty H).
Proof.
 intros S i t;unfold shiftLV;rewrite nth_error_map;destruct (nth_error D i) as [u|] eqn:E;[|discriminate].
 intros [= <-];replace (good (ren_lty shift id u) (var_ltm i)) with (lift_vty (good u (var_ltm i))).
 - apply in_map,S,E.
 - unfold lift_vty;rewrite good_ren;reflexivity.
Qed.
Lemma assume_ctype D H : assumptions D H -> assumptions (shiftLC D) (map lift_cty H).
Proof.
 intros S i t;unfold shiftLC;rewrite nth_error_map;destruct (nth_error D i) as [u|] eqn:E;[|discriminate].
 intros [= <-];replace (good (ren_lty id shift u) (var_ltm i)) with (lift_cty (good u (var_ltm i))).
 - apply in_map,S,E.
 - unfold lift_cty;rewrite good_ren;reflexivity.
Qed.
Lemma at_good_value t f v : instP_vl (good t (val_app f)) v=good t (LAppV f v).
Proof.
 unfold instP_vl;rewrite good_sub,instId'_lty;unfold val_app;cbn [subst_ltm subst_vl].
 change (good t (LAppV (instP_vl (lift_vl f) v) v) = good t (LAppV f v));now rewrite instantiate_lift.
Qed.
Lemma good_v_elim G D H A t f v : G ⊢Fv v:A -> proves G D H (good (LArrV A t) f) ->
 proves G D H (good t (LAppV f v)).
Proof. intros V P;rewrite <-at_good_value;eapply F_AllVE;[exact P|exact V]. Qed.
Lemma at_good_predicate s t f p : instP_ltm (PImp (good s (var_ltm 0)) (good t (pred_app f))) p =
 PImp (good s p) (good t (LAppL f p)).
Proof.
 unfold instP_ltm;cbn [subst_ltm];rewrite !good_sub,!instId'_lty;unfold pred_app;cbn [subst_ltm].
 change (PImp (good s p) (good t (LAppL (instP_ltm (lift_ltm f) p) p)) = PImp (good s p) (good t (LAppL f p)));now rewrite inst_lift_ltm.
Qed.
Lemma good_l_elim G D H s t f p : G ⨾ D ⊢ₗF p:s -> proves G D H (good (LArrL s t) f) ->
 proves G D H (good s p) -> proves G D H (good t (LAppL f p)).
Proof.
 intros T F X;eapply F_ImpE;[rewrite <-at_good_predicate;eapply F_AllLE;[exact F|exact T]|exact X].
Qed.
Lemma good_v_abs G D H A t p : proves (A::G) D (map lift_vl H) (good t p) ->
 proves G D H (good (LArrV A t) (LLamV A p)).
Proof.
 intro P;apply F_AllVI;eapply F_Conv;[exact P|]. apply good_conversion,LC_Sym.
 unfold val_app,lift_vl;cbn [ren_ltm];eapply LC_Trans;[apply LC_Step,LS_BetaV|].
 rewrite value_generic;apply LC_Refl.
Qed.

Lemma guarded_implication G D H p q : stable G D (p::H) q -> stable G D H (PImp p q).
Proof.
 intro S;apply F_ImpI,F_ImpI;eapply F_ImpE.
 - eapply weaker;[exact S|]. apply incl_cons;[left;reflexivity|apply incl_tl,incl_tl,incl_refl].
 - eapply F_ImpE;[apply map_J|apply F_Hyp;right;left;reflexivity].
   apply F_ImpI;eapply F_ImpE;[apply F_Hyp;left;reflexivity|apply F_Hyp;right;left;reflexivity].
Qed.
Lemma abstract_case G D H A p : proves G D H (PImp p (under_case A p)).
Proof. apply F_ImpI,F_AllVI,F_Hyp;left;reflexivity. Qed.
Lemma case_stable G D H A p : stable G D H p -> stable G D H (under_case A p).
Proof.
 intro S;apply F_ImpI. eapply F_ImpE;[apply abstract_case|].
 eapply F_ImpE;[apply front,S|]. eapply F_ImpE;[apply map_J|apply F_Hyp;left;reflexivity].
 apply F_ImpI;eapply F_ImpE;[apply front,front,S|].
 eapply F_ImpE;[apply fresh|apply F_Hyp;left;reflexivity].
Qed.
Fixpoint relational_term e :=
 match e with
 | LLamL _ _ => false
 | LLamV _ p | LAppV p _ | PAllV _ p | PAllL _ p | PAllTV p | PAllTC p => relational_term p
 | LAppL f p => andb (relational_term f) (relational_term p)
 | PImp _ q => relational_term q
 | _ => true
 end.
Theorem stable_terms G D p t : G ⨾ D ⊢ₗF p:t -> (relational_term p=true) ->
 forall H,assumptions D H -> proves G D H (good t (translate p)).
Proof.
 induction 1;cbn [relational_term translate];intros Rok K Ks;try discriminate.
 - apply F_Hyp,Ks,H.
 - apply good_v_abs,IHfltyped;[exact Rok|apply assume_value,Ks].
 - eapply good_v_elim;[eassumption|apply IHfltyped;assumption].
 - apply Bool.andb_true_iff in Rok as [F X];eapply good_l_elim;
   [apply formation;exact H0|apply IHfltyped1|apply IHfltyped2];assumption.
 - apply j_stable.
 - apply implication_stable,IHfltyped2;assumption.
 - apply values_stable,IHfltyped;[exact Rok|apply assume_value,Ks].
 - apply predicates_stable,guarded_implication,IHfltyped;[exact Rok|apply assume_predicate,Ks].
 - apply types_stable,case_stable,IHfltyped;[exact Rok|apply assume_type,Ks].
 - apply ctypes_stable,IHfltyped;[exact Rok|apply assume_ctype,Ks].
 - apply j_stable.
Qed.
Print Assumptions stable_terms.
