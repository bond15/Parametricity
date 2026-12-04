(* Structural metatheory at arbitrary native hypothesis contexts. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import Rule Modality.
Import ListNotations.

Lemma weaker Γ Δ H p : proves Γ Δ H p -> forall K,incl H K -> proves Γ Δ K p.
Proof.
 unfold proves;induction 1;intros K I;
 eauto 4 using F_Axiom,F_Hyp,F_Conv,F_ImpE,F_AllVE,F_AllLE,F_AllTVE,F_AllTCE,F_Refl,F_Subst.
 - apply F_ImpI,IHfderiv,incl_cons;[left;reflexivity|apply incl_tl,I].
 - apply F_AllVI,IHfderiv,incl_map,I.
 - apply F_AllLI,IHfderiv,incl_map,I.
 - apply F_AllTVI,IHfderiv,incl_map,I.
 - apply F_AllTCI,IHfderiv,incl_map,I.
Qed.
Lemma front Γ Δ H p q : proves Γ Δ H p -> proves Γ Δ (q::H) p.
Proof. intros D;eapply weaker;[exact D|apply incl_tl,incl_refl]. Qed.
Lemma cut Γ Δ H p q : proves Γ Δ H p -> proves Γ Δ (p::H) q -> proves Γ Δ H q.
Proof. intros P Q;eapply F_ImpE;[apply F_ImpI,Q|exact P]. Qed.
Lemma identity Γ Δ H p : proves Γ Δ H (PImp p p).
Proof. apply F_ImpI,F_Hyp;left;reflexivity. Qed.
Lemma unit_rule G D H p : proves G D H p -> proves G D H (J p).
Proof. intro P;eapply F_ImpE;[apply unit|exact P]. Qed.

Theorem kleisli G D H p q : proves G D H (PImp (PImp p (J q)) (PImp (J p) (J q))).
Proof.
 apply F_ImpI,F_ImpI,F_AllTCI,F_AllVI,F_AllVI,F_ImpI;rewrite !lifted_head,!answer_shift_J.
 set (K:=TU (var_cty 0)::TU (var_cty 0)::shiftC G).
 assert (X:K ⊢Fv var_vl 1:TU (var_cty 0)) by (apply T_Var;reflexivity).
 assert (Y:K ⊢Fv var_vl 0:TU (var_cty 0)) by (apply T_Var;reflexivity).
 eapply F_ImpE;[eapply (test_at _ _ _ (shift_answer p) _ _ _ X Y),F_Hyp;right;left;reflexivity|].
 apply F_ImpI;eapply F_ImpE;[eapply (test_at _ _ _ (shift_answer q) _ _ _ X Y)|apply F_Hyp;right;left;reflexivity].
 eapply F_ImpE;[|apply F_Hyp;left;reflexivity]. apply F_Hyp;right;right;right;left.
 unfold shift_answer;cbn [ren_ltm];now rewrite J_ren.
Qed.
Theorem map_J G D H p q : proves G D H (PImp p q) -> proves G D H (PImp (J p) (J q)).
Proof.
 intro P;eapply F_ImpE;[apply kleisli|]. apply F_ImpI,unit_rule.
 eapply F_ImpE;[apply front,P|apply F_Hyp;left;reflexivity].
Qed.
Definition stable G D H p := proves G D H (PImp (J p) p).
Lemma j_stable G D H p : stable G D H (J p).
Proof. apply join. Qed.
Lemma observe_stable G D H B x y : G ⊢Fv x:TU B -> G ⊢Fv y:TU B -> stable G D H (observe B x y).
Proof.
 intros X Y;apply F_ImpI;eapply F_ImpE;[eapply test_at;[exact X|exact Y|apply F_Hyp;left;reflexivity]|apply identity].
Qed.
Lemma stable_fresh G D H A p : stable G D H p -> proves G D H (under_case A p) -> proves G D H p.
Proof. intros S T;eapply F_ImpE;[exact S|eapply F_ImpE;[apply fresh|exact T]]. Qed.
Theorem implication_stable G D H p q : stable G D H q -> stable G D H (PImp p q).
Proof.
 intro S;apply F_ImpI,F_ImpI. eapply F_ImpE;[apply front,front,S|].
 eapply F_ImpE;[apply map_J|apply F_Hyp;right;left;reflexivity].
 apply F_ImpI;eapply F_ImpE;[apply F_Hyp;left;reflexivity|apply F_Hyp;right;left;reflexivity].
Qed.
Print Assumptions kleisli.
Print Assumptions implication_stable.

Lemma force_eq G D H B m n : G ⊢Fc m:B -> G ⊢Fc n:B -> proves G D H (PEqC B m n) ->
 proves G D H (observe B (VThunk m) (VThunk n)).
Proof.
 intros M N E.
 eapply eq_trans;[apply T_Thunk,T_Force,T_Thunk,M|apply F_Axiom,force_thunk,M|].
 eapply eq_trans;[apply T_Thunk,M|exact E|].
 apply eq_sym;[apply T_Thunk,T_Force,T_Thunk,N|apply F_Axiom,force_thunk,N].
Qed.
Lemma reflect_force_eq G D H B m n : G ⊢Fc m:B -> G ⊢Fc n:B -> proves G D H (observe B (VThunk m) (VThunk n)) ->
 proves G D H (PEqC B m n).
Proof.
 intros M N E.
 eapply eq_trans;[apply T_Thunk,M|apply eq_sym;[apply T_Thunk,T_Force,T_Thunk,M|apply F_Axiom,force_thunk,M]|].
 eapply eq_trans;[apply T_Thunk,T_Force,T_Thunk,M|exact E|apply F_Axiom,force_thunk,N].
Qed.
Theorem computation_stable G D H B m n : G ⊢Fc m:B -> G ⊢Fc n:B -> stable G D H (PEqC B m n).
Proof.
 intros M N;apply F_ImpI,reflect_force_eq;try assumption.
 eapply F_ImpE;[eapply (test_at _ _ _ _ B (VThunk m) (VThunk n));[apply T_Thunk,M|apply T_Thunk,N|apply F_Hyp;left;reflexivity]|].
 apply F_ImpI,force_eq;[exact M|exact N|apply F_Hyp;left;reflexivity].
Qed.
Print Assumptions computation_stable.
