(* Fusion of the two different calling conventions at a universal.
   K leaves its result abstract. This computation isolates the fresh-name
   law from the independent recursive conversion of the result. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import
  Adapters Stacks WrapperSubst MixedBoundary CloseApply PathAbstraction.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel.
Import ListNotations.
Local Notation wk := (ren_cm id id unscoped.shift).
Definition all_adapter s d m := introV d (elimV d s m).
Definition once_open d m :=
  let σ := if d : bool then unscoped.shift else id in
  App (TAppV (ren_cm unscoped.shift id (fun i=>S(σ i)) m) (var_vty 0)) (var_vl 0).

Ltac simplify_subst :=
 unfold vsubst1, tsubstV, id; unfold_ups; cbn;
 repeat first [rewrite substRen_cm | rewrite substSubst_cm | rewrite renSubst_cm | rewrite renRen_cm |
  rewrite substRen_vl | rewrite substSubst_vl | rewrite renSubst_vl | rewrite renRen_vl];
 repeat first [progress f_equal | apply extRen_cm; intros [|i]; reflexivity |
   rewrite rinstInst'_cm; apply ext_cm; intros [|i]; reflexivity |
   apply ext_cm; intros [|i];reflexivity | reflexivity].
Lemma no_hidden_allocation s d m :
 pure_steps (elimV d false (all_adapter s false m)) (elimV d s m).
Proof.
 destruct d,s; unfold elimV,all_adapter,introV; cbn [ren_cm].
 all:econstructor;[intros;apply S_BetaV|].
 all:match goal with |- pure_steps ?x ?y => replace x with y;[constructor|] end.
 all:unfold tsubstV;cbn [subst_cm subst_vl subst_vty];simplify_subst.
Qed.
Lemma one_hidden_allocation s d m :
 pure_steps (once_open d (all_adapter s true m)) (wk (elimV d s m)).
Proof.
 destruct d,s;unfold once_open,elimV,all_adapter,introV;cbn [ren_cm].
 all:econstructor;[intros;apply S_App,S_BetaV|].
 all:econstructor;[intros;apply S_Beta|].
 all:match goal with |- pure_steps ?x ?y => replace x with y;[constructor|] end.
 all:unfold vsubst1,tsubstV;cbn [ren_cm subst_cm subst_vl subst_vty]; simplify_subst.
Qed.

Definition all_type (tag : bool) B := TAllV (if tag then TArr (TCase (var_vty 0)) B else B).
Lemma elim_interface_typed s d Γ m B :
 FPL ∣ [] ∣ Γ ⊢c m : all_type s B ->
 FPL ∣ [] ∣ inner_env d Γ ⊢c elimV d s m : B.
Proof.
 intro HT; destruct s.
 - destruct d;cbn [elimV inner_env].
   all:eapply T_New; [reflexivity|]; eapply (T_App _ _ _ _ _ (TCase (var_vty 0)));[|apply T_Var;reflexivity].
   all:rewrite <-(vinst_ren_up B);
   change (TArr (TCase (var_vty 0)) (vinst (ren_cty (up_ren unscoped.shift) id B) (var_vty 0)))
     with (vinst (TArr (TCase (var_vty 0)) (ren_cty (up_ren unscoped.shift) id B)) (var_vty 0));
   eapply T_TAppV; [exact I|].
   all:eapply (proj2 (typed_ren FPL) _ _ _ _ HT unscoped.shift id);intros i;cbn;unfold shiftV;now rewrite nth_error_map.
 - destruct d;cbn [elimV inner_env];rewrite <-(vinst_ren_up B). all:eapply T_TAppV;[exact I|].
   all:eapply (proj2 (typed_ren FPL) _ _ _ _ HT unscoped.shift id);intros i;cbn;unfold shiftV;now rewrite nth_error_map.
Qed.
Lemma all_adapter_typed s d Γ m B :
 FPL ∣ [] ∣ Γ ⊢c m : all_type s B -> FPL ∣ [] ∣ Γ ⊢c all_adapter s d m : all_type d B.
Proof. intro HT;pose proof (elim_interface_typed s d Γ m B HT) as HC.
 destruct d;cbn in *;repeat constructor;auto.
Qed.
Lemma abstract_congruence d Γ B m n : equation (inner_env d Γ) B m n ->
 equation Γ (all_type d B) (introV d m) (introV d n).
Proof.
 intro E. destruct d.
 - apply (context_rule _ _ _ _ (CTLamV (CLam (TCase (var_vty 0)) CHole)) _ _ E).
   apply CT_TLamV,CT_Lam;[exact I|apply CT_Hole].
 - apply (context_rule _ _ _ _ (CTLamV CHole) _ _ E). apply CT_TLamV,CT_Hole.
Qed.

(* Each quantifier layer composes independently of the body type. *)
Theorem universal_fusion s mid d Γ B m : FPL ∣ [] ∣ Γ ⊢c m : all_type s B ->
 equation Γ (all_type d B) (all_adapter mid d (all_adapter s mid m)) (all_adapter s d m).
Proof.
 intro HT. apply abstract_congruence. destruct mid.
 - change (equation (inner_env d Γ) B (New (var_vty 0) (once_open d (all_adapter s true m))) (elimV d s m)).
   eapply transitivity_rule with (n:=New (var_vty 0) (wk (elimV d s m))).
   + eapply (context_rule _ _ _ _ (CNew (var_vty 0) CHole));[|apply CT_New;[reflexivity|constructor]].
     apply equation_rule.
     * pose proof (elim_interface_typed true d Γ _ B (all_adapter_typed s true Γ _ B HT)) as H0.
       inversion H0;subst;assumption.
     * apply typed_cwk,elim_interface_typed,HT.
     * apply internal,one_hidden_allocation.
   + apply equation_rule.
     * apply T_New;[reflexivity|apply typed_cwk,elim_interface_typed,HT].
     * apply elim_interface_typed,HT.
     * apply drop.
 - apply equation_rule.
   + apply elim_interface_typed,all_adapter_typed,HT.
   + apply elim_interface_typed,HT.
   + apply internal,no_hidden_allocation.
Qed.

Theorem universal_retraction Γ B m : FPL ∣ [] ∣ Γ ⊢c m : all_type false B ->
 equation Γ (all_type false B) (all_adapter true false (all_adapter false true m)) m.
Proof.
 intro HT. eapply transitivity_rule;[apply universal_fusion,HT|].
 apply equation_rule;[apply all_adapter_typed,HT|exact HT|apply eta_value].
Qed.

Theorem universal_wrapper_idempotent Γ B m : FPL ∣ [] ∣ Γ ⊢c m : all_type true B ->
 equation Γ (all_type true B) (all_adapter true true (all_adapter true true m)) (all_adapter true true m).
Proof. apply universal_fusion. Qed.

Print Assumptions universal_fusion.
Print Assumptions universal_retraction.
