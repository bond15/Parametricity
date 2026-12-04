(* Equations of computations can be tested under every product-expanded
   substitution. All lemmas here build derivations in the equational calculus. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Stacks WrapperSubst CloseApply ContextPath.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import
 Kernel Renaming Congruence Patterns Values Fusion.
Import ListNotations.
Definition envtype Γ Δ σ := forall x A, nth_error Γ x=Some A -> FPL ∣ [] ∣ Δ ⊢v σ x : A.
Definition envshape Γ σ := forall x A, nth_error Γ x=Some A -> shaped A (σ x).
Definition environment σ := Close var_vty var_cty σ.
Definition instance σ := comp (environment σ).
Lemma type_instance Γ Δ σ m B : envtype Γ Δ σ -> FPL ∣ [] ∣ Γ ⊢c m : B ->
 FPL ∣ [] ∣ Δ ⊢c instance σ m : B.
Proof. intros O H. eapply typed_csubst;[exact O|exact H]. Qed.
Lemma env_empty σ m B : FPL ∣ [] ∣ [] ⊢c m : B -> instance σ m = m.
Proof. intro HT. exact (proj2 (typed_neutral FPL [] [] (environment σ) ltac:(split;[split;reflexivity|intros;cbn in *;lia])) _ _ HT). Qed.
Lemma var_instance r σ A m x :
 pure_steps (App (ren_cm id id r (instance σ (Lam A m))) x)
            (instance (scons x (fun i=>ren_vl id id r (σ i))) m).
Proof.
 econstructor ;[intros;apply S_Beta|].
 unfold instance,environment,comp. cbn [tv WrapperSubst.tc WrapperSubst.val ren_cm subst_cm].
 unfold vsubst1;rewrite renSubst_cm substSubst_cm.
 match goal with |- pure_steps ?a ?b => replace a with b;[constructor|symmetry] end.
 apply ext_cm;intros [|i];unfold funcomp;unfold_ups;cbn;asimpl;try reflexivity.
 unfold funcomp. rewrite rinstInst'_vl. apply ext_vl;reflexivity.
Qed.
Lemma beta_instance σ A m x :
 pure_steps (App (instance σ (Lam A m)) x) (instance (scons x σ) m).
Proof.
 change (pure_steps (App (comp (environment σ) (Lam A m)) x) (comp (push (environment σ) x) m)).
 econstructor;[intro;apply S_Beta|]. rewrite sub_vl1;constructor.
Qed.
Lemma env_typed_cons Γ Δ σ A x : envtype Γ Δ σ -> FPL ∣ [] ∣ Δ ⊢v x : A -> envtype (A::Γ) Δ (scons x σ).
Proof. intros H X [|i] T Ht;cbn in Ht;[injection Ht as <-;exact X|apply H,Ht]. Qed.
Lemma env_shaped_cons Γ σ A x : envshape Γ σ -> shaped A x -> envshape (A::Γ) (scons x σ).
Proof. intros H X [|i] T Ht;cbn in Ht;[injection Ht as <-;exact X|apply H,Ht]. Qed.
Lemma env_ren_typed Γ Δ Δ' σ r : fits r Δ Δ' -> envtype Γ Δ σ -> envtype Γ Δ' (fun i=>ren_vl id id r (σ i)).
Proof.
 intros H R i A Hi. specialize (R i A Hi). pose proof (rvl_typed _ _ _ _ _ R (fits_valid _ _ _ H)) as HV.
 change (FPL ∣ [] ∣ Δ' ⊢v ren_vl id id r (σ i) : ren_vty id id A) in HV. now rewrite rinstId'_vty in HV.
Qed.
Lemma env_ren_shaped Γ σ r : envshape Γ σ -> envshape Γ (fun i=>ren_vl id id r (σ i)).
Proof. intros R i A Hi. apply shaped_ren,R,Hi. Qed.
Theorem shape_environment Γ : forall B m n,
 FPL ∣ [] ∣ Γ ⊢c m : B -> FPL ∣ [] ∣ Γ ⊢c n : B ->
 (forall Δ σ, envtype Γ Δ σ -> envshape Γ σ -> equation Δ B (instance σ m) (instance σ n)) ->
 equation Γ B m n.
Proof.
 induction Γ as [|A Γ IH];intros B m n Hm Hn H.
 - rewrite -(env_empty var_vl _ _ Hm) -(env_empty var_vl _ _ Hn). apply H;intros [|i] T E;discriminate.
 - apply invert_arg. apply IH;[apply T_Lam;[exact I|exact Hm]|apply T_Lam;[exact I|exact Hn]|].
   intros Δ σ V S.
   assert (leftT:FPL ∣ [] ∣ Δ ⊢c instance σ (Lam A m) : TArr A B) by
     (eapply type_instance;[exact V|apply T_Lam;[exact I|exact Hm]]).
   assert (rightT:FPL ∣ [] ∣ Δ ⊢c instance σ (Lam A n) : TArr A B) by
     (eapply type_instance;[exact V|apply T_Lam;[exact I|exact Hn]]).
   apply shaped_arrow;[exact leftT|exact rightT|]. intros Ξ r x Vr Vx Sx.
   eapply transitivity_rule;[eapply evaluate;[eapply T_App;[eapply term_ren_typed;[exact Vr|exact leftT]|exact Vx]|apply var_instance]|].
   eapply transitivity_rule;[|apply symmetry_rule;eapply evaluate;[eapply T_App;[eapply term_ren_typed;[exact Vr|exact rightT]|exact Vx]|apply var_instance]].
   apply H;[apply env_typed_cons;[eapply env_ren_typed;eassumption|exact Vx]|apply env_shaped_cons;[eapply env_ren_shaped;eassumption|exact Sx]].
Qed.
Theorem environment_equations Γ : forall m B, FPL ∣ [] ∣ Γ ⊢c m : B ->
 forall Δ σ τ, (forall i A,nth_error Γ i=Some A -> vequation Δ A (σ i) (τ i)) ->
 equation Δ B (instance σ m) (instance τ m).
Proof.
 induction Γ as [|A Γ IH];intros m B HT Δ σ τ V.
 - rewrite !(env_empty _ _ _ HT). apply reflexivity_rule.
   rewrite -(env_empty σ _ _ HT). eapply (type_instance []);[intros [|i] X Hi;discriminate|exact HT].
 - set (σ' := fun i=>σ (S i)). set (τ' := fun i=>τ (S i)).
   assert (R:forall i T,nth_error Γ i=Some T -> vequation Δ T (σ' i) (τ' i)) by (intros i T E;apply (V (S i)),E).
   assert (X:=V 0 A eq_refl).
   pose proof (IH (Lam A m) (TArr A B) ltac:(apply T_Lam;[exact I|exact HT]) Δ σ' τ' R) as Hlam.
   destruct (equation_typed _ _ _ _ Hlam) as [HL HR].
   destruct (veq_typed _ _ _ _ X) as [Hx Hy].
   assert (EL:equation Δ B (App (instance σ' (Lam A m)) (σ 0)) (instance σ m)).
   { eapply evaluate;[eapply T_App;eassumption|]. replace (instance σ m) with (instance (scons (σ 0) σ') m);
      [apply beta_instance|apply ext_cm;intros [|i];reflexivity]. }
   assert (ER:equation Δ B (App (instance τ' (Lam A m)) (τ 0)) (instance τ m)).
   { eapply evaluate;[eapply T_App;eassumption|]. replace (instance τ m) with (instance (scons (τ 0) τ') m);
      [apply beta_instance|apply ext_cm;intros [|i];reflexivity]. }
   eapply transitivity_rule;[apply symmetry_rule,EL|].
   eapply transitivity_rule;[|exact ER].
   eapply transitivity_rule with (n:=App (instance τ' (Lam A m)) (σ 0)).
   + eapply (context_rule _ _ _ _ (CAppL CHole (σ 0)) _ _ Hlam);eapply CT_AppL;[constructor|exact Hx].
   + apply (app_value _ _ _ _ _ _ X HR).
Qed.
Print Assumptions shape_environment.
Print Assumptions environment_equations.
