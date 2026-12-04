(* Substitution on the split image. Crossing to the ordinary interface,
   substituting, and crossing back defines all three substitution actions.
   This also applies when an open type variable is instantiated at a
   higher-order type with nontrivial protection. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import TTBoundary Reentry OpenAdapters Adapters WrapperSubst Stacks.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import
 Kernel Universal Congruence Patterns Fusion Environments Linking LocalRules.
Import ListNotations.
Lemma close_arg Γ D B m n : equation (D::Γ) B m n -> equation Γ (TArr D B) (Lam D m) (Lam D n).
Proof. intro E;eapply (context_rule _ _ _ _ (CLam D CHole) _ _ E);constructor;[exact I|constructor]. Qed.
Definition vtypes A := subst_vty (scons A var_vty) var_cty.
Definition ctypes B := subst_vty var_vty (scons B var_cty).
Lemma open_v_lambda D m A : tsubstV (Lam D m) A = Lam (vtypes A D) (tsubstV m A).
Proof. unfold tsubstV;cbn [subst_cm];f_equal;apply ext_cm;intros i;unfold_ups;destruct i;cbn;asimpl;reflexivity. Qed.
Lemma open_c_lambda D m A : tsubstC (Lam D m) A = Lam (ctypes A D) (tsubstC m A).
Proof. unfold tsubstC;cbn [subst_cm];f_equal;apply ext_cm;intros i;unfold_ups;destruct i;cbn;asimpl;reflexivity. Qed.
Theorem value_type_equation Γ : forall B m n, equation Γ B m n -> forall A,
 equation (map (vtypes A) Γ) (vinst B A) (tsubstV m A) (tsubstV n A).
Proof.
 induction Γ as [|D Γ IH];intros B m n E A.
 - destruct (equation_typed _ _ _ _ E) as [Tm Tn].
   assert (Lm: FPL ∣ [] ∣ [] ⊢c TAppV (TLamV m) A : vinst B A) by (apply T_TAppV;[exact I|apply T_TLamV,Tm]).
   assert (Ln: FPL ∣ [] ∣ [] ⊢c TAppV (TLamV n) A : vinst B A) by (apply T_TAppV;[exact I|apply T_TLamV,Tn]).
   eapply transitivity_rule;[apply symmetry_rule;eapply evaluate;[exact Lm|econstructor;[intro;apply S_BetaV|constructor]]|].
   eapply transitivity_rule;[|eapply evaluate;[exact Ln|econstructor;[intro;apply S_BetaV|constructor]]].
   eapply (context_rule _ _ _ _ (CTAppV (CTLamV CHole) A) _ _ E);eapply CT_TAppV;[exact I|apply CT_TLamV,CT_Hole].
 - pose proof (IH _ _ _ (close_arg _ _ _ _ _ E) A) as L;rewrite !open_v_lambda in L;apply invert_arg,L.
Qed.
Theorem comp_type_equation Γ : forall B m n, equation Γ B m n -> forall A,
 equation (map (ctypes A) Γ) (cinst B A) (tsubstC m A) (tsubstC n A).
Proof.
 induction Γ as [|D Γ IH];intros B m n E A.
 - destruct (equation_typed _ _ _ _ E) as [Tm Tn].
   assert (Lm: FPL ∣ [] ∣ [] ⊢c TAppC (TLamC m) A : cinst B A) by (apply T_TAppC;[exact I|apply T_TLamC,Tm]).
   assert (Ln: FPL ∣ [] ∣ [] ⊢c TAppC (TLamC n) A : cinst B A) by (apply T_TAppC;[exact I|apply T_TLamC,Tn]).
   eapply transitivity_rule;[apply symmetry_rule;eapply evaluate;[exact Lm|econstructor;[intro;apply S_BetaC|constructor]]|].
   eapply transitivity_rule;[|eapply evaluate;[exact Ln|econstructor;[intro;apply S_BetaC|constructor]]].
   eapply (context_rule _ _ _ _ (CTAppC (CTLamC CHole) A) _ _ E);eapply CT_TAppC;[exact I|apply CT_TLamC,CT_Hole].
 - pose proof (IH _ _ _ (close_arg _ _ _ _ _ E) A) as L;rewrite !open_c_lambda in L;apply invert_arg,L.
Qed.
Definition substitute_v Γ B A p := exportC (map (vtypes A) Γ) (vinst B A) (tsubstV (importC Γ B p) A).
Definition substitute_c Γ B A p := exportC (map (ctypes A) Γ) (cinst B A) (tsubstC (importC Γ B p) A).
Definition substitute_terms Γ Δ B σ p := exportC Δ B (instance σ (importC Γ B p)).

Lemma clean_vtypes Γ A : clean Γ -> plV A=true -> clean (map (vtypes A) Γ).
Proof. intros G T;induction G;cbn;constructor;[eapply (okV_subst PL);[apply okS_instV,T|assumption]|assumption]. Qed.
Lemma clean_ctypes Γ A : clean Γ -> plC A=true -> clean (map (ctypes A) Γ).
Proof. intros G T;induction G;cbn;constructor;[eapply (okV_subst PL);[apply okS_instC,T|assumption]|assumption]. Qed.

Theorem commute_v Γ m B p A q : clean Γ -> plV A=true -> localC Γ m B p ->
 localC (map (vtypes A) Γ) (tsubstV m A) (vinst B A) q ->
 equation (map trV (map (vtypes A) Γ)) (trC (vinst B A)) (substitute_v Γ B A p) q.
Proof.
 intros G T D D';destruct (proj2 local_correct _ _ _ _ D G) as [HB [E _]];
 pose proof (clean_vtypes _ _ G T) as G';destruct (proj2 local_correct _ _ _ _ D' G') as [HB' [_ F]].
 eapply transitivity_rule;[|apply symmetry_rule,F];apply (expose_congr (Interface _ _ G' HB'));apply value_type_equation,E.
Qed.
Theorem commute_c Γ m B p A q : clean Γ -> plC A=true -> localC Γ m B p ->
 localC (map (ctypes A) Γ) (tsubstC m A) (cinst B A) q ->
 equation (map trV (map (ctypes A) Γ)) (trC (cinst B A)) (substitute_c Γ B A p) q.
Proof.
 intros G T D D';destruct (proj2 local_correct _ _ _ _ D G) as [HB [E _]];
 pose proof (clean_ctypes _ _ G T) as G';destruct (proj2 local_correct _ _ _ _ D' G') as [HB' [_ F]].
 eapply transitivity_rule;[|apply symmetry_rule,F];apply (expose_congr (Interface _ _ G' HB'));apply comp_type_equation,E.
Qed.
Theorem commute_terms Γ Δ m B p σ τ q : clean Γ -> clean Δ -> localC Γ m B p ->
 (forall i A,nth_error Γ i=Some A -> localV Δ (σ i) A (τ i)) ->
 localC Δ (instance σ m) B q -> equation (map trV Δ) (trC B) (substitute_terms Γ Δ B τ p) q.
Proof.
 intros G G' D V D';destruct (proj2 local_correct _ _ _ _ D G) as [HB [E _]];
 destruct (proj2 local_correct _ _ _ _ D' G') as [_ [_ F]].
 eapply transitivity_rule;[|apply symmetry_rule,F];apply (expose_congr (Interface _ _ G' HB)).
 assert (Q:forall i A,nth_error Γ i=Some A -> Values.vequation Δ A (τ i) (σ i)).
 { intros i A Hi;exact (proj2 (proj1 local_correct _ _ _ _ (V i A Hi) G')). }
 eapply transitivity_rule;[eapply equation_instance;[exact E|intros i A Hi;apply (proj1 (Values.veq_typed _ _ _ _ (Q i A Hi)))]|].
 eapply environment_equations;[exact (proj2 (equation_typed _ _ _ _ E))|exact Q].
Qed.
Print Assumptions commute_v.
Print Assumptions commute_c.
Print Assumptions commute_terms.
