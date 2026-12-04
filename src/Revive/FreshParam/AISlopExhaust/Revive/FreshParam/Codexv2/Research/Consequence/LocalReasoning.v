(* A fresh-match elimination inside the same higher-order assertion calculus
   as PL proof translation. Both branches are open and can use the new key. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules OblTests CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import WrapperSubst Stacks TTBoundary ContextPath.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel KernelSubstitution.
From Revive.FreshParam.Codexv2.Research.Parametric Require FreshMatch Local.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require TypedDisplay.
From Revive.FreshParam.Codexv2.Research.Consequence Require Import NativeTests.
From Revive.FreshParam.Codexv2.Research.Consequence Require Nominal.
Import ListNotations.

Lemma trans Γ B m n k : stable Γ B m n -> stable Γ B n k -> stable Γ B m k.
Proof. intros E F a b σ Δ T;eapply Nominal.transitive;[apply E,T|apply F,T]. Qed.
Lemma under_context Γ B m n C Δ D : stable Γ B m n -> FPL ∣ Γ ⊢ B ⇝c C : Δ ⊢ D ->
 stable Δ D (cplug C m) (cplug C n).
Proof.
 intros E T a b σ K τ;set (r:=Close a b σ).
 change (Nominal.equation K (sct r D) (comp r (cplug C m)) (comp r (cplug C n))).
 destruct (proj1 (subst_context _ _) _ _ _ T r K τ) as (G' & V & TC).
 rewrite (proj1 (subst_plug m) C r) (proj1 (subst_plug n) C r).
 eapply Nominal.congruent;[apply E,V|exact TC].
Qed.

Lemma old_substitution z a b σ :
 subst_vl (up_vl_vty a) (up_vl_cty b) (up_vl_vl σ) (ren_vl id id unscoped.shift z)=
 ren_vl id id unscoped.shift (subst_vl a b σ z).
Proof. rewrite renSubst_vl substRen_vl;apply ext_vl;intro i;cbn;rewrite ?rinstId'_vty ?rinstId'_cty;reflexivity. Qed.
Theorem fresh_match Γ A B z yes no :
 FPL ∣ [] ∣ Γ ⊢v z:TOSum -> FPL ∣ [] ∣ A::TCase A::Γ ⊢c yes:B ->
 FPL ∣ [] ∣ TCase A::Γ ⊢c no:B ->
 stable Γ B (New A (FreshMatch.inspect true z yes no)) (New A no).
Proof.
 intros Z Y N a b σ Δ S;set (r:=Close a b σ);set (k:=lift_env term r).
 pose proof (support_term (TCase A) Γ Δ r S) as Key.
 cbn [FreshMatch.inspect subst_cm subst_vl];rewrite old_substitution !subst_cm_upvl.
 apply Nominal.apart with (z:=value r z).
 - exact (value_typed _ _ _ _ r Z S).
 - exact (comp_typed _ _ _ _ (lift_env term k) Y (support_term A _ _ k Key)).
 - exact (comp_typed _ _ _ _ k N Key).
Qed.
Theorem fresh_rule Γ Δ A B z yes no :
 FPL ∣ [] ∣ Γ ⊢v z:TOSum -> FPL ∣ [] ∣ A::TCase A::Γ ⊢c yes:B ->
 FPL ∣ [] ∣ TCase A::Γ ⊢c no:B -> exists p:assertion Γ Δ,
 TypedDisplay.display p=PEqC B (New A (FreshMatch.inspect true z yes no)) (New A no) /\ TypedDisplay.sequent [] p.
Proof. intros;apply native_computation,fresh_match;assumption. Qed.
Theorem captured_stable : stable [TCase TBool] (TAllV TObs) (Local.seal eqB) (TLamV (Halt VFls)).
Proof.
 eapply trans;[apply native_rule,Nominal.expose_test|].
 eapply (under_context _ _ _ _ (CTLamV CHole));[|constructor;constructor].
 eapply trans;[apply fresh_match|].
 - eapply T_Inj;[reflexivity|apply T_Var;reflexivity|apply T_True].
 - apply T_Halt,T_True.
 - apply T_Halt,T_False.
 - apply native_rule,equation_rule;[apply T_New;[reflexivity|apply T_Halt,T_False]|apply T_Halt,T_False|].
   apply (drop (var_vty 0) (Halt VFls)).
Qed.
Theorem captured Δ : exists p:assertion [TCase TBool] Δ,
 TypedDisplay.display p=PEqC (TAllV TObs) (Local.seal eqB) (TLamV (Halt VFls)) /\ TypedDisplay.sequent [] p.
Proof. apply native_computation,captured_stable. Qed.
Print Assumptions fresh_rule.
Print Assumptions captured.
