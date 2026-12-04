(* An actual native free theorem at a type whose body uses X.
   The result B and the terms f, v, w may mention the surrounding context. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Fresh.
Import ListNotations.

From Revive.FreshParam.Codexv2.Research.Target Require Export PayloadSyntax.

Section rule.
Context `{fplG Σ}.
Definition keyed_function V B := TAllV (TArr (TCase (var_vty 0)) (TArr V B)).

(* Binary elimination with dependent argument and dependent result. All
   three occurrences of the abstract type receive the same arbitrary R. *)
Lemma fresh_eliminate V B δ m n A C (R:VR) v w :
 E (iC (keyed_function V B) δ) m n -∗
 iV V (iconsV R δ) (v,w) -∗
 E (iC B (iconsV R δ)) (consume m A v) (consume n C w).
Proof.
 iIntros "F #VW". iApply (E_app_rel V with "[F] VW").
 iApply (E_fresh_app (TArr V B) with "F").
Qed.
Theorem dependent_native_calls Γ f V B δ av ac av' ac' γ ξ A C (R:VR) v w :
 FPL ∣ [] ∣ Γ ⊢c f:keyed_function V B ->
 Gctx Γ δ γ ξ -∗ iV V (iconsV R δ) (v,w) -∗
 E (iC B (iconsV R δ))
   (consume (subst_cm av ac γ f) A v) (consume (subst_cm av' ac' ξ f) C w).
Proof.
 intro F;iIntros "#G #VW".
 iApply (fresh_eliminate V B with "[] VW").
 iApply (fund_c _ _ _ F with "G").
Qed.

Theorem consumes_uniformly Γ f B A C v w : FPL ∣ [] ∣ Γ ⊢c f:consumer B ->
 ⊢ orelC Γ (consume f A v) (consume f C w) B.
Proof.
 intro F. iIntros "!>" (δ av ac av' ac' γ ξ) "#G".
 set (R:=λ _:vl*vl,True%I : iProp Σ).
 unfold consume. change application with fresh_app. cbn [subst_cm]. rewrite !subst_fresh_app.
 iPoseProof (dependent_native_calls _ _ (var_vty 0) (ren_cty unscoped.shift id B) δ
     av ac av' ac' γ ξ _ _ R (subst_vl av ac γ v) (subst_vl av' ac' ξ w) F with "G []") as "H";[done|].
 rewrite (E_proper _ _ (ishift_C B R δ));done.
Qed.
End rule.

Theorem payload_independence Γ f B A C v w :
 FPL ∣ [] ∣ Γ ⊢c f:consumer B -> FPL ∣ [] ∣ Γ ⊢v v:A -> FPL ∣ [] ∣ Γ ⊢v w:C ->
 ctx_equiv FPL Γ (consume f A v) (consume f C w) B.
Proof. intros;apply M_sound;[eapply consume_typed;eassumption..|intros;apply consumes_uniformly;assumption|intros;apply consumes_uniformly;assumption]. Qed.
Print Assumptions payload_independence.

Print Assumptions dependent_native_calls.

(* The biorthogonal formulation accepts every computation-stack relation
   in the ambient environment. Its arrow and universal types are extensional. *)
From Revive.FreshParam.Codex.Bridge Require Import TTSound WrapperSubst.

Section stacks.
Context `{fplG Σ}.
Lemma native_arr_elim V B δ m n v w : tC true (TArr V B) δ m n -∗ tV true V δ (v,w) -∗ tC true B δ (App m v) (App n w).
Proof. rewrite tC_arr;iIntros "#H #VW";iApply ("H" with "VW"). Qed.
Lemma fresh_eliminate_TT V B δ m n A C (R:VR) v w :
 tC true (keyed_function V B) δ m n -∗ tV true V (kconsV R δ) (v,w) -∗
 tC true B (kconsV R δ) (consume m A v) (consume n C w).
Proof.
 unfold keyed_function;rewrite tC_allV_raw. iIntros "#F #VW".
 iApply (native_arr_elim V B with "[] VW").
 iApply (TT_new _ (tV true (var_vty 0) (kconsV R δ))).
 iIntros "!>" (j k) "#pair". rewrite !fresh_step.
 iApply (native_arr_elim (TCase (var_vty 0)) (TArr V B) with "[] []").
 - iApply ("F" $! A C R).
 - iExists j,k;iSplit;[done|iExact "pair"].
Qed.
Theorem dependent_native_calls_TT Γ f V B δ ζ ξ A C (R:VR) x y :
 FPL ∣ [] ∣ Γ ⊢c f:keyed_function V B ->
 G true Γ δ (WrapperSubst.val ζ) (WrapperSubst.val ξ) -∗ tV true V (kconsV R δ) (x,y) -∗
 tC true B (kconsV R δ) (consume (comp ζ f) A x) (consume (comp ξ f) C y).
Proof.
 intro F;iIntros "#G #XY". iApply (fresh_eliminate_TT V B with "[] XY").
 iApply (ttfund_c _ _ _ F $! δ ζ ξ with "G").
Qed.
End stacks.
Print Assumptions dependent_native_calls_TT.
