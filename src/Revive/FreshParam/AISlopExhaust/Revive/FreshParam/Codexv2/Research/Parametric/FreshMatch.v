(* A key generated after an open sum was obtained cannot match its tag.
   Both branches may use the freshly bound key, including returning it. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import TTSound WrapperSubst Observation.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import Freshness.
Import ListNotations.

Definition inspect (test:bool) z yes no :=
 if test then RecOSum (var_vl 0) (ren_vl id id unscoped.shift z) yes no else no.
Lemma old_value ζ key z :
 value (push ζ key) (ren_vl id id unscoped.shift z) = value ζ z.
Proof. unfold value,push;rewrite renSubst_vl;apply ext_vl;reflexivity. Qed.
Lemma miss_steps test ζ z yes no n a v : value ζ z=VInj (VName a) v -> n<>a ->
 pure_steps (comp (push ζ (VName n)) (inspect test z yes no)) (comp (push ζ (VName n)) no).
Proof.
 intros E F;destruct test;[|constructor]. cbn [inspect comp subst_cm subst_vl].
 lazymatch goal with |- pure_steps (RecOSum _ _ ?yes_closed _) _ =>
 change (pure_steps (RecOSum (VName n) (value (push ζ (VName n)) (ren_vl id id unscoped.shift z))
             yes_closed (comp (push ζ (VName n)) no)) (comp (push ζ (VName n)) no)) end.
 rewrite old_value E. econstructor;[intro;apply S_NoMatch,F|constructor].
Qed.

Section logical.
Context `{fplG Σ}.
Theorem miss_related Γ A B z yes no x y :
 FPL ∣ [] ∣ Γ ⊢v z:TOSum -> FPL ∣ [] ∣ TCase A::Γ ⊢c no:B ->
 ⊢ qC true Γ (New A (inspect x z yes no)) (New A (inspect y z yes no)) B.
Proof.
 intros V N;iIntros "!>" (δ ζ ξ) "#G".
 iDestruct (ttfund_v _ _ _ V $! δ ζ ξ with "G") as (a b R v w E) "(#old & _)".
 injection E as ev ew.
 iApply (fresh_binder [(a,b)] _ (tV true A δ) with "[] []").
 - iDestruct "old" as (g) "(#entry & _ & _)";cbn;iFrame "#";done.
 - iIntros "!>" (n m) "%F #fresh";rewrite !sub_vl1.
   destruct (F a b (or_introl eq_refl)) as [L K].
   iApply (TT_expand _ _ _ _ _ (miss_steps _ _ _ _ _ _ _ _ ev L) (miss_steps _ _ _ _ _ _ _ _ ew K)).
   iApply (ttfund_c _ _ _ N $! δ (push ζ (VName n)) (push ξ (VName m))).
   iApply (G_cons with "G []"). iExists n,m;iSplit;[done|done].
Qed.
End logical.

Theorem miss Γ A B z yes no :
 FPL ∣ [] ∣ Γ ⊢v z:TOSum -> FPL ∣ [] ∣ A::TCase A::Γ ⊢c yes:B ->
 FPL ∣ [] ∣ TCase A::Γ ⊢c no:B ->
 ctx_equiv FPL Γ (New A (inspect true z yes no)) (New A no) B.
Proof.
 intros V Y N;apply native_sound.
 - apply T_New;[reflexivity|]. eapply T_RecOSum;[reflexivity|apply T_Var;reflexivity|apply typed_wk,V|exact Y|exact N].
 - apply T_New;[reflexivity|exact N].
 - intros;exact (miss_related _ _ _ _ _ _ true false V N).
 - intros;exact (miss_related _ _ _ _ _ _ false true V N).
Qed.
Print Assumptions miss.
