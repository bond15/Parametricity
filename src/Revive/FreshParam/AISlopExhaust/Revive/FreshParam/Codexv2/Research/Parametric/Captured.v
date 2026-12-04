(* The prelim's captured-tag implementation, considered at its entire
   locally fresh polymorphic interface and with a freely supplied old key. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv OblTests.
From Revive.FreshParam.Codex.Bridge Require Import TTSound WrapperSubst Observation.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import Freshness Local.
Import ListNotations.

Definition keyed (test:bool) old :=
 TLamV (Lam Local.local_case
 (if test then RecOSum (var_vl 0) (VInj old VTru) (Halt VTru) (Halt VFls)
          else Halt VFls)).
Definition implementation test := keyed test (var_vl 1).
Definition protected test := Local.seal (implementation test).
Lemma original : implementation true=eqB.
Proof. reflexivity. Qed.

Lemma protected_typed test : [] ∣ [TCase TBool] ⊢FPLc protected test : TAllV TObs.
Proof.
 apply Local.seal_typed;destruct test;[exact eqB_typed|].
 apply T_TLamV,T_Lam;[exact I|apply T_Halt,T_False].
Qed.
Lemma closing test ζ a : WrapperSubst.val ζ 0=VName a ->
 comp ζ (protected test)=Local.seal (keyed test (VName a)).
Proof.
 intro H;destruct test;unfold comp,protected,Local.seal,Local.abstract,implementation,keyed;
 cbn;unfold up_vty_vl,funcomp;rewrite ?H;reflexivity.
Qed.
Lemma private_call test a n A : n<>a ->
 pure_steps (App (TAppV (keyed test (VName a)) A) (VName n)) (Halt VFls).
Proof.
 intro E;unfold keyed;destruct test; eapply PS_cons;[intro;apply S_App,S_BetaV| |intro;apply S_App,S_BetaV|];
 eapply PS_cons;[intro;apply S_Beta| |intro;apply S_Beta|].
 - eapply PS_cons;[intro;apply S_NoMatch,E|constructor].
 - constructor.
Qed.

Section logical.
Context `{fplG Σ}.
Theorem protected_related u v :
 ⊢ qC true [TCase TBool] (protected u) (protected v) (TAllV TObs).
Proof.
 iIntros "!>" (δ ζ ξ) "#G".
 iDestruct ("G" $! 0 (TCase TBool) with "[%]") as (a b E) "#nm";[reflexivity|].
 injection E as ea eb;rewrite (closing _ _ _ ea) (closing _ _ _ eb).
 iApply (seal_fresh [(a,b)] with "[] []").
 - iDestruct "nm" as (g) "(#auth & _ & _)". cbn. iFrame "#";done.
 - iIntros "!>" (A A' R n m) "%F #N".
   destruct (F a b (or_introl eq_refl)) as [L K].
   iApply (TT_expand _ _ _ _ _ (private_call _ _ _ _ L) (private_call _ _ _ _ K)).
   iIntros "!>" (s t) "%T";injection T as -> ->. cbn [run].
   iApply (OE_term (TVHalt VFls) (TVHalt VFls)). right;exists VFls;auto.
Qed.
End logical.

Theorem sealed_capture_is_constant : ctx_equiv FPL [TCase TBool]
 (Local.seal eqB) (protected false) (TAllV TObs).
Proof.
 change (ctx_equiv FPL [TCase TBool] (protected true) (protected false) (TAllV TObs)).
 apply native_sound;[apply protected_typed|apply protected_typed|intros;apply protected_related|intros;apply protected_related].
Qed.
Print Assumptions sealed_capture_is_constant.

From Revive.FreshParam.Codexv2.Research.Boundary Require Kernel Fusion.
Lemma false_implementation Γ : Kernel.equation Γ (TAllV TObs) (protected false) (TLamV (Halt VFls)).
Proof.
 eapply (Kernel.context_rule _ _ _ _ (CTLamV CHole));[|constructor;constructor].
 eapply Kernel.transitivity_rule with (n:=New (var_vty 0) (Halt VFls)).
 - eapply (Kernel.context_rule _ _ _ _ (CNew (var_vty 0) CHole));[|constructor;[reflexivity|constructor]].
   apply Fusion.evaluate.
   + eapply (T_App _ _ _ _ _ Local.local_case).
     * exact (T_TAppV FPL [] _ _ (TArr Local.local_case TObs) (var_vty 0) I
           ltac:(apply T_TLamV,T_Lam;[exact I|apply T_Halt,T_False])).
     * apply T_Var;reflexivity.
   + eapply PS_cons;[intro;apply S_App,S_BetaV|]. eapply PS_cons;[intro;apply S_Beta|constructor].
 - apply Kernel.equation_rule;[apply T_New;[reflexivity|apply T_Halt,T_False]|apply T_Halt,T_False|].
   exact (Kernel.drop (var_vty 0) (Halt VFls)).
Qed.
Theorem captured_tag : ctx_equiv FPL [TCase TBool] (Local.seal eqB) (TLamV (Halt VFls)) (TAllV TObs).
Proof.
 eapply ctx_equiv_trans;[exact sealed_capture_is_constant|apply Kernel.sound,false_implementation].
Qed.
Print Assumptions captured_tag.
