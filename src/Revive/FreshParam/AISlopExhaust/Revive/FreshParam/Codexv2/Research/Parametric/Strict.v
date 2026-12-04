(* A sufficient observation test for open FPL equations, applied to
   scope extrusion for each of the language's strict eliminators. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Derived OblTests PLRules.
From Revive.FreshParam.Codex.Bridge Require Import TTSound WrapperSubst Stacks.
From Revive.FreshParam.Codex.Nominal Require Replay.
Import ListNotations.

Definition stack_preorder m n :=
 forall z k s x, witnesses s (run k (comp z m)) x -> witnesses s (run k (comp z n)) x.
Section comparison.
Context `{fplG Σ}.
Lemma right_stack Γ B m n : FPL ∣ [] ∣ Γ ⊢c m : B ->
  stack_preorder m n -> ⊢ qC true Γ m n B.
Proof.
 intros T Incl. iIntros "!>" (d z t) "#G". iIntros "!>" (k l) "#K".
 iPoseProof (ttfund_c _ _ _ T $! d z t with "G") as "C".
 iSpecialize ("C" $! k l with "K").
 iIntros (h s) "%hs S". iApply (wp_wand with "[S]").
 { iApply ("C" $! h s with "[%] S"). exact hs. }
 iIntros (x) "%E";iPureIntro. exact (Incl t l s x E).
Qed.
End comparison.

Theorem raw_stack_sufficient Γ B m n :
 FPL ∣ [] ∣ Γ ⊢c m : B -> FPL ∣ [] ∣ Γ ⊢c n : B ->
 stack_preorder m n -> stack_preorder n m -> ctx_equiv FPL Γ m n B.
Proof. intros L R F G; apply native_sound;auto using right_stack. Qed.

Definition lockstep m n :=
 forall z s, exists u p, step s (comp z m) u p /\ step s (comp z n) u p.

Lemma nonterminal_before s m s' p :
 step s m s' p -> forall y, m <> of_tval y.
Proof. intros S y ->. destruct y;inversion S. Qed.

Lemma lockstep_preorder m n : lockstep m n -> stack_preorder m n.
Proof.
 intros H z k s x (e & y & E & O).
 destruct (H z s) as (u & p & S & T).
 pose proof (run_step k _ _ _ _ S) as F.
 inversion E as [start state| ss mm h q h' y' First Next];subst.
 - exfalso. eapply nonterminal_before;[exact F|eauto].
 - destruct (step_det _ _ _ _ First _ _ F) as [-> ->].
   exists e,y;split;[econstructor;[apply run_step,T|exact Next]|exact O].
Qed.
Lemma lockstep_equation Γ B m n :
 FPL ∣ [] ∣ Γ ⊢c m : B -> FPL ∣ [] ∣ Γ ⊢c n : B ->
 lockstep m n -> ctx_equiv FPL Γ m n B.
Proof.
 intros L R H; apply raw_stack_sufficient;auto using lockstep_preorder.
 apply lockstep_preorder. intros z s;destruct (H z s) as (u & p & F & G);eauto.
Qed.

Definition raise_item (e:citem) :=
 match e with AppCtx v => AppCtx (ren_vl id id unscoped.shift v)
 | TAppVCtx A => TAppVCtx A | TAppCCtx B => TAppCCtx B end.
Lemma new_scope_square A m e :
 lockstep (fill_citem e (New A m)) (New A (fill_citem (raise_item e) m)).
Proof.
 intros z s. destruct e;unfold comp,raise_item;cbn [fill_citem subst_cm].
 all:eexists; eexists;split;[econstructor;apply S_New|].
 all:eapply eq_rect_r with (P:=fun p => step s _ _ p);[apply S_New|].
 all:unfold vsubst1;cbn [subst_cm];f_equal.
 - rewrite renSubst_vl substSubst_vl. apply ext_vl; intro i.
   + unfold funcomp;cbn. rewrite subst_id_vty. unfold up_vl_vty,funcomp;rewrite rinstId'_vty;reflexivity.
   + unfold funcomp;cbn. rewrite subst_id_cty. unfold up_vl_cty,funcomp;rewrite rinstId'_cty;reflexivity.
   + unfold funcomp. cbn. rewrite renSubst_vl. symmetry;apply idSubst_vl;reflexivity.
 - rewrite subst_id_vty. apply ext_vty;intro i;unfold up_vl_vty,up_vl_cty,funcomp;rewrite ?rinstId'_vty ?rinstId'_cty;reflexivity.
 - rewrite subst_id_cty. apply ext_cty;intro i;unfold up_vl_vty,up_vl_cty,funcomp;rewrite ?rinstId'_vty ?rinstId'_cty;reflexivity.
Qed.
Print Assumptions raw_stack_sufficient.
Print Assumptions new_scope_square.
