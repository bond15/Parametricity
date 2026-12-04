(* The one-binder export computes to the generative existential constructor. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex Require Representation.
From Revive.FreshParam.Codex.Bridge Require Import TTBoundary WrapperSubst.
From Revive.FreshParam.Codexv2.Research.Target Require Existential PayloadSyntax.
From Revive.FreshParam.Codexv2.Research.Consequence Require Import ExistentialClient.
From Revive.FreshParam.Codexv2.Research.Parametric Require Local.
From Revive.FreshParam.Codexv2.Research.Boundary Require Kernel Fusion.
Import ListNotations.

Lemma raw_package_typed Γ V A v : FPL ∣ [] ∣ Γ ⊢v v:Existential.fields V A ->
 FPL ∣ [] ∣ Γ ⊢c Representation.package V A v:Representation.existential V.
Proof.
 intro H;apply T_TLamC,T_Lam;[exact I|].
 eapply T_App with (A:=ren_vty id unscoped.shift (Existential.fields V A)).
 - rewrite <-(Existential.lift_fields V A).
   eapply (T_TAppV _ _ _ _ (TArr(ren_vty id unscoped.shift V)(var_cty 0)));[exact I|apply T_Force,T_Var;reflexivity].
 - apply (proj1 (typed_ren FPL) _ _ _ _ H id unscoped.shift unscoped.shift);intros i;cbn;unfold shiftC;rewrite nth_error_map;reflexivity.
Qed.
Local Ltac pure_tactic st := eapply PS_cons;[intro h;st|].
Lemma publication_reductions V A v : exists body,
 (forall h,step h (cplug (publish V) (Representation.package V A v)) h
                   (TLamC (Lam (Existential.client V) body))) /\
 pure_steps body (Existential.send A v).
Proof.
 let start := eval cbn [publish cplug vplug] in
   (cplug (publish V) (Representation.package V A v)) in
 lazymatch start with App (Lam ?t ?k) ?x =>
  let rhs := eval cbn [vsubst1 subst_cm] in (vsubst1 k x) in
  lazymatch rhs with TLamC (Lam ?q ?b) =>
   exists b;assert (EQ:q=Existential.client V) by (apply idSubst_vty;intros [|i];reflexivity);
   split;[intro h;rewrite <-EQ;apply S_Beta|]
  end end.
 pure_tactic ltac:(apply S_App,S_AppC,S_Force).
     pure_tactic ltac:(apply S_App,S_BetaC).
     pure_tactic ltac:(apply S_Beta).
     pure_tactic ltac:(apply S_App,S_AppV,S_Force).
     pure_tactic ltac:(apply S_App,S_BetaV).
     unfold Existential.send, PayloadSyntax.consume, PayloadSyntax.application, tsubstV.
     match goal with |- pure_steps ?m ?n => assert (E:m=n);[|rewrite E;constructor] end.
     cbn [subst_cm subst_vl ren_cm ren_vl subst_vty ren_vty scons funcomp id
      up_vl_vl up_cty_vl up_vty_vl up_vl_vty up_vl_cty up_cty_vty up_cty_cty up_vty_vty up_vty_cty
      upRen_vl_vl upRen_cty_vl upRen_vty_vl upRen_vl_vty upRen_vl_cty upRen_cty_vty upRen_cty_cty upRen_vty_vty upRen_vty_cty].
     repeat f_equal.
     all: fold subst_vl subst_vty subst_cty ren_vl ren_vty ren_cty.
     all: cbn [var_zero id scons funcomp up_vl_vty].
     all: repeat first [rewrite renSubst_vty|rewrite renSubst_vl|rewrite substSubst_vl|rewrite substSubst_vty|rewrite renRen_vl|rewrite renRen_vty].
     all: try match goal with
      | |- _ = ren_vty ?a ?b ?v => rewrite (rinstInst'_vty a b v);apply ext_vty
      | |- _ = ren_vl ?a ?b ?c ?v => rewrite (rinstInst'_vl a b c v);apply ext_vl
      end;try (intros [|i];reflexivity).
     unfold up_vl_vty, funcomp, var_zero, id, Datatypes.id, scons.
     fold ren_vty. rewrite rinstId'_vty. rewrite (rinstInst'_vty id unscoped.shift A).
     apply ext_vty;intros [|i];reflexivity.
Qed.

Theorem package_equation Γ V A v : FPL ∣ [] ∣ Γ ⊢v v:Existential.fields V A ->
 Kernel.equation Γ (Existential.exists_type V)
  (cplug (publish V) (Representation.package V A v)) (Existential.pack V A v).
Proof.
 intro X;pose proof (raw_package_typed _ _ _ _ X) as TV.
 pose proof (proj1 (plug_typed _ _ _ _ TV) _ _ _ (publish_typed Γ V)) as T.
 destruct (publication_reductions V A v) as [body [S R]].
 pose proof (preservation _ _ _ _ _ (S []) _ _ T) as U.
 eapply Kernel.transitivity_rule.
 - apply Fusion.evaluate;[exact T|eapply PS_cons;[apply S|constructor]].
 - unfold Existential.pack.
   eapply (Kernel.context_rule _ _ _ _ (CTLamC (CLam (Existential.client V) CHole)));
     [|apply CT_TLamC,CT_Lam;[exact I|constructor]].
   apply Fusion.evaluate;[inv_typed;assumption|exact R].
Qed.
Theorem package_coherence Γ V A v : FPL ∣ [] ∣ Γ ⊢v v:Existential.fields V A ->
 ctx_equiv FPL Γ (cplug (publish V) (Representation.package V A v))
   (Existential.pack V A v) (Existential.exists_type V).
Proof. intro H; apply Kernel.sound, package_equation, H. Qed.
Print Assumptions package_equation.
Print Assumptions package_coherence.

From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Literal.
From Revive.FreshParam.Codexv2.Research.Consequence Require PublicInterface.

(* The source premise is an ordinary PL equality proof for the original
   Church packages. At the public interface the native package allocates
   just when it invokes the keyed continuation on the hidden type. *)
Theorem source_representation_independence Γ V A C v w :
 pureG Γ -> plV V=true -> plV A=true -> plV C=true ->
 Γ ⊢PLv v:Representation.fields_at V A -> Γ ⊢PLv w:Representation.fields_at V C ->
 Γ ⨾ [] ⨾ [] ⊩ PEqC (Representation.existential V)
                     (Representation.package V A v) (Representation.package V C w) ->
 ctx_equiv FPL Γ (Existential.pack V A v) (Existential.pack V C w) (Existential.exists_type V).
Proof.
 intros G T TA TC X Y D.
 eapply ctx_equiv_trans;[apply ctx_equiv_sym,package_coherence,(proj1 use_source),X|].
 eapply ctx_equiv_trans;[|apply package_coherence,(proj1 use_source),Y].
 eapply ctx_equiv_cong;[|apply publish_typed].
 apply PublicInterface.sound,PublicInterface.translate;auto using Representation.package_typed.
Qed.
Print Assumptions source_representation_independence.
