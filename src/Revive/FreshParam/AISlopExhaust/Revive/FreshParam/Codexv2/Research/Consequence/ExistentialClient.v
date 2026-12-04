(* A PL Church package can be published to a client that requests a case
   symbol. Only the call to the client crosses a keyed interface. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv PLRules.
From Revive.FreshParam.Codex Require Representation.
From Revive.FreshParam.Codexv2.Research.Parametric Require Local.
From Revive.FreshParam.Codexv2.Research.Target Require Existential.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Literal.
From Revive.FreshParam.Codexv2.Research.Consequence Require RawImports.
Import ListNotations.

Definition publish V := CAppR
 (Lam (TU (Representation.existential V))
   (TLamC (Lam (Existential.client V)
      (App (TAppC (Force (var_vl 1)) (var_cty 0))
           (VThunk (Local.seal (Force (var_vl 0)))))))) (VCThunk CHole).

Lemma publish_typed Γ V :
 FPL ∣ Γ ⊢ Representation.existential V ⇝c publish V : Γ ⊢ Existential.exists_type V.
Proof.
 unfold publish. eapply CT_AppR with (A:=TU (Representation.existential V)).
 - apply T_Lam;[exact I|]. apply T_TLamC,T_Lam;[exact I|].
   apply T_App with (A:=Representation.consumer V).
   + rewrite <-(cinst_ren_up (TArr (Representation.consumer V) (var_cty 0))).
     apply T_TAppC;[exact I|]. apply T_Force,T_Var;reflexivity.
   + apply T_Thunk,Local.seal_typed,T_Force,T_Var;reflexivity.
 - constructor;constructor.
Qed.

Theorem export_PL_equality Γ Ω vs V p q :
 pureG Γ -> Γ ⊢PLc p:Representation.existential V -> Γ ⊢PLc q:Representation.existential V ->
 Γ ⨾ [] ⨾ [] ⊩ PEqC (Representation.existential V) p q -> RawImports.imports (Γ++Ω) Ω vs ->
 ctx_equiv FPL Ω (cplug (publish V) (RawImports.link_program vs p))
                  (cplug (publish V) (RawImports.link_program vs q)) (Existential.exists_type V).
Proof.
 intros G P Q D S. eapply ctx_equiv_cong;[eapply RawImports.linked_equality;eassumption|apply publish_typed].
Qed.
Print Assumptions export_PL_equality.

From Revive.FreshParam.Codex.Bridge Require Import Stacks.
Lemma seal_subst a b r f :
 subst_cm a b r (Local.seal f)=Local.seal (subst_cm a b r f).
Proof.
 unfold Local.seal,Local.abstract;cbn [subst_cm subst_vty subst_vl].
 f_equal;f_equal;f_equal;f_equal.
 rewrite renSubst_cm substRen_cm. apply ext_cm;intros i;cbn.
 - unfold funcomp,up_vl_vty,up_vty_vty,scons. cbn. rewrite renRen_vty.
   apply extRen_vty;reflexivity.
 - change (ren_cty id id (ren_cty unscoped.shift id (b i))=ren_cty unscoped.shift id (b i)).
   apply rinstId'_cty.
 - change (ren_vl id id unscoped.shift (ren_vl unscoped.shift id id (r i))=ren_vl unscoped.shift id unscoped.shift (r i)).
   rewrite renRen_vl. apply extRen_vl;reflexivity.
Qed.

Lemma publish_call V p Q k :
 pure_steps (App (TAppC (cplug (publish V) p) Q) k)
            (App (TAppC p Q) (VThunk (Local.seal (Force k)))).
Proof.
 unfold publish;cbn [cplug vplug].
 eapply PS_cons;[intro h;apply S_App,S_AppC,S_Beta|].
 eapply PS_cons;[intro h;apply S_App,S_BetaC|].
 eapply PS_cons;[intro h;apply S_Beta|].
 eapply PS_cons;[intro h;apply S_App,S_AppC,S_Force|].
 match goal with |- pure_steps ?m ?n => enough (m=n) as -> by constructor end.
 unfold vsubst1,tsubstC.
 cbn [subst_cm subst_vl subst_cty] ; rewrite ?seal_subst.
 repeat f_equal.
 - change (subst_cm var_vty var_cty (scons k var_vl)
     (subst_cm (up_vl_vty var_vty) (up_vl_cty (scons Q var_cty)) (up_vl_vl var_vl)
       (ren_cm id id unscoped.shift (ren_cm id unscoped.shift id p)))=p).
   rewrite renRen_cm renSubst_cm substSubst_cm. apply idSubst_cm;intros;reflexivity.
 - change (subst_cty var_vty var_cty (ren_cty id id Q)=Q).
   rewrite rinstId'_cty. apply instId'_cty.
 - change (subst_cm var_vty var_cty (scons k var_vl)
    (subst_cm (up_vl_vty var_vty) (up_vl_cty (scons Q var_cty)) (up_vl_vl var_vl)
      (subst_cm (up_vl_vty (up_cty_vty var_vty)) (up_vl_cty (up_cty_cty var_cty)) (up_vl_vl (up_cty_vl (scons (VThunk p) var_vl))) (Local.seal (Force (var_vl 0)))))=Local.seal (Force k)).
   rewrite !seal_subst. reflexivity.
Qed.

