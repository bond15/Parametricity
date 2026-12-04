(* Equations of the native calculus are stable under all three substitutions.
   The environment at a context hole is lifted along its program binders. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate Safety.
From Revive.FreshParam.Codex.Bridge Require Import ContextPath Stacks CloseApply WrapperSubst.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Values ValueSubstitution.
Import ListNotations.

Definition sty r := subst_vty (tv r) (tc r).
Definition sct r := subst_cty (tv r) (tc r).
Definition supports r := subst_ok FPL (tv r) (tc r) (val r) [].
Definition lift_env b r := match b with
 | term=>Close (tv r) (tc r) (up_vl_vl (val r))
 | _=>lift_slot b r
 end.
Fixpoint lift_envs bs r := match bs with []=>r|b::bs=>lift_envs bs (lift_env b r) end.
Fixpoint context_c r C := match C with
 | CHole=>CHole | CForce V=>CForce (context_v r V)
 | CLam A C=>CLam (sty r A) (context_c (lift_env term r) C)
 | CAppL C v=>CAppL (context_c r C) (value r v) | CAppR m C=>CAppR (comp r m) (context_v r C)
 | CTLamV C=>CTLamV (context_c (lift_env valtype r) C) | CTAppV C A=>CTAppV (context_c r C) (sty r A)
 | CTLamC C=>CTLamC (context_c (lift_env comptype r) C) | CTAppC C B=>CTAppC (context_c r C) (sct r B)
 | CRecB0 C m n=>CRecB0 (context_v r C) (comp r m) (comp r n)
 | CRecB1 v C n=>CRecB1 (value r v) (context_c r C) (comp r n)
 | CRecB2 v m C=>CRecB2 (value r v) (comp r m) (context_c r C)
 | CRecProd0 C m=>CRecProd0 (context_v r C) (comp (lift_env term (lift_env term r)) m)
 | CRecProd1 v C=>CRecProd1 (value r v) (context_c (lift_env term (lift_env term r)) C)
 | CHalt C=>CHalt (context_v r C) | CFix B C=>CFix (sct r B) (context_c (lift_env term r) C)
 | CNew A C=>CNew (sty r A) (context_c (lift_env term r) C)
 | CRecOSum0 C v m n=>CRecOSum0 (context_v r C) (value r v) (comp (lift_env term r) m) (comp r n)
 | CRecOSum1 v C m n=>CRecOSum1 (value r v) (context_v r C) (comp (lift_env term r) m) (comp r n)
 | CRecOSum2 v w C n=>CRecOSum2 (value r v) (value r w) (context_c (lift_env term r) C) (comp r n)
 | CRecOSum3 v w m C=>CRecOSum3 (value r v) (value r w) (comp (lift_env term r) m) (context_c r C)
 end
with context_v r C := match C with
 | VCPairL C w=>VCPairL (context_v r C) (value r w)
 | VCPairR v C=>VCPairR (value r v) (context_v r C)
 | VCThunk C=>VCThunk (context_c r C)
 | VCInjL C w=>VCInjL (context_v r C) (value r w)
 | VCInjR v C=>VCInjR (value r v) (context_v r C)
 end.
Lemma subst_plug m :
 (forall C r, comp r (cplug C m) = cplug (context_c r C) (comp (lift_envs (cpath C) r) m)) /\
 (forall V r, value r (vplug V m) = vplug (context_v r V) (comp (lift_envs (vpath V) r) m)).
Proof.
 apply ctx_ind;intros;cbn [cplug vplug cpath vpath lift_envs context_c context_v].
 all: try reflexivity; match goal with
 | |- comp _ _ = _ => unfold comp at 1
 | |- value _ _ = _ => unfold value at 1 end;cbn [subst_cm subst_vl];rewrite ?subst_cm_upvl;f_equal;try reflexivity.
 all:match goal with H : forall _, _ |- _ = cplug (context_c ?z _) _ => exact (H z)
 | H : forall _, _ |- _ = vplug (context_v ?z _) _ => exact (H z) end.
Qed.

Lemma support_term A G K r : supports r G K -> supports (lift_env term r) (A::G) (sty r A::K).
Proof. apply subst_ok_cons. Qed.
Lemma support_val G K r : supports r G K -> supports (lift_env valtype r) (shiftV G) (shiftV K).
Proof. apply (subst_ok_shiftV FPL _ _ _ []). Qed.
Lemma support_comp G K r : supports r G K -> supports (lift_env comptype r) (shiftC G) (shiftC K).
Proof. apply (subst_ok_shiftC FPL _ _ _ []). Qed.
Lemma any_types r : okS FPL (tv r) (tc r).
Proof. split;intros;exact I. Qed.
Lemma value_typed G K x A r : FPL ∣ [] ∣ G ⊢v x:A -> supports r G K ->
 FPL ∣ [] ∣ K ⊢v value r x:sty r A.
Proof. intros T H;exact (proj1 (typed_subst FPL) [] _ _ _ T _ _ _ _ (any_types r) H). Qed.
Lemma comp_typed G K x B r : FPL ∣ [] ∣ G ⊢c x:B -> supports r G K ->
 FPL ∣ [] ∣ K ⊢c comp r x:sct r B.
Proof. intros T H;exact (proj2 (typed_subst FPL) [] _ _ _ T _ _ _ _ (any_types r) H). Qed.
Lemma sub_apply_v r B A : sct r (vinst B A) = vinst (sct (lift_env valtype r) B) (sty r A).
Proof. apply subst_vinst. Qed.
Lemma sub_apply_c r B A : sct r (cinst B A) = cinst (sct (lift_env comptype r) B) (sct r A).
Proof. apply subst_cinst. Qed.
Lemma subst_context Γ B :
 (forall C Δ D, FPL ∣ Γ ⊢ B ⇝c C : Δ ⊢ D -> forall r Δ', supports r Δ Δ' ->
  exists Γ', supports (lift_envs (cpath C) r) Γ Γ' /\
   FPL ∣ Γ' ⊢ sct (lift_envs (cpath C) r) B ⇝c context_c r C : Δ' ⊢ sct r D) /\
 (forall V Δ A, FPL ∣ Γ ⊢ B ⇝v V : Δ ⊢ A -> forall r Δ', supports r Δ Δ' ->
  exists Γ', supports (lift_envs (vpath V) r) Γ Γ' /\
   FPL ∣ Γ' ⊢ sct (lift_envs (vpath V) r) B ⇝v context_v r V : Δ' ⊢ sty r A).
Proof.
 apply ctx_typed_ind;intros;cbn [cpath vpath lift_envs context_c context_v].
 all:try solve [eexists;split;[eassumption|constructor]].
 all: match goal with IH : forall _ _, supports _ _ _ -> exists _, _, HR : supports ?r ?Γ ?Δ |- exists _, supports (lift_envs _ ?z) _ _ /\ _ =>
 let R := constr:(IH z _ ltac:(repeat first [exact HR|apply support_term|apply support_val|apply support_comp])) in
 destruct R as (Γh & HRh & HCtx);exists Γh;split;[exact HRh|] end.
 all: try rewrite sub_apply_v;try rewrite sub_apply_c.
 all: try solve [econstructor; first [eassumption|exact I|reflexivity|
 eapply value_typed;[eassumption|repeat (apply support_term);eassumption]|
 eapply comp_typed;[eassumption|repeat (apply support_term);eassumption]]].
 all:repeat match goal with
 | Ht : FPL ∣ [] ∣ ?G ⊢c ?m : ?T, HR : supports ?r ?G0 ?D |- context[comp ?z ?m] =>
 let Hnew := fresh in pose proof (comp_typed G _ m T z Ht ltac:(repeat first [exact HR|apply support_term|apply support_val|apply support_comp])) as Hnew;clear Ht
 | Ht : FPL ∣ [] ∣ ?G ⊢v ?m : ?T, HR : supports ?r ?G0 ?D |- context[value ?z ?m] =>
 let Hnew := fresh in pose proof (value_typed G _ m T z Ht ltac:(repeat first [exact HR|apply support_term|apply support_val|apply support_comp])) as Hnew;clear Ht
 end.
 all:solve [econstructor;first [eassumption|reflexivity|exact I]].
Qed.


Lemma substitute_wk r m : comp (lift_env term r) (ren_cm id id unscoped.shift m) =
 ren_cm id id unscoped.shift (comp r m).
Proof. unfold comp;cbn;rewrite renSubst_cm substRen_cm;apply ext_cm;intro;unfold funcomp;cbn;asimpl;reflexivity. Qed.
Lemma substitute_vwk r m : comp (lift_env valtype r) (ren_cm unscoped.shift id id m) =
 ren_cm unscoped.shift id id (comp r m).
Proof. unfold comp;cbn;rewrite renSubst_cm substRen_cm;apply ext_cm;reflexivity. Qed.
Lemma substitute_cwk r m : comp (lift_env comptype r) (ren_cm id unscoped.shift id m) =
 ren_cm id unscoped.shift id (comp r m).
Proof. unfold comp;cbn;rewrite renSubst_cm substRen_cm;apply ext_cm;reflexivity. Qed.
Lemma substitute_split r k :
 comp (lift_env term (lift_env term r)) (split_k k)=split_k (comp (lift_env term r) k).
Proof.
 unfold comp,split_k;cbn [lift_env tv tc val];rewrite !substSubst_cm.
 apply ext_cm;intros [|i];unfold funcomp;cbn;unfold up_vl_vl,funcomp;cbn;asimpl;try reflexivity.
 unfold funcomp;rewrite rinstInst'_vl;apply ext_vl;reflexivity.
Qed.
Lemma substitute_fill r k v : comp r (vsubst1 k v)=vsubst1 (comp (lift_env term r) k) (value r v).
Proof.
 unfold comp,vsubst1,value;cbn [lift_env tv tc val];rewrite !substSubst_cm;apply ext_cm;intros [|i];
 unfold funcomp;cbn;unfold up_vl_vl,funcomp;cbn;asimpl;reflexivity.
Qed.
Lemma substitute_fv r k v : value r (fill_value k v)=fill_value (value (lift_env term r) k) (value r v).
Proof.
 unfold value,fill_value;cbn [lift_env tv tc val];rewrite !substSubst_vl;apply ext_vl;intros [|i];
 unfold funcomp;cbn;unfold up_vl_vl,funcomp;cbn;asimpl;reflexivity.
Qed.
Theorem elementary_substitution r m n : elementary m n -> elementary (comp r m) (comp r n).
Proof.
 induction 1 as [m n H|A m|A m|m|m|v k].
 - apply internal,pure_subst,H.
 - unfold comp at 1;cbn [subst_cm];rewrite subst_cm_upvl.
   change (elementary (New (sty r A) (comp (lift_env term r) (ren_cm id id unscoped.shift m))) (comp r m)).
   rewrite substitute_wk;apply drop.
 - unfold comp at 1;cbn [subst_cm];rewrite subst_cm_upvl.
   change (elementary (Lam (sty r A) (App (comp (lift_env term r) (ren_cm id id unscoped.shift m)) (var_vl 0))) (comp r m)).
   rewrite substitute_wk;apply eta_arg.
 - change (elementary (TLamV (TAppV (comp (lift_env valtype r) (ren_cm unscoped.shift id id m)) (var_vty 0))) (comp r m)).
   rewrite substitute_vwk;apply eta_value.
 - change (elementary (TLamC (TAppC (comp (lift_env comptype r) (ren_cm id unscoped.shift id m)) (var_cty 0))) (comp r m)).
   rewrite substitute_cwk;apply eta_computation.
 - rewrite substitute_fill;unfold comp at 1;cbn [subst_cm];rewrite !subst_cm_upvl.
   change (elementary (RecProd (value r v) (comp (lift_env term (lift_env term r)) (split_k k)))
      (vsubst1 (comp (lift_env term r) k) (value r v))).
   rewrite substitute_split;apply eta_product.
Qed.
Theorem computation_substitution Γ B m n : equation Γ B m n -> forall r Δ,
 supports r Γ Δ -> equation Δ (sct r B) (comp r m) (comp r n).
Proof.
 induction 1 as [Γ B m HT|Γ B m n E IH|Γ B m n k E1 IH1 E2 IH2|Γ B m n C Δ D E IH CT|Γ B m n HL HR Step|Γ B D v k Hv Hk];intros r Δ' V.
 - apply reflexivity_rule;eapply comp_typed;eassumption.
 - apply symmetry_rule,IH,V.
 - eapply transitivity_rule;[apply IH1,V|apply IH2,V].
 - destruct (proj1 (subst_context _ _) _ _ _ CT r Δ' V) as (Δh & Vh & TC).
   rewrite (proj1 (subst_plug m) C r) (proj1 (subst_plug n) C r).
   eapply context_rule;[apply IH,Vh|exact TC].
 - apply equation_rule;[eapply comp_typed|eapply comp_typed|apply elementary_substitution];eassumption.
 - rewrite !substitute_fill. eapply thunk_eta_rule;[exact (value_typed _ _ _ _ _ Hv V)|].
   exact (comp_typed _ _ _ _ _ Hk (support_term _ _ _ _ V)).
Qed.
Theorem value_substitution Γ A v w : vequation Γ A v w -> forall r Δ,
 supports r Γ Δ -> vequation Δ (sty r A) (value r v) (value r w).
Proof.
 induction 1 as [Γ A v Tv|Γ A v w E IH|Γ A v w u E1 IH1 E2 IH2|Γ B m n C Δ A E CT|Γ B A v f Tv Tf];intros r K S.
 - apply value_refl;eapply value_typed;eassumption.
 - apply value_sym,IH,S.
 - eapply value_trans;[apply IH1,S|apply IH2,S].
 - destruct (proj2 (subst_context _ _) _ _ _ CT r K S) as (Γ' & Vh & TC).
   rewrite (proj2 (subst_plug m) C r) (proj2 (subst_plug n) C r).
   eapply value_plug;[eapply computation_substitution;[exact E|exact Vh]|exact TC].
 - rewrite !substitute_fv. eapply value_thunk_eta_under;[exact (value_typed _ _ _ _ _ Tv S)|].
   exact (value_typed _ _ _ _ _ Tf (support_term _ _ _ _ S)).
Qed.
Definition type_parameters a b := Close a b var_vl.
Lemma supported_types G a b : supports (type_parameters a b) G (map (subst_vty a b) G).
Proof. intros i A K;apply T_Var;rewrite nth_error_map K;reflexivity. Qed.
Corollary value_types G A v w a b : vequation G A v w ->
 vequation (map (subst_vty a b) G) (subst_vty a b A) (subst_vl a b var_vl v) (subst_vl a b var_vl w).
Proof. intro E;exact (value_substitution _ _ _ _ E _ _ (supported_types G a b)). Qed.
Print Assumptions computation_substitution.
Print Assumptions value_types.
