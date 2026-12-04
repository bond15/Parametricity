(* The native assertion has a unique meaning in the model used for
   contextual adequacy. Logical sorts remain typed. Only type annotations
   of internal CBPV programs disappear when comparing compilations. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language AssertionShape.
From Revive.FreshParam.Codex.ScriptReplay Require Import Soundness.
Import ListNotations.
Module Ordinary := Revive.FreshParam.gen.UC_syntax.Core.

Fixpoint embedv (v:Ordinary.uv) : uv := match v with
 | Ordinary.var_uv i=>var_uv i | Ordinary.UTru=>UTru | Ordinary.UFls=>UFls
 | Ordinary.UPair x y=>UPair (embedv x) (embedv y) | Ordinary.UThunk m=>UThunk (embedc m)
 end
with embedc (m:Ordinary.uc) : uc := match m with
 | Ordinary.UForce v=>UForce (embedv v) | Ordinary.ULam k=>ULam (embedc k)
 | Ordinary.UApp k v=>UApp (embedc k) (embedv v)
 | Ordinary.URecB v l r=>URecB (embedv v) (embedc l) (embedc r)
 | Ordinary.URecProd v k=>URecProd (embedv v) (embedc k)
 | Ordinary.UHalt v=>UHalt (embedv v) | Ordinary.UErr=>UErr
 | Ordinary.UFix k=>UFix (embedc k) | Ordinary.UFixN i k=>UFixN i (embedc k) end.
Lemma embed_program :
 (forall v,embedv (Revive.FreshParam.Erase.erv v)=erv v) /\
 (forall m,embedc (Revive.FreshParam.Erase.erc m)=erc m).
Proof. apply vl_cm_ind_e;intros;cbn;congruence. Qed.
Lemma same_leaf v w : Revive.FreshParam.Erase.erv v=Revive.FreshParam.Erase.erv w -> erv v=erv w.
Proof. intro E;rewrite <-(proj1 embed_program v),<-(proj1 embed_program w),E;reflexivity. Qed.
Fixpoint kind (ks:nat->lsk) (a:AssertionShape.assertion) : lsk :=
 match a with
 | LogicalVar i=>ks i | ValueLambda _ p=>KArrV (kind ks p)
 | ValueApp p _=>match kind ks p with KArrV t=>t|_=>KProp end
 | LogicalLambda t p=>KArrL (sk t) (kind (scons (sk t) ks) p)
 | LogicalApp p _=>match kind ks p with KArrL _ t=>t|_=>KProp end
 | _=>KProp end.
Lemma erased_sort p : forall ks,kind ks (AssertionShape.erase p)=skof ks p.
Proof. induction p;intros;cbn;rewrite ?IHp,?IHp1,?IHp2;reflexivity. Qed.
Lemma same_sort p q : AssertionShape.erase p=AssertionShape.erase q -> forall ks,skof ks p=skof ks q.
Proof. intros E ks;now rewrite <-(erased_sort p),<-(erased_sort q),E. Qed.
Lemma related_sorts d f p : (forall i,erel (d i) (f i)) -> skof (sorts d) p=skof (sorts f) p.
Proof. intro E;apply skof_ext;intro i;destruct (E i) as (s&a&b&L&R&_);unfold sorts;rewrite L,R;reflexivity. Qed.
Lemma cons_related t x y d f : resp t x y -> (forall i,erel (d i) (f i)) ->
 forall i,erel (dcons t x d i) (dcons t y f i).
Proof. intros T Q [|j];[exists t,x,y;auto|apply Q]. Qed.
Theorem reading p : forall q,AssertionShape.erase p=AssertionShape.erase q ->
 forall η γ δ δ',(forall i,erel (δ i) (δ' i)) -> forall s,resp s (den η γ δ p s) (den η γ δ' q s).
Proof.
 induction p;destruct q;intros Shape η γ δ δ' Env s;cbn [AssertionShape.erase] in Shape;try discriminate;
 inversion Shape;subst;cbn [den];try (destruct s;[|apply dflt_resp|apply dflt_resp]).
 - destruct (Env n0) as (k&a&b&L&R&T);rewrite L,R;apply resp_cast,T.
 - destruct s;try apply dflt_resp;cbn;intros;eapply IHp;eassumption.
 - match goal with E:Revive.FreshParam.Erase.erv _=Revive.FreshParam.Erase.erv _ |- _=>rewrite (same_leaf _ _ E) end.
   eapply (IHp _ _ _ _ _ _ Env (KArrV s));eassumption.
 - destruct s;try apply dflt_resp;cbn;destruct (lsk_eq_dec s1 (sk l0));[|intros;apply dflt_resp].
   intros u v R;eapply IHp;[eassumption|apply cons_related;assumption].
 - match goal with E:AssertionShape.erase p2=AssertionShape.erase q2 |- _=>
   rewrite (same_sort _ _ E),(related_sorts δ δ' q2 Env) end.
   apply (IHp1 q1 ltac:(eassumption) _ _ _ _ Env (KArrL _ s));eapply IHp2;eassumption.
 - repeat match goal with E:Revive.FreshParam.Erase.erv _=Revive.FreshParam.Erase.erv _ |- _=>
     rewrite (same_leaf _ _ E);clear E end;reflexivity.
 - pose proof (IHp1 _ ltac:(eassumption) η γ δ δ' Env KProp) as L;
   pose proof (IHp2 _ ltac:(eassumption) η γ δ δ' Env KProp) as R;cbn in *;tauto.
 - split;intros H z Z;apply (IHp _ ltac:(eassumption) _ _ _ _ Env KProp),H,Z.
 - split;intros H t x J R T;apply (IHp _ ltac:(eassumption) _ _ _ _ (cons_related _ _ _ _ _ R Env) KProp);apply H;assumption.
 - split;intros H V;apply (IHp _ ltac:(eassumption) _ _ _ _ Env KProp),H.
 - split;intros H C;apply (IHp _ ltac:(eassumption) _ _ _ _ Env KProp),H.
 - apply closedR_iff;[intros u v;reflexivity|intros u v;reflexivity|];apply restrict_iff;[intros u v;reflexivity|intros u v;reflexivity|].
   intros x y;apply (IHp _ ltac:(eassumption) _ _ _ _ Env (KArrV (KArrV KProp))).
 Unshelve. all:assumption.
Qed.
Lemma agree e Γ p q r η γ δ : formula e Γ p q -> formula e Γ p r -> Dwf δ ->
 (holds η γ δ q <-> holds η γ δ r).
Proof.
 intros Q R W;exact (reading q r (eq_trans (annotation_independence _ _ _ _ Q)
    (eq_sym (annotation_independence _ _ _ _ R))) η γ δ δ (Dwf_erel _ W) KProp).
Qed.
