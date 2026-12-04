(* Higher-order assertions over the type-erased method algebra. Their
   interpretation is independent of every implicit result annotation. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Soundness.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import ErasedAlgebra Language AssertionShape.
Import ListNotations.

Fixpoint kind (ks : nat -> lsk) (e : assertion) : lsk :=
  match e with
  | LogicalVar i => ks i
  | ValueLambda _ e => KArrV (kind ks e)
  | ValueApp e _ => match kind ks e with KArrV s => s | _ => KProp end
  | LogicalLambda τ e => KArrL (sk τ) (kind (scons (sk τ) ks) e)
  | LogicalApp e _ => match kind ks e with KArrL _ u => u | _ => KProp end
  | _ => KProp
  end.

Fixpoint meaning (η : penv) (γ : nat -> uv) (δ : senv) (e : assertion) (s : lsk) {struct e} : lsem s :=
  match e with
  | LogicalVar i => cast (projT1 (δ i)) s (projT2 (δ i))
  | ValueLambda _ e => match s as s0 return lsem s0 with
                 | KArrV u => fun v => meaning η (scons v γ) δ e u | s0 => dflt s0 end
  | ValueApp e V => meaning η γ δ e (KArrV s) (subst_uv γ V)
  | LogicalLambda τ e => match s as s0 return lsem s0 with
                 | KArrL t u => match lsk_eq_dec t (sk τ) with
                                | left _ => fun x => meaning η γ (dcons t x δ) e u
                                | right _ => dflt (KArrL t u) end
                 | s0 => dflt s0 end
  | LogicalApp e e' => meaning η γ δ e (KArrL (kind (sorts δ) e') s) (meaning η γ δ e' (kind (sorts δ) e'))
  | Equal A V W => match s as s0 return lsem s0 with
                 | KProp => tPV (semV A) η (subst_uv γ V) (subst_uv γ W) | s0 => dflt s0 end
  | Implies φ ψ => match s as s0 return lsem s0 with
                | KProp => meaning η γ δ φ KProp -> meaning η γ δ ψ KProp | s0 => dflt s0 end
  | AllValues A φ => match s as s0 return lsem s0 with
                 | KProp => forall v, tPV (semV A) η v v -> meaning η (scons v γ) δ φ KProp | s0 => dflt s0 end
  | AllLogical τ φ => match s as s0 return lsem s0 with
                 | KProp => forall t (x : lsem t), t = sk τ -> resp t x x -> lperS τ η t x x -> meaning η γ (dcons t x δ) φ KProp
                 | s0 => dflt s0 end
  | AllVTypes φ => match s as s0 return lsem s0 with
                | KProp => forall P : VPER, meaning (pconsV P η) γ δ φ KProp | s0 => dflt s0 end
  | AllCTypes φ => match s as s0 return lsem s0 with
                | KProp => forall P : CPER, meaning (pconsC P η) γ δ φ KProp | s0 => dflt s0 end
  | Admissible B B' R => match s as s0 return lsem s0 with
                   | KProp => closedR (tPC (semC B) η) (tPC (semC B') η)
                                (restrict (tPC (semC B) η) (tPC (semC B') η)
                                   (fun c d => meaning η γ δ R (KArrV (KArrV KProp)) (UThunk c) (UThunk d)))
                   | s0 => dflt s0 end
  end.


Lemma kind_erase x : forall ks,kind ks (erase x)=skof ks x.
Proof. induction x;intros;cbn;rewrite ?IHx,?IHx1,?IHx2;reflexivity. Qed.
Lemma dcons_related t x y d f : resp t x y -> (forall i,erel (d i) (f i)) ->
 forall i,erel (dcons t x d i) (dcons t y f i).
Proof. intros T Q [|j];[exists t,x,y;auto|apply Q]. Qed.
Lemma sort_agreement x d f : (forall i,erel (d i) (f i)) -> skof (sorts d) x=skof (sorts f) x.
Proof. intro E;apply skof_ext;intro i;destruct (E i) as (s&a&b&L&R&_);unfold sorts;rewrite L,R;reflexivity. Qed.
Theorem meaning_erase x : forall η γ δ δ',(forall i,erel (δ i) (δ' i)) ->
 forall s,resp s (meaning η γ δ (erase x) s) (den η γ δ' x s).
Proof.
 induction x;intros η γ δ δ' E s;cbn [erase meaning den];try (destruct s;[|apply dflt_resp|apply dflt_resp]).
 - destruct (E n) as (k&a&b&A&B&R);rewrite A,B;apply resp_cast,R.
 - destruct s;try apply dflt_resp;cbn;intros;apply IHx,E.
 - apply (IHx _ _ _ _ E (KArrV s)).
 - destruct s;try apply dflt_resp;cbn;destruct (lsk_eq_dec s1 (sk l));[|intros;apply dflt_resp].
   intros u v R;apply IHx,dcons_related;assumption.
 - rewrite kind_erase,(sort_agreement x2 _ _ E);apply (IHx1 _ _ _ _ E (KArrL _ s)),(IHx2 _ _ _ _ E).
 - reflexivity.
 - pose proof (IHx1 η γ δ δ' E KProp) as L;pose proof (IHx2 η γ δ δ' E KProp) as R;cbn in *;tauto.
 - split;intros H z Z;apply (IHx _ _ _ _ E KProp),H,Z.
 - split;intros H t p K R T;apply (IHx _ _ _ _ (dcons_related _ _ _ _ _ R E) KProp);apply H;assumption.
 - split;intros H V;apply (IHx _ _ _ _ E KProp),H.
 - split;intros H C;apply (IHx _ _ _ _ E KProp),H.
 - apply closedR_iff;[intros u v;reflexivity|intros u v;reflexivity|];apply restrict_iff;[intros u v;reflexivity|intros u v;reflexivity|].
   intros mx nx;apply (IHx _ _ _ _ E (KArrV (KArrV KProp))).
Qed.
Definition holds_native G η γ δ p := meaning η γ δ (direct schematic G p) KProp.
Theorem agrees G p q η γ δ : formula schematic G p q -> Dwf δ -> (holds_native G η γ δ p <-> holds η γ δ q).
Proof. intros F W;unfold holds_native;rewrite <-(annotation_independence _ _ _ _ F);apply (meaning_erase _ _ _ _ _ (Dwf_erel _ W) KProp). Qed.
Theorem elaboration_independent G p q r η γ δ : formula schematic G p q -> formula schematic G p r -> Dwf δ ->
 (holds η γ δ q <-> holds η γ δ r).
Proof. intros Q R W;rewrite <-(agrees _ _ _ _ _ _ Q W),<-(agrees _ _ _ _ _ _ R W);reflexivity. Qed.
Definition valid_native G D H p := forall η γ δ,Dwf δ -> GrelP η (hG schematic G) γ γ ->
 DrelP η (map (hL schematic) D) δ δ -> (forall z,In z H -> holds_native G η γ δ z) -> holds_native G η γ δ p.
Theorem proof_sound G D H p : Language.proves G D H p -> valid_native G D H p.
Proof.
 intros (J&q&Rs&Q&P) η γ δ W A B K;apply (agrees _ _ _ _ _ _ Q W);
 apply (Soundness.soundness _ _ _ _ P η γ δ W A B);intros z I.
 clear P Q A B;induction Rs;[inversion I|];destruct I as [<-|I].
 - eapply (agrees _ _ _ _ _ _ H W),K;left;reflexivity.
 - eapply IHRs;[intros j T;apply K;right;exact T|exact I].
Qed.
Print Assumptions elaboration_independent.
Print Assumptions proof_sound.
