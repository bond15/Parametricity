(* Positive variables can be tested by full product patterns. This is
   admissible in the equational kernel by the positive eta law of CBPV. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import CloseApply Stacks Adapters.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Renaming Universal Congruence.
Import ListNotations.
Local Notation wk := (ren_cm id id unscoped.shift).
Local Notation wkv := (ren_vl id id unscoped.shift).
Definition fits r (Γ Δ : list vty) := forall i, nth_error Δ (r i) = nth_error Γ i.
Lemma fits_comp r k Γ Δ Ξ : fits r Γ Δ -> fits k Δ Ξ -> fits (fun i=> k(r i)) Γ Ξ.
Proof. intros H J i;rewrite J H;reflexivity. Qed.
Lemma fits_valid r Γ Δ : fits r Γ Δ -> valid (ren id id r) Γ Δ.
Proof. intros H i;cbn;rewrite H. destruct (nth_error Γ i);cbn;[rewrite rinstId'_vty|];reflexivity. Qed.
Definition fill r v m := subst_cm var_vty var_cty (scons v (fun i => var_vl (r i))) m.
Lemma fill_typed Γ Δ A B m r v : fits r Γ Δ -> FPL ∣ [] ∣ A::Γ ⊢c m : B ->
 FPL ∣ [] ∣ Δ ⊢v v : A -> FPL ∣ [] ∣ Δ ⊢c fill r v m : B.
Proof.
 intros H HT HV. eapply typed_csubst;[|exact HT]. intros [|i] X E;cbn in E|-*;[injection E as <-;exact HV|].
 constructor;now rewrite H.
Qed.
Lemma fill_id m : fill unscoped.shift (var_vl 0) m=m.
Proof. apply idSubst_cm;intros [|i];reflexivity. Qed.
Lemma split_typed Γ A D B m : FPL ∣ [] ∣ TProd A D::Γ ⊢c m : B ->
 FPL ∣ [] ∣ D::A::Γ ⊢c split_k m : B.
Proof.
 intro HT. apply (fill_typed Γ (D::A::Γ) (TProd A D) B m (fun i=>S(S i)) (VPair (var_vl 1) (var_vl 0)));
 [intro i;reflexivity|exact HT|repeat constructor;reflexivity].
Qed.
Lemma eta_case Γ A D B m : FPL ∣ [] ∣ TProd A D::Γ ⊢c m : B ->
 equation (TProd A D::Γ) B
   (RecProd (var_vl 0) (ren_cm id id (up_ren (up_ren unscoped.shift)) (split_k m))) m.
Proof.
 intro HT. set (k := ren_cm id id (up_ren unscoped.shift) m).
 assert (Ev : vsubst1 k (var_vl 0)=m).
 { unfold vsubst1,k. rewrite renSubst_cm. apply idSubst_cm;intros [|i];reflexivity. }
 assert (Ek : split_k k = ren_cm id id (up_ren (up_ren unscoped.shift)) (split_k m)).
 { unfold split_k,k;rewrite renSubst_cm substRen_cm;apply ext_cm;intros [|i];reflexivity. }
 eapply equation_rule;[|exact HT|rewrite -Ek -Ev;apply eta_product].
 eapply (T_RecProd _ _ _ _ _ A D);[constructor;reflexivity|].
 eapply typed_cren;[|apply split_typed,HT]. intros [|[|i]];reflexivity.
Qed.
Lemma product_ext Γ A D B m n : FPL ∣ [] ∣ TProd A D::Γ ⊢c m : B ->
 FPL ∣ [] ∣ TProd A D::Γ ⊢c n : B -> equation (D::A::Γ) B (split_k m) (split_k n) ->
 equation (TProd A D::Γ) B m n.
Proof.
 intros HM HN E. eapply transitivity_rule;[apply symmetry_rule,eta_case,HM|].
 eapply transitivity_rule;[|apply eta_case,HN].
 eapply (context_rule (D::A::TProd A D::Γ) B _ _ (CRecProd1 (var_vl 0) CHole)).
 - eapply eq_ren_x;[exact E|]. apply fits_valid;intros [|[|i]];reflexivity.
 - eapply CT_RecProd1;[constructor;reflexivity|constructor].
Qed.

Fixpoint shaped A v : Prop := match A with
 | TProd X Y => match v with VPair x y=>shaped X x /\ shaped Y y | _=>False end
 | _=>True end.
Lemma shaped_ren A v a b x : shaped A v -> shaped A (ren_vl a b x v).
Proof. revert v;induction A;intros v H;try exact I;destruct v;try contradiction;cbn in *;intuition. Qed.
Lemma shaped_view A t v : shaped A v <-> shaped (viewV t A) v.
Proof. destruct t;[|reflexivity]. revert v;induction A;intros;try reflexivity;destruct v;cbn;try reflexivity;rewrite IHA1 IHA2;reflexivity. Qed.

Lemma fill_split r a m :
 fill r a (Lam TBool (split_k m)) = Lam TBool (fill (fun i=>S(r i)) (VPair (wkv a) (var_vl 0)) m).
Proof.
 unfold fill,split_k. cbn [subst_cm]. f_equal. rewrite substSubst_cm;apply ext_cm;intros [|i];reflexivity.
Qed.
Lemma fill_split_lam T r a m :
 fill r a (Lam T (split_k m)) = Lam T (fill (fun i=>S(r i)) (VPair (wkv a) (var_vl 0)) m).
Proof.
 unfold fill,split_k. cbn [subst_cm]. rewrite subst_id_vty. f_equal. rewrite substSubst_cm;apply ext_cm;intros [|i];reflexivity.
Qed.
Lemma fill_split_comp k r b a m :
 fill k b (fill (fun i=>S(r i)) (VPair (wkv a) (var_vl 0)) m) =
 fill (fun i=>k(r i)) (VPair (ren_vl id id k a) b) m.
Proof.
 unfold fill;rewrite substSubst_cm. apply ext_cm;intros [|i];try reflexivity.
 cbn [funcomp scons subst_vl];f_equal. rewrite renSubst_vl rinstInst'_vl. apply ext_vl;reflexivity.
Qed.
Lemma invert_arg Γ D B p q : equation Γ (TArr D B) (Lam D p) (Lam D q) ->
 equation (D::Γ) B p q.
Proof.
 intros E. destruct (equation_typed _ _ _ _ E) as [HP HQ]. inversion HP;inversion HQ;subst.
 set (x := var_vl 0).
 pose proof (eq_wk _ _ _ _ D E) as Ew.
 assert (Hb:equation (D::Γ) B (atArg (Lam D p)) (atArg (Lam D q))).
 { eapply (context_rule _ _ _ _ (CAppL CHole x) _ _ Ew).
   eapply CT_AppL;[constructor|constructor;reflexivity]. }
 destruct (equation_typed _ _ _ _ Hb) as [HL HR].
 eapply transitivity_rule;[apply symmetry_rule;eapply lred;[exact HL|eassumption|apply betaArg]|].
 eapply transitivity_rule;[exact Hb|eapply lred;[exact HR|eassumption|apply betaArg]].
Qed.

Theorem pattern_ext A : forall Γ B m n,
 FPL ∣ [] ∣ A::Γ ⊢c m : B -> FPL ∣ [] ∣ A::Γ ⊢c n : B ->
 (forall Δ r v, fits r Γ Δ -> FPL ∣ [] ∣ Δ ⊢v v : A -> shaped A v ->
    equation Δ B (fill r v m) (fill r v n)) -> equation (A::Γ) B m n.
Proof.
 induction A as [x| |A IHA D IHD|Q|Q IH|];intros Γ B m n HM HN H.
 all:try solve [rewrite -{1}(fill_id m) -{1}(fill_id n);apply H;[intro i;reflexivity|constructor;reflexivity|exact I]].
 apply product_ext;[exact HM|exact HN|]. apply invert_arg.
 eapply IHA;[apply T_Lam;[exact I|apply split_typed,HM]|apply T_Lam;[exact I|apply split_typed,HN]|].
 intros Δ r a Vr Va Sa;rewrite !fill_split_lam. eapply (context_rule _ _ _ _ (CLam D CHole));[|apply CT_Lam;[exact I|constructor]].
 apply IHD.
 - eapply fill_typed;[intros i;apply Vr|exact HM|constructor;[apply typed_wk,Va|constructor;reflexivity]].
 - eapply fill_typed;[intros i;apply Vr|exact HN|constructor;[apply typed_wk,Va|constructor;reflexivity]].
 - intros Ξ k b Vk Vb Sb. rewrite !fill_split_comp. apply H.
   + eapply fits_comp;eassumption.
   + constructor;[|exact Vb]. pose proof (rvl_typed _ _ _ _ _ Va (fits_valid k _ _ Vk)) as HV.
     change (FPL ∣ [] ∣ Ξ ⊢v ren_vl id id k a : ren_vty id id A) in HV. now rewrite rinstId'_vty in HV.
   + split;[apply shaped_ren,Sa|exact Sb].
Qed.
Print Assumptions pattern_ext.
