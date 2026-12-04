(* A small computation equality calculus for native FPL.
   The rules concern beta steps, typed eta, fresh allocation, and typed
   program contexts. They mention no PL proof or wrapper. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import
 CloseApply WrapperSubst TTBoundary TTCompat TTSound MixedBoundary Stacks.
Import ListNotations.

Local Notation wk := (ren_cm id id unscoped.shift).
Local Notation Wv := (ren_vl id id unscoped.shift).
Definition split_k (k : cm) :=
 subst_cm var_vty var_cty (scons (VPair (var_vl 1) (var_vl 0)) (fun i => var_vl (S (S i)))) k.
Inductive elementary : cm -> cm -> Prop :=
| internal m n : pure_steps m n -> elementary m n
| drop A m : elementary (New A (wk m)) m
| eta_arg A m : elementary (Lam A (atArg m)) m
| eta_value m : elementary (TLamV (atV m)) m
| eta_computation m : elementary (TLamC (atC m)) m
| eta_product v k : elementary (RecProd v (split_k k)) (vsubst1 k v).

(* Constructor types matter for eta: the two independently typed endpoints
   enforce the arrow or quantifier type selected by that eta redex. *)
Inductive equation : list vty -> cty -> cm -> cm -> Prop :=
| reflexivity_rule Γ B m : FPL ∣ [] ∣ Γ ⊢c m : B -> equation Γ B m m
| symmetry_rule Γ B m n : equation Γ B m n -> equation Γ B n m
| transitivity_rule Γ B m n k :
    equation Γ B m n -> equation Γ B n k -> equation Γ B m k
| context_rule Γ B m n C Δ D :
    equation Γ B m n -> FPL ∣ Γ ⊢ B ⇝c C : Δ ⊢ D ->
    equation Δ D (cplug C m) (cplug C n)
| equation_rule Γ B m n :
    FPL ∣ [] ∣ Γ ⊢c m : B -> FPL ∣ [] ∣ Γ ⊢c n : B ->
    elementary m n -> equation Γ B m n
| thunk_eta_rule Γ B D v k :
    FPL ∣ [] ∣ Γ ⊢v v : TU B -> FPL ∣ [] ∣ TU B::Γ ⊢c k : D ->
    equation Γ D (vsubst1 k (VThunk (Force v))) (vsubst1 k v).

Lemma comp_skip ζ v m : comp (push ζ v) (wk m) = comp ζ m.
Proof. unfold comp,push. cbn. rewrite renSubst_cm. apply ext_cm;reflexivity. Qed.
Lemma comp_atArg ζ v m : comp (push ζ v) (atArg m) = App (comp ζ m) v.
Proof. change (App (comp (push ζ v) (wk m)) v = App (comp ζ m) v). rewrite comp_skip;reflexivity. Qed.
Lemma comp_atV ζ A m : comp (typeV ζ A) (atV m) = TAppV (comp ζ m) A.
Proof. change (comp (enter false ζ A 0) (elimV false false m) = TAppV (comp ζ m) A). apply eliminated. Qed.

Lemma observe_eta_arg ζ A m v :
 pure_steps (App (comp ζ (Lam A (atArg m))) v) (App (comp ζ m) v).
Proof.
 econstructor;[intros;apply S_Beta|].
 change (pure_steps (vsubst1 (subst_cm (up_vl_vty (tv ζ)) (up_vl_cty (WrapperSubst.tc ζ))
  (up_vl_vl (WrapperSubst.val ζ)) (atArg m)) v) (App (comp ζ m) v)).
 rewrite sub_vl1. change (pure_steps (comp (push ζ v) (atArg m)) (App (comp ζ m) v)).
 rewrite comp_atArg;constructor.
Qed.
Lemma observe_eta_value ζ m A :
 pure_steps (TAppV (comp ζ (TLamV (atV m))) A) (TAppV (comp ζ m) A).
Proof. rewrite -(comp_atV ζ A m);apply step_plain_abs. Qed.
Lemma observe_eta_computation ζ m A :
 pure_steps (TAppC (comp ζ (TLamC (atC m))) A) (TAppC (comp ζ m) A).
Proof.
 econstructor;[intros;apply S_BetaC|].
 change (pure_steps (tsubstC (subst_cm (up_cty_vty (tv ζ)) (up_cty_cty (WrapperSubst.tc ζ))
 (up_cty_vl (WrapperSubst.val ζ)) (atC m)) A) (TAppC (comp ζ m) A)).
 rewrite sub_tyC. change (pure_steps (comp (typeC ζ A) (atC m)) (TAppC (comp ζ m) A)).
 rewrite comp_instC;constructor.
Qed.

Lemma beta_known_pair ζ v k a b : value ζ v=VPair a b ->
 pure_steps (comp ζ (RecProd v (split_k k))) (comp ζ (vsubst1 k v)).
Proof.
 intro Hv. rewrite comp_recprod Hv. econstructor;[intros;apply S_RecProd|].
 rewrite sub_vl2 comp_sub1 Hv. unfold split_k,comp,push. cbn [tv WrapperSubst.tc WrapperSubst.val].
 rewrite substSubst_cm. replace (subst_cm _ _ _ k) with (subst_cm (tv ζ) (WrapperSubst.tc ζ)
 (scons (VPair a b) (WrapperSubst.val ζ)) k) at 1;[constructor|].
 apply ext_cm;intros [|i];reflexivity.
Qed.

Section validity.
Context `{fplG Σ}.
Lemma garbage_left Γ B A m n :
 qC true Γ m n B ⊢ qC true Γ (New A (wk m)) n B.
Proof.
 iIntros "#H !>" (δ ζ ξ) "#G". iApply TT_new_left. iIntros "!>" (j).
 rewrite sub_vl1. pose proof (comp_skip ζ (VName j) m) as E. unfold comp,push in E. cbn [tv WrapperSubst.tc WrapperSubst.val] in E. rewrite E. iApply ("H" with "G").
Qed.
Lemma garbage_right Γ B A m n :
 qC true Γ m n B ⊢ qC true Γ m (New A (wk n)) B.
Proof.
 iIntros "#H !>" (δ ζ ξ) "#G". iApply TT_new_right. iIntros "!>" (j).
 rewrite sub_vl1. pose proof (comp_skip ξ (VName j) n) as E. unfold comp,push in E. cbn [tv WrapperSubst.tc WrapperSubst.val] in E. rewrite E. iApply ("H" with "G").
Qed.

Lemma eta_arg_left Γ A B m n :
 qC true Γ m n (TArr A B) ⊢ qC true Γ (Lam A (atArg m)) n (TArr A B).
Proof.
 iIntros "#H !>" (δ ζ ξ) "#G". iPoseProof ("H" with "G") as "Q".
 rewrite !tC_arr. iIntros "!>" (v w) "#R".
 iApply (TT_expand _ _ _ _ _ (observe_eta_arg ζ A m v) (PS_refl _)).
 iApply ("Q" with "R").
Qed.
Lemma eta_arg_right Γ A B m n :
 qC true Γ m n (TArr A B) ⊢ qC true Γ m (Lam A (atArg n)) (TArr A B).
Proof.
 iIntros "#H !>" (δ ζ ξ) "#G". iPoseProof ("H" with "G") as "Q".
 rewrite !tC_arr. iIntros "!>" (v w) "#R".
 iApply (TT_expand _ _ _ _ _ (PS_refl _) (observe_eta_arg ξ A n w)).
 iApply ("Q" with "R").
Qed.

Lemma eta_value_left Γ B m n :
 qC true Γ m n (TAllV B) ⊢ qC true Γ (TLamV (atV m)) n (TAllV B).
Proof.
 iIntros "#H !>" (δ ζ ξ) "#G". iPoseProof ("H" with "G") as "Q".
 rewrite !tC_allV_raw. iIntros "!>" (A A' R).
 iApply (TT_expand _ _ _ _ _ (observe_eta_value ζ m A) (PS_refl _)).
 iApply "Q".
Qed.
Lemma eta_value_right Γ B m n :
 qC true Γ m n (TAllV B) ⊢ qC true Γ m (TLamV (atV n)) (TAllV B).
Proof.
 iIntros "#H !>" (δ ζ ξ) "#G". iPoseProof ("H" with "G") as "Q".
 rewrite !tC_allV_raw. iIntros "!>" (A A' R).
 iApply (TT_expand _ _ _ _ _ (PS_refl _) (observe_eta_value ξ n A')).
 iApply "Q".
Qed.
Lemma eta_computation_left Γ B m n :
 qC true Γ m n (TAllC B) ⊢ qC true Γ (TLamC (atC m)) n (TAllC B).
Proof.
 iIntros "#H !>" (δ ζ ξ) "#G". iPoseProof ("H" with "G") as "Q".
 rewrite !tC_allC. iIntros "!>" (A A' R).
 iApply (TT_expand _ _ _ _ _ (observe_eta_computation ζ m A) (PS_refl _)).
 iApply "Q".
Qed.
Lemma eta_computation_right Γ B m n :
 qC true Γ m n (TAllC B) ⊢ qC true Γ m (TLamC (atC n)) (TAllC B).
Proof.
 iIntros "#H !>" (δ ζ ξ) "#G". iPoseProof ("H" with "G") as "Q".
 rewrite !tC_allC. iIntros "!>" (A A' R).
 iApply (TT_expand _ _ _ _ _ (PS_refl _) (observe_eta_computation ξ n A')).
 iApply "Q".
Qed.
Lemma eta_product_left Γ A D B v k n : FPL ∣ [] ∣ Γ ⊢v v : TProd A D ->
 qC true Γ (vsubst1 k v) n B ⊢ qC true Γ (RecProd v (split_k k)) n B.
Proof.
 intros HT. iIntros "#H !>" (δ ζ ξ) "#G".
 iDestruct (ttfund_v _ _ _ HT $! δ ζ ξ with "G") as (a b c d E) "[_ _]".
 injection E as E1 E2. iApply (TT_expand _ _ _ _ _ (beta_known_pair _ _ _ _ _ E1) (PS_refl _)).
 iApply ("H" with "G").
Qed.
Lemma eta_product_right Γ A D B v k m : FPL ∣ [] ∣ Γ ⊢v v : TProd A D ->
 qC true Γ m (vsubst1 k v) B ⊢ qC true Γ m (RecProd v (split_k k)) B.
Proof.
 intros HT. iIntros "#H !>" (δ ζ ξ) "#G".
 iDestruct (ttfund_v _ _ _ HT $! δ ζ ξ with "G") as (a b c d E) "[_ _]".
 injection E as E1 E2. iApply (TT_expand _ _ _ _ _ (PS_refl _) (beta_known_pair _ _ _ _ _ E2)).
 iApply ("H" with "G").
Qed.
Lemma eta_thunk_test Γ B D v k :
 FPL ∣ [] ∣ Γ ⊢v v : TU B -> FPL ∣ [] ∣ TU B::Γ ⊢c k : D ->
 (⊢ qC true Γ (vsubst1 k (VThunk (Force v))) (vsubst1 k v) D) /\
 (⊢ qC true Γ (vsubst1 k v) (vsubst1 k (VThunk (Force v))) D).
Proof.
 intros HV HK. split;iIntros "!>" (δ ζ ξ) "#G";rewrite !comp_sub1;
 iApply (ttfund_c _ _ _ HK $! δ _ _);iApply (present_G_cons with "G []");
 iDestruct (ttfund_v _ _ _ HV $! δ ζ ξ with "G") as (m n Eq) "[_ #R]" ||
 iDestruct (ttfund_v _ _ _ HV $! δ ζ ξ with "G") as (m n Eq) "#R".
 all:injection Eq as Ev Ew;
 change (value ζ (VThunk (Force v))) with (VThunk (Force (value ζ v)));
 change (value ξ (VThunk (Force v))) with (VThunk (Force (value ξ v)));
 rewrite Ev Ew.
 - iExists _,_. iSplit;[done|]. iApply (TT_expand _ _ _ _ _ (pure_force _) (PS_refl _)). done.
 - iExists _,_. iSplit;[done|]. iApply (TT_expand _ _ _ _ _ (PS_refl _) (pure_force _)). done.
Qed.
Lemma pure_left Γ B m n k : pure_steps k m ->
 qC true Γ m n B ⊢ qC true Γ k n B.
Proof.
 intro Hred. iIntros "#Q !>" (δ ζ ξ) "#G".
 iApply (TT_expand _ _ _ _ _ (pure_subst _ _ _ _ _ Hred) (PS_refl _)).
 iApply ("Q" with "G").
Qed.
Lemma pure_right Γ B m n k : pure_steps k n ->
 qC true Γ m n B ⊢ qC true Γ m k B.
Proof.
 intro Hred. iIntros "#Q !>" (δ ζ ξ) "#G".
 iApply (TT_expand _ _ _ _ _ (PS_refl _) (pure_subst _ _ _ _ _ Hred)).
 iApply ("Q" with "G").
Qed.
End validity.

Theorem sound Γ B m n : equation Γ B m n -> ctx_equiv FPL Γ m n B.
Proof.
 induction 1 as [Γ B m HT|Γ B m n E IH|Γ B m n k E1 IH1 E2 IH2|Γ B m n C Δ D E IH CT|Γ B m n HL HR Step|Γ B D v k Hv Hk].
 - apply ctx_equiv_refl,HT.
 - apply ctx_equiv_sym,IH.
 - eapply ctx_equiv_trans;eassumption.
 - eapply ctx_equiv_cong;eassumption.
 - destruct Step as [m n H|A m|A m|m|m|v k].
   + apply native_sound;try assumption;intros;[iApply (pure_left _ _ _ _ _ H)|iApply (pure_right _ _ _ _ _ H)];iApply (ttfund_c _ _ _ HR).
   + apply native_sound;try assumption;intros;[iApply garbage_left|iApply garbage_right];iApply (ttfund_c _ _ _ HR).
   + inversion HL;subst. apply native_sound;try assumption;intros;[iApply eta_arg_left|iApply eta_arg_right];iApply (ttfund_c _ _ _ HR).
   + inversion HL;subst. apply native_sound;try assumption;intros;[iApply eta_value_left|iApply eta_value_right];iApply (ttfund_c _ _ _ HR).
   + inversion HL;subst. apply native_sound;try assumption;intros;[iApply eta_computation_left|iApply eta_computation_right];iApply (ttfund_c _ _ _ HR).
   + inversion HL;subst. apply native_sound;try assumption;intros;
     [iApply (eta_product_left _ _ _ _ _ _ _ ltac:(eassumption)) |
      iApply (eta_product_right _ _ _ _ _ _ _ ltac:(eassumption))];iApply (ttfund_c _ _ _ HR).
 - apply native_sound.
   + eapply typed_vsubst1;[exact Hk|apply T_Thunk,T_Force,Hv].
   + eapply typed_vsubst1;eassumption.
   + intros;apply (proj1 (eta_thunk_test _ _ _ _ _ Hv Hk)).
   + intros;apply (proj2 (eta_thunk_test _ _ _ _ _ Hv Hk)).
Qed.
Print Assumptions sound.
