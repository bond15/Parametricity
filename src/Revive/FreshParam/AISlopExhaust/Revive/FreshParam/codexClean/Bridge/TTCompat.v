(* Compatibility of the stack relation. The ordinary negative constructs
   have the same proof on both sides of the translation. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.codexClean.Bridge Require Export TTSubst.
From Revive.FreshParam.codexClean.Bridge Require Import Boundary WrapperSubst TTExists.
From Revive.FreshParam Require Import Derived FPLSubst.

Section compat.
Context `{fplG Σ}.
Definition present_G d Γ δ γ γ' : iProp Σ :=
  □ ∀ x A, ⌜nth_error Γ x = Some A⌝ → presentV d A δ (γ x,γ' x).
Definition present_qV d Γ V W A : iProp Σ :=
  □ ∀ δ ζ ξ, present_G d Γ δ (val ζ) (val ξ) -∗ presentV d A δ (value ζ V,value ξ W).
Definition present_qC d Γ M N B : iProp Σ :=
  □ ∀ δ ζ ξ, present_G d Γ δ (val ζ) (val ξ) -∗ presentC d B δ (comp ζ M) (comp ξ N).
Global Instance present_G_persist d Γ δ γ γ' : Persistent (present_G d Γ δ γ γ').
Proof. apply _. Qed.

Lemma present_G_cons d Γ δ γ γ' A v w :
  present_G d Γ δ γ γ' -∗ presentV d A δ (v,w) -∗ present_G d (A :: Γ) δ (scons v γ) (scons w γ').
Proof.
  iIntros "#present_G #H !>" ([|i] B Hi); cbn in Hi; [injection Hi as <-; done|iApply "present_G"; done].
Qed.
Lemma present_G_shiftV d Γ δ γ γ' R :
  present_G d Γ δ γ γ' -∗ present_G d (shiftV Γ) (kconsV R δ) γ γ'.
Proof.
  iIntros "#present_G !>" (x A' Hx). unfold shiftV in Hx. rewrite nth_error_map in Hx.
  destruct (nth_error Γ x) as [A|] eqn:Hx'; [|discriminate]. injection Hx as <-.
  rewrite present_kshift_V. iApply "present_G"; done.
Qed.
Lemma present_G_shiftC d Γ δ γ γ' R :
  present_G d Γ δ γ γ' -∗ present_G d (shiftC Γ) (kconsC R δ) γ γ'.
Proof.
  iIntros "#present_G !>" (x A' Hx). unfold shiftC in Hx. rewrite nth_error_map in Hx.
  destruct (nth_error Γ x) as [A|] eqn:Hx'; [|discriminate]. injection Hx as <-.
  rewrite present_kshiftc_V. iApply "present_G"; done.
Qed.

Lemma present_q_var d Γ x A :
  nth_error Γ x = Some A → ⊢ present_qV d Γ (var_vl x) (var_vl x) A.
Proof. intros Hx. iIntros "!>" (δ ζ ξ) "#present_G". iApply "present_G"; done. Qed.
Lemma present_q_true d Γ : ⊢ present_qV d Γ VTru VTru TBool.
Proof. iIntros "!>" (δ ζ ξ) "#present_G". cbn. iPureIntro. auto. Qed.
Lemma present_q_false d Γ : ⊢ present_qV d Γ VFls VFls TBool.
Proof. iIntros "!>" (δ ζ ξ) "#present_G". cbn. iPureIntro. auto. Qed.
Lemma present_q_pair d Γ A B V W X Y :
  present_qV d Γ V W A -∗ present_qV d Γ X Y B -∗ present_qV d Γ (VPair V X) (VPair W Y) (TProd A B).
Proof.
  iIntros "#H #H' !>" (δ ζ ξ) "#present_G". iExists _,_,_,_. iSplit; [done|].
  iSplit; [iApply ("H" with "present_G")|iApply ("H'" with "present_G")].
Qed.
Lemma present_q_thunk d Γ M N B :
  present_qC d Γ M N B -∗ present_qV d Γ (VThunk M) (VThunk N) (TU B).
Proof. iIntros "#H !>" (δ ζ ξ) "#present_G". iExists _,_. iSplit; [done|iApply ("H" with "present_G")]. Qed.
Lemma present_q_force d Γ V W B :
  present_qV d Γ V W (TU B) -∗ present_qC d Γ (Force V) (Force W) B.
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". iDestruct ("H" with "present_G") as (M N Eq) "#H'".
  injection Eq as HV HW. change (comp ζ (Force V)) with (Force (value ζ V)).
  change (comp ξ (Force W)) with (Force (value ξ W)). rewrite HV HW.
  iApply (TT_expand _ _ _ M N); [econstructor; [intros; constructor|constructor]..|done].
Qed.
Lemma present_q_lam d Γ A B A1 A2 M N :
  present_qC d (A :: Γ) M N B -∗ present_qC d Γ (Lam A1 M) (Lam A2 N) (TArr A B).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". rewrite present_arr. iIntros "!>" (v w) "#Hv".
  iApply TT_expand; [econstructor; [intros; apply S_Beta|constructor]..|].
  rewrite !sub_vl1. iApply ("H" $! δ (push ζ v) (push ξ w)).
  iApply (present_G_cons with "present_G Hv").
Qed.
Lemma present_q_app d Γ A B M N V W :
  present_qC d Γ M N (TArr A B) -∗ present_qV d Γ V W A -∗ present_qC d Γ (App M V) (App N W) B.
Proof.
  iIntros "#H #Hv !>" (δ ζ ξ) "#present_G". iPoseProof ("H" with "present_G") as "Hf".
  iEval (rewrite present_arr) in "Hf". iApply "Hf". iApply ("Hv" with "present_G").
Qed.

Lemma present_q_tlamC d Γ B M N : present_qC d (shiftC Γ) M N B -∗ present_qC d Γ (TLamC M) (TLamC N) (TAllC B).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". rewrite present_allC. iIntros "!>" (A A' R).
  iApply TT_expand; [econstructor; [intros; apply S_BetaC|constructor]..|].
  rewrite !sub_tyC. iApply ("H" $! _ (typeC ζ A) (typeC ξ A')). iApply (present_G_shiftC with "present_G").
Qed.
Lemma present_q_tappC d Γ B M N A1 A2 A :
  present_qC d Γ M N (TAllC B) -∗ present_qC d Γ (TAppC M A1) (TAppC N A2) (cinst B A).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". iPoseProof ("H" with "present_G") as "Hf".
  iEval (rewrite present_allC) in "Hf". rewrite /presentC (TT_proper _ _ _ _ (present_kcinst d B A δ)).
  iApply "Hf".
Qed.

Lemma present_q_tlamV Γ B M N : present_qC true (shiftV Γ) M N B -∗ present_qC true Γ (TLamV M) (TLamV N) (TAllV B).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". rewrite present_tC_allV_raw. iIntros "!>" (A A' R).
  iApply TT_expand; [econstructor; [intros; apply S_BetaV|constructor]..|].
  rewrite !sub_tyV. iApply ("H" $! _ (typeV ζ A) (typeV ξ A')). iApply (present_G_shiftV with "present_G").
Qed.
Lemma present_q_tappV Γ B M N A1 A2 A :
  present_qC true Γ M N (TAllV B) -∗ present_qC true Γ (TAppV M A1) (TAppV N A2) (vinst B A).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". iPoseProof ("H" with "present_G") as "Hf".
  iEval (rewrite present_tC_allV_raw) in "Hf". rewrite /presentC (TT_proper _ _ _ _ (present_kvinst true B A δ)).
  iApply "Hf".
Qed.

Lemma present_q_recB d Γ V W M M' N N' B :
  present_qV d Γ V W TBool -∗ present_qC d Γ M M' B -∗ present_qC d Γ N N' B -∗
  present_qC d Γ (RecB V M N) (RecB W M' N') B.
Proof.
  iIntros "#Hv #Hm #Hn !>" (δ ζ ξ) "#present_G". iDestruct ("Hv" with "present_G") as %[[Hl Hr]|[Hl Hr]]; cbn [fst snd] in Hl, Hr;
    change (comp ζ (RecB V M N)) with (RecB (value ζ V) (comp ζ M) (comp ζ N));
    change (comp ξ (RecB W M' N')) with (RecB (value ξ W) (comp ξ M') (comp ξ N')); rewrite Hl Hr.
  - iApply (TT_expand _ _ _ (comp ζ M) (comp ξ M')); [econstructor; [intros; apply S_RecTrue|constructor]..|iApply ("Hm" with "present_G")].
  - iApply (TT_expand _ _ _ (comp ζ N) (comp ξ N')); [econstructor; [intros; apply S_RecFalse|constructor]..|iApply ("Hn" with "present_G")].
Qed.
Lemma comp_recprod ζ V M : comp ζ (RecProd V M) =
  RecProd (value ζ V) (subst_cm (up_vl_vty (up_vl_vty (tv ζ))) (up_vl_cty (up_vl_cty (tc ζ)))
                               (up_vl_vl (up_vl_vl (val ζ))) M).
Proof. reflexivity. Qed.
Lemma present_q_recPair d Γ V W M N A B C :
  present_qV d Γ V W (TProd A B) -∗ present_qC d (B :: A :: Γ) M N C -∗ present_qC d Γ (RecProd V M) (RecProd W N) C.
Proof.
  iIntros "#Hv #H !>" (δ ζ ξ) "#present_G". iDestruct ("Hv" with "present_G") as (a b a' b' Eq) "[#Ha #Hb]".
  injection Eq as Hl Hr. rewrite !comp_recprod Hl Hr.
  iApply TT_expand; [econstructor; [intros; apply S_RecProd|constructor]..|].
  rewrite !sub_vl2. iApply ("H" $! _ (push (push ζ a) b) (push (push ξ a') b')).
  iApply (present_G_cons with "[] Hb"). iApply (present_G_cons with "present_G Ha").
Qed.
Lemma present_q_halt d Γ V W : present_qV d Γ V W TBool -∗ present_qC d Γ (Halt V) (Halt W) TObs.
Proof.
  iIntros "#Hv !>" (δ ζ ξ) "#present_G". iIntros "!>" (s t) "%Eq". injection Eq as -> ->.
  iDestruct ("Hv" with "present_G") as %[[Hl Hr]|[Hl Hr]]; cbn [fst snd] in Hl, Hr;
    change (comp ζ (Halt V)) with (Halt (value ζ V)); change (comp ξ (Halt W)) with (Halt (value ξ W)); rewrite Hl Hr;
    iApply (OE_term (TVHalt _) (TVHalt _)); right; eexists; eauto.
Qed.
Lemma run_err s : pure_steps (run s Err) Err.
Proof.
  induction s; [constructor|]. cbn. eapply pure_comp; [apply run_pure|apply IHs].
  destruct a; cbn; apply (PS_cons _ Err Err); solve [intros; constructor | constructor].
Qed.
Lemma present_q_err d Γ B : ⊢ present_qC d Γ Err Err B.
Proof.
  iIntros "!>" (δ ζ ξ) "#present_G". iIntros "!>" (s t) "_".
  iApply (OE_expand _ _ _ _ (run_err s) (run_err t)). iApply OE_err.
Qed.

Lemma present_q_fix d Γ B1 B2 M N B :
  present_qC d (TU B :: Γ) M N B -∗ present_qC d Γ (Fix B1 M) (Fix B2 N) B.
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". iLöb as "IH". iIntros "!>" (s t) "#Ht".
  iApply OE_expand_step; [intros; apply run_step, S_Fix|]. iNext.
  iApply OE_steps_r; [intros; apply step1, run_step, S_Fix|].
  rewrite !sub_vl1. iApply ("H" $! δ (push ζ (VThunk (comp ζ (Fix B1 M))))
                                   (push ξ (VThunk (comp ξ (Fix B2 N)))) with "[] Ht").
  iApply (present_G_cons with "present_G []"). iExists _,_. iSplit; [done|done].
Qed.

Lemma present_q_inj Γ s s' V V' A :
  present_qV true Γ s s' (TCase A) -∗ present_qV true Γ V V' A -∗ present_qV true Γ (VInj s V) (VInj s' V') TOSum.
Proof.
  iIntros "#Hs #Hv !>" (δ ζ ξ) "#present_G".
  iDestruct ("Hs" with "present_G") as (n m Eq) "#Hnm". injection Eq as Hl Hr.
  iExists n,m,(presentV true A δ),(value ζ V),(value ξ V'). iSplit.
  { iPureIntro. change ((VInj (value ζ s) (value ζ V),VInj (value ξ s') (value ξ V')) = (VInj (VName n) (value ζ V),VInj (VName m) (value ξ V'))). by rewrite Hl Hr. }
  iFrame "Hnm". iNext. iModIntro. iApply ("Hv" with "present_G").
Qed.

Lemma present_q_new Γ A1 A2 A M N B :
  present_qC true (TCase A :: Γ) M N B -∗ present_qC true Γ (New A1 M) (New A2 N) B.
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". iApply (TT_new _ (presentV true A δ)). iIntros "!>" (n m) "#Hnm".
  rewrite !sub_vl1. iApply ("H" $! δ (push ζ (VName n)) (push ξ (VName m))).
  iApply (present_G_cons with "present_G []"). iExists n,m. iFrame "Hnm". done.
Qed.

Lemma present_q_recOSum Γ s s' V V' M M' N N' A B :
  present_qV true Γ s s' (TCase A) -∗ present_qV true Γ V V' TOSum -∗ present_qC true (A :: Γ) M M' B -∗ present_qC true Γ N N' B -∗
  present_qC true Γ (RecOSum s V M N) (RecOSum s' V' M' N') B.
Proof.
  iIntros "#Hs #HV #HM #HN !>" (δ ζ ξ) "#present_G". iIntros "!>" (k k') "#Ht".
  iDestruct ("Hs" with "present_G") as (n m Eq) "#Hn". injection Eq as Hsl Hsr.
  iDestruct ("HV" with "present_G") as (n' m' R v v' Eq) "[#Hn' #HR]". injection Eq as Hvl Hvr.
  iDestruct "Hn" as (g1) "(#B1 & #P1 & #S1)". iDestruct "Hn'" as (g2) "(#B2 & #P2 & #S2)".
  iDestruct (gset_bij_own_elem_agree with "B1 B2") as %Hagree.
  rewrite /comp /=. unfold value in Hsl,Hsr,Hvl,Hvr. rewrite Hsl Hsr Hvl Hvr.
  destruct (decide (n = n')) as [<-|Hne].
  - assert (m = m') as <- by (apply Hagree; reflexivity).
    iDestruct (ghost_map_elem_agree with "P1 P2") as %<-.
    iDestruct (saved_pred_agree _ _ _ (presentV true A δ) R (v,v') with "S1 S2") as "#Heq".
    iApply OE_expand_step; [intros; apply run_step, S_Match|]. iNext.
    iApply OE_steps_r; [intros; apply step1,run_step,S_Match|]. rewrite !sub_vl1.
    iApply ("HM" $! _ (push ζ v) (push ξ v') with "[] Ht").
    iApply (present_G_cons with "present_G []"). iRewrite "Heq". done.
  - assert (m ≠ m') as Hmne by (intros Eq; apply Hne,Hagree,Eq).
    iApply OE_expand_step; [intros; apply run_step, S_NoMatch,Hne|]. iNext.
    iApply OE_steps_r; [intros; apply step1,run_step,S_NoMatch,Hmne|].
    iApply ("HN" with "present_G Ht").
Qed.

(* The PL abstraction ignores its public case argument; PL application
   generates a private case with the caller's chosen relation. *)
Lemma present_q_tr_tlamV Γ B M N :
  present_qC false (shiftV Γ) M N B -∗
  present_qC false Γ (TLamV (Lam (TCase (var_vty 0)) (ren_cm id id unscoped.shift M)))
             (TLamV (Lam (TCase (var_vty 0)) (ren_cm id id unscoped.shift N))) (TAllV B).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". rewrite present_tC_allV_fresh. iIntros "!>" (A A' n m R).
  iApply TT_expand;
    [econstructor; [intros; apply S_App, S_BetaV|]; rewrite tsubstV_lam;
      econstructor; [intros; apply S_Beta|constructor]..|].
  rewrite !subst_under_lamV.
  assert (∀ e v X, comp (push e v) (ren_cm id id unscoped.shift X) = comp e X) as Hdrop.
  { intros. unfold comp,push. cbn [tv tc val]. rewrite renSubst_cm. apply ext_cm; reflexivity. }
  rewrite !Hdrop. iApply ("H" $! _ (typeV ζ A) (typeV ξ A')). iApply (present_G_shiftV with "present_G").
Qed.
Lemma present_q_tr_tappV Γ B M N A :
  present_qC false Γ M N (TAllV B) -∗ present_qC false Γ (fresh_app M (trV A)) (fresh_app N (trV A)) (vinst B A).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". iPoseProof ("H" with "present_G") as "Hf". iEval (rewrite present_tC_allV_fresh) in "Hf".
  rewrite /presentC (TT_proper _ _ _ _ (present_kvinst false B A δ)). unfold comp. rewrite !subst_fresh_app.
  iApply (TT_new _ (presentV false A δ)). iIntros "!>" (n m) "#Hnm". rewrite !fresh_step.
  iApply "Hf".
Qed.

(* ---------- ∃ ---------- *)

Lemma step_force M : pure_steps (Force (VThunk M)) M.
Proof. econstructor; [intros; apply S_Force|constructor]. Qed.
Lemma step_beta A M v : pure_steps (App (Lam A M) v) (vsubst1 M v).
Proof. econstructor; [intros; apply S_Beta|constructor]. Qed.

Lemma unpack_comp ζ M W v :
  unpack_subst (subst_cm (up_vl_vty (up_vty_vty (WrapperSubst.tv ζ))) (up_vl_cty (up_vty_cty (WrapperSubst.tc ζ)))
                         (up_vl_vl (up_vty_vl (WrapperSubst.val ζ))) M) W v = comp (push (typeV ζ W) v) M.
Proof.
  unfold unpack_subst, comp, push, typeV. cbn [WrapperSubst.tv WrapperSubst.tc WrapperSubst.val].
  rewrite substSubst_cm. apply ext_cm.
  - intros [|n]; unfold funcomp, up_vl_vty, up_vty_vty; cbn; [reflexivity|]. timeout 30 (asimpl; reflexivity).
  - intros n. unfold funcomp, up_vl_cty, up_vty_cty. cbn. timeout 30 (asimpl; reflexivity).
  - intros [|n]; unfold funcomp, up_vl_vl, up_vty_vl; cbn; [reflexivity|]. timeout 30 (asimpl; reflexivity).
Qed.

Lemma comp_ret_shift ζ u T V :
  comp (push ζ u) (ret T (ren_vl id id unscoped.shift V)) = ret (subst_vty (WrapperSubst.tv ζ) (WrapperSubst.tc ζ) T) (value ζ V).
Proof.
  unfold comp, push, ret, value. cbn [WrapperSubst.tv WrapperSubst.tc WrapperSubst.val]. cbn. f_equal. f_equal.
  - do 2 f_equal. rewrite renSubst_vty substRen_vty. apply ext_vty; intros; reflexivity.
  - f_equal. timeout 30 (asimpl; reflexivity).
Qed.

Lemma comp_upSS ζ a b x M :
  comp (push (push (push ζ a) b) x) (ren_cm id id (up_ren (fun n => S (S n))) M) = comp (push ζ x) M.
Proof.
  unfold comp, push. cbn [WrapperSubst.tv WrapperSubst.tc WrapperSubst.val]. rewrite renSubst_cm.
  apply ext_cm; [intros; reflexivity | intros; reflexivity | intros [|n]; reflexivity].
Qed.

Lemma present_q_pack Γ A A' V W :
  present_qV true Γ V W (einst A A') -∗ present_qV true Γ (VPack A A' V) (VPack A A' W) (TEx A).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". cbn [presentV].
  iExists (presentV true A' δ), _, _, _, _, _, _. iSplit; [done|]. iLeft. iSplit; [done|].
  rewrite -present_keinst. iApply ("H" with "present_G").
Qed.

Lemma present_q_unpack Γ V W M N A A1 A2 B B1 B2 :
  present_qV true Γ V W (TEx A) -∗ present_qC true (A :: shiftV Γ) M N (ren_cty unscoped.shift id B) -∗
  present_qC true Γ (Unpack A1 B1 V M) (Unpack A2 B2 W N) B.
Proof.
  iIntros "#HV #HM !>" (δ ζ ξ) "#present_G".
  iDestruct ("HV" with "present_G") as (R C1 C2 W1 W2 v w Eq) "[[_ #Hc]|[%Hne _]]"; [|done].
  injection Eq as E1 E2.
  change (comp ζ (Unpack A1 B1 V M)) with
    (Unpack (subst_vty (up_vty_vty (WrapperSubst.tv ζ)) (up_vty_cty (WrapperSubst.tc ζ)) A1)
            (subst_cty (WrapperSubst.tv ζ) (WrapperSubst.tc ζ) B1) (value ζ V)
            (subst_cm (up_vl_vty (up_vty_vty (WrapperSubst.tv ζ))) (up_vl_cty (up_vty_cty (WrapperSubst.tc ζ)))
                      (up_vl_vl (up_vty_vl (WrapperSubst.val ζ))) M)).
  change (comp ξ (Unpack A2 B2 W N)) with
    (Unpack (subst_vty (up_vty_vty (WrapperSubst.tv ξ)) (up_vty_cty (WrapperSubst.tc ξ)) A2)
            (subst_cty (WrapperSubst.tv ξ) (WrapperSubst.tc ξ) B2) (value ξ W)
            (subst_cm (up_vl_vty (up_vty_vty (WrapperSubst.tv ξ))) (up_vl_cty (up_vty_cty (WrapperSubst.tc ξ)))
                      (up_vl_vl (up_vty_vl (WrapperSubst.val ξ))) N)).
  rewrite E1 E2.
  iApply (TT_expand _ _ _ (comp (push (typeV ζ W1) v) M) (comp (push (typeV ξ W2) w) N));
    [econstructor; [intros; apply S_Unpack|]; rewrite unpack_comp; constructor ..|].
  rewrite /presentC. iApply (TT_proper _ _ _ _ (λ p, present_kshift_C _ _ R δ p)).
  iApply ("HM" $! (kconsV R δ) (push (typeV ζ W1) v) (push (typeV ξ W2) w)).
  iApply (present_G_cons with "[] Hc"). iApply (present_G_shiftV with "present_G").
Qed.

(* the translated package satisfies the protected continuation law: run, ret, continue *)
Lemma present_q_tr_pack Γ A A' V :
  present_qV false Γ (trv V) (trv V) (einst A A') -∗
  present_qV false Γ (trv (VPack A A' V)) (trv (VPack A A' V)) (TEx A).
Proof.
  set (L := Lam (TCase (trV A')) (ret (einst (trV A) (trV A')) (ren_vl id id unscoped.shift (trv V)))).
  iIntros "#H !>" (δ ζ ξ) "#present_G". cbn [trv presentV].
  iExists (presentV false A' δ), _, _, _, _, (value ζ (VThunk L)), (value ξ (VThunk L)).
  iSplit; [done|]. iRight. iSplit; [done|].
  iIntros "!>" (n m Y Y2 K T T2 M M2) "#Hk". iIntros "!>" (s t) "#HK". cbn [left_tagged right_tagged negb].
  set (Lz := Lam (subst_vty (WrapperSubst.tv ζ) (WrapperSubst.tc ζ) (TCase (trV A')))
                 (subst_cm (up_vl_vty (WrapperSubst.tv ζ)) (up_vl_cty (WrapperSubst.tc ζ)) (up_vl_vl (WrapperSubst.val ζ))
                    (ret (einst (trV A) (trV A')) (ren_vl id id unscoped.shift (trv V))))).
  set (Lx := Lam (subst_vty (WrapperSubst.tv ξ) (WrapperSubst.tc ξ) (TCase (trV A')))
                 (subst_cm (up_vl_vty (WrapperSubst.tv ξ)) (up_vl_cty (WrapperSubst.tc ξ)) (up_vl_vl (WrapperSubst.val ξ))
                    (ret (einst (trV A) (trV A')) (ren_vl id id unscoped.shift (trv V))))).
  change (OE (run s (run_contents true (value ζ (VThunk L)) n Y T M)) (run t (run_contents true (value ξ (VThunk L)) m Y2 T2 M2)))
    with (OE (run (AppCtx (VName n) :: TAppCCtx Y :: AppCtx (VThunk (Lam T M)) :: s) (Force (VThunk Lz)))
             (run (AppCtx (VName m) :: TAppCCtx Y2 :: AppCtx (VThunk (Lam T2 M2)) :: t) (Force (VThunk Lx)))).
  iApply (OE_expand _ _ _ _ (run_pure _ _ _ (step_force _)) (run_pure _ _ _ (step_force _))).
  change (OE (run (AppCtx (VName n) :: TAppCCtx Y :: AppCtx (VThunk (Lam T M)) :: s) Lz)
             (run (AppCtx (VName m) :: TAppCCtx Y2 :: AppCtx (VThunk (Lam T2 M2)) :: t) Lx))
    with (OE (run (TAppCCtx Y :: AppCtx (VThunk (Lam T M)) :: s) (App Lz (VName n)))
             (run (TAppCCtx Y2 :: AppCtx (VThunk (Lam T2 M2)) :: t) (App Lx (VName m)))).
  iApply (OE_expand _ _ _ _ (run_pure _ _ _ (step_beta _ _ _)) (run_pure _ _ _ (step_beta _ _ _))).
  rewrite !sub_vl1.
  change (subst_cm (WrapperSubst.tv ζ) (WrapperSubst.tc ζ) (scons (VName n) (WrapperSubst.val ζ)) ?X) with (comp (push ζ (VName n)) X).
  change (subst_cm (WrapperSubst.tv ξ) (WrapperSubst.tc ξ) (scons (VName m) (WrapperSubst.val ξ)) ?X) with (comp (push ξ (VName m)) X).
  rewrite !comp_ret_shift.
  iApply (OE_expand _ _ _ _ (ret_run _ _ _ _ _) (ret_run _ _ _ _ _)).
  change (OE (run s (App (Force (VThunk (Lam T M))) (value ζ (trv V)))) (run t (App (Force (VThunk (Lam T2 M2))) (value ξ (trv V)))))
    with (OE (run (AppCtx (value ζ (trv V)) :: s) (Force (VThunk (Lam T M))))
             (run (AppCtx (value ξ (trv V)) :: t) (Force (VThunk (Lam T2 M2))))).
  iApply (OE_expand _ _ _ _ (run_pure _ _ _ (step_force _)) (run_pure _ _ _ (step_force _))).
  change (OE (run (AppCtx (value ζ (trv V)) :: s) (Lam T M)) (run (AppCtx (value ξ (trv V)) :: t) (Lam T2 M2)))
    with (OE (run s (App (Lam T M) (value ζ (trv V)))) (run t (App (Lam T2 M2) (value ξ (trv V))))).
  iApply (OE_expand _ _ _ _ (run_pure _ _ _ (step_beta _ _ _)) (run_pure _ _ _ (step_beta _ _ _))).
  iPoseProof ("Hk" $! (value ζ (trv V)) (value ξ (trv V)) with "[]") as "Ht".
  { rewrite -present_keinst. iApply ("H" with "present_G"). }
  iApply "Ht". iExact "HK".
Qed.

(* the translated unpack allocates a case, binds, and continues with the body *)
Lemma present_q_tr_unpack Γ A0 B V M :
  present_qV false Γ (trv V) (trv V) (TEx A0) -∗
  present_qC false (A0 :: shiftV Γ) (trc M) (trc M) (ren_cty unscoped.shift id B) -∗
  present_qC false Γ (trc (Unpack A0 B V M)) (trc (Unpack A0 B V M)) B.
Proof.
  set (Body := bind (trV A0) (ren_cty unscoped.shift id (trC B)) (App (Force (var_vl 1)) (var_vl 0))
                    (ren_cm id id (up_ren (fun n => S (S n))) (trc M))).
  iIntros "#HV #HM !>" (δ ζ ξ) "#present_G".
  iDestruct ("HV" with "present_G") as (R C1 C2 W1 W2 v w Eq) "[[%Habs _]|[_ #Hc]]"; [discriminate|].
  injection Eq as E1 E2.
  iIntros "!>" (s t) "#Hst".
  change (comp ζ (trc (Unpack A0 B V M))) with
    (Unpack (subst_vty (up_vty_vty (WrapperSubst.tv ζ)) (up_vty_cty (WrapperSubst.tc ζ)) (exTy (trV A0)))
            (subst_cty (WrapperSubst.tv ζ) (WrapperSubst.tc ζ) (trC B)) (value ζ (trv V))
            (subst_cm (up_vl_vty (up_vty_vty (WrapperSubst.tv ζ))) (up_vl_cty (up_vty_cty (WrapperSubst.tc ζ)))
                      (up_vl_vl (up_vty_vl (WrapperSubst.val ζ))) (New (var_vty 0) Body))).
  change (comp ξ (trc (Unpack A0 B V M))) with
    (Unpack (subst_vty (up_vty_vty (WrapperSubst.tv ξ)) (up_vty_cty (WrapperSubst.tc ξ)) (exTy (trV A0)))
            (subst_cty (WrapperSubst.tv ξ) (WrapperSubst.tc ξ) (trC B)) (value ξ (trv V))
            (subst_cm (up_vl_vty (up_vty_vty (WrapperSubst.tv ξ))) (up_vl_cty (up_vty_cty (WrapperSubst.tc ξ)))
                      (up_vl_vl (up_vty_vl (WrapperSubst.val ξ))) (New (var_vty 0) Body))).
  rewrite E1 E2.
  iApply (OE_expand _ _ (run s (comp (push (typeV ζ W1) v) (New (var_vty 0) Body)))
                        (run t (comp (push (typeV ξ W2) w) (New (var_vty 0) Body))));
    [apply run_pure; econstructor; [intros; apply S_Unpack|]; rewrite unpack_comp; constructor ..|].
  change (comp (push (typeV ζ W1) v) (New (var_vty 0) Body)) with
    (New W1 (subst_cm (up_vl_vty (WrapperSubst.tv (push (typeV ζ W1) v))) (up_vl_cty (WrapperSubst.tc ζ))
                      (up_vl_vl (WrapperSubst.val (push (typeV ζ W1) v))) Body)).
  change (comp (push (typeV ξ W2) w) (New (var_vty 0) Body)) with
    (New W2 (subst_cm (up_vl_vty (WrapperSubst.tv (push (typeV ξ W2) w))) (up_vl_cty (WrapperSubst.tc ξ))
                      (up_vl_vl (WrapperSubst.val (push (typeV ξ W2) w))) Body)).
  iApply (OE_new_spine _ _ (λ _, True)%I). iIntros (n' m') "_". rewrite !sub_vl1.
  rewrite /Body /bind. cbn [subst_cm subst_vl WrapperSubst.tv WrapperSubst.tc WrapperSubst.val push typeV scons].
  match goal with |- context [OE (run s (App (TAppC (App (Force v) (VName n')) ?F1) (VThunk (Lam ?T1 ?B1))))
                                (run t (App (TAppC (App (Force w) (VName m')) ?F2) (VThunk (Lam ?T2 ?B2))))] =>
    iPoseProof ("Hc" $! n' m' F1 F2 (presentK false B δ) T1 T2 B1 B2 with "[]") as "#Ht" end.
  - iIntros "!>" (x y) "#Hxy". iIntros "!>" (s1 t1) "#HK1".
    rewrite !sub_vl1.
    change (subst_cm (scons W1 (WrapperSubst.tv ζ)) (WrapperSubst.tc ζ)
              (scons x (scons (VName n') (scons v (WrapperSubst.val ζ)))) ?X)
      with (comp (push (push (push (typeV ζ W1) v) (VName n')) x) X).
    change (subst_cm (scons W2 (WrapperSubst.tv ξ)) (WrapperSubst.tc ξ)
              (scons y (scons (VName m') (scons w (WrapperSubst.val ξ)))) ?X)
      with (comp (push (push (push (typeV ξ W2) w) (VName m')) y) X).
    rewrite !comp_upSS.
    iPoseProof ("HM" $! (kconsV R δ) (push (typeV ζ W1) x) (push (typeV ξ W2) y) with "[]") as "HM'".
    { iApply (present_G_cons with "[] Hxy"). iApply (present_G_shiftV with "present_G"). }
    iApply "HM'". rewrite present_kshift_C. iExact "HK1".
  - iApply "Ht". iModIntro. iExact "Hst".
Qed.

Ltac use_ih := match goal with IH : _ = _ → bi_emp_valid _ |- _ => iApply (IH eq_refl) end.

Theorem present_raw_fundamental :
  (∀ S Γ V A, FPL ∣ S ∣ Γ ⊢v V : A → S = [] → ⊢ present_qV true Γ V V A) ∧
  (∀ S Γ M B, FPL ∣ S ∣ Γ ⊢c M : B → S = [] → ⊢ present_qC true Γ M M B).
Proof.
  apply (typed_ind FPL); intros; subst.
  - iApply present_q_var; done.
  - iApply present_q_true.
  - iApply present_q_false.
  - iApply present_q_pair; use_ih.
  - iApply present_q_thunk; use_ih.
  - iApply present_q_inj; use_ih.
  - destruct n; discriminate.
  - iApply present_q_pack; use_ih.
  - iApply present_q_force; use_ih.
  - iApply present_q_lam; use_ih.
  - iApply present_q_app; use_ih.
  - iApply present_q_tlamV; use_ih.
  - iApply present_q_tappV; use_ih.
  - iApply present_q_tlamC; use_ih.
  - iApply present_q_tappC; use_ih.
  - iApply present_q_recB; use_ih.
  - iApply present_q_recPair; use_ih.
  - iApply present_q_halt; use_ih.
  - iApply present_q_err.
  - iApply present_q_fix; use_ih.
  - iApply present_q_new; use_ih.
  - iApply present_q_recOSum; use_ih.
  - iApply present_q_unpack; use_ih.
Qed.

Theorem present_translated_fundamental :
  (∀ S Γ V A, PL ∣ S ∣ Γ ⊢v V : A → ⊢ present_qV false Γ (trv V) (trv V) A) ∧
  (∀ S Γ M B, PL ∣ S ∣ Γ ⊢c M : B → ⊢ present_qC false Γ (trc M) (trc M) B).
Proof.
  apply (typed_ind PL); intros; try discriminate; cbn [trv trc].
  - iApply present_q_var; done.
  - iApply present_q_true.
  - iApply present_q_false.
  - iApply present_q_pair; done.
  - iApply present_q_thunk; done.
  - iApply present_q_tr_pack; done.
  - iApply present_q_force; done.
  - iApply present_q_lam; done.
  - iApply present_q_app; done.
  - iApply present_q_tr_tlamV; done.
  - iApply present_q_tr_tappV; done.
  - iApply present_q_tlamC; done.
  - iApply present_q_tappC; done.
  - iApply present_q_recB; done.
  - iApply present_q_recPair; done.
  - iApply present_q_halt; done.
  - iApply present_q_err.
  - iApply present_q_fix; done.
  - iApply present_q_tr_unpack; done.
Qed.

(* The binary convention above permits a different universal interface on
   each side. These specializations preserve the homogeneous proof API. *)
Definition G d Γ δ γ γ' : iProp Σ :=
  □ ∀ x A, ⌜nth_error Γ x = Some A⌝ → tV d A δ (γ x,γ' x).
Definition qV d Γ V W A : iProp Σ :=
  □ ∀ δ ζ ξ, G d Γ δ (val ζ) (val ξ) -∗ tV d A δ (value ζ V,value ξ W).
Definition qC d Γ M N B : iProp Σ :=
  □ ∀ δ ζ ξ, G d Γ δ (val ζ) (val ξ) -∗ tC d B δ (comp ζ M) (comp ξ N).
Lemma G_cons d Γ δ γ γ' A v w :
  G d Γ δ γ γ' -∗ tV d A δ (v,w) -∗ G d (A :: Γ) δ (scons v γ) (scons w γ').
Proof. exact (present_G_cons (aligned d) Γ δ γ γ' A v w). Qed.
Lemma G_shiftV d Γ δ γ γ' R :
  G d Γ δ γ γ' -∗ G d (shiftV Γ) (kconsV R δ) γ γ'.
Proof. exact (present_G_shiftV (aligned d) Γ δ γ γ' R). Qed.
Lemma G_shiftC d Γ δ γ γ' R :
  G d Γ δ γ γ' -∗ G d (shiftC Γ) (kconsC R δ) γ γ'.
Proof. exact (present_G_shiftC (aligned d) Γ δ γ γ' R). Qed.
Lemma q_var d Γ x A :
  nth_error Γ x = Some A → ⊢ qV d Γ (var_vl x) (var_vl x) A.
Proof. exact (present_q_var (aligned d) Γ x A). Qed.
Lemma q_true d Γ : ⊢ qV d Γ VTru VTru TBool.
Proof. exact (present_q_true (aligned d) Γ). Qed.
Lemma q_false d Γ : ⊢ qV d Γ VFls VFls TBool.
Proof. exact (present_q_false (aligned d) Γ). Qed.
Lemma q_pair d Γ A B V W X Y :
  qV d Γ V W A -∗ qV d Γ X Y B -∗ qV d Γ (VPair V X) (VPair W Y) (TProd A B).
Proof. exact (present_q_pair (aligned d) Γ A B V W X Y). Qed.
Lemma q_thunk d Γ M N B :
  qC d Γ M N B -∗ qV d Γ (VThunk M) (VThunk N) (TU B).
Proof. exact (present_q_thunk (aligned d) Γ M N B). Qed.
Lemma q_force d Γ V W B :
  qV d Γ V W (TU B) -∗ qC d Γ (Force V) (Force W) B.
Proof. exact (present_q_force (aligned d) Γ V W B). Qed.
Lemma q_lam d Γ A B A1 A2 M N :
  qC d (A :: Γ) M N B -∗ qC d Γ (Lam A1 M) (Lam A2 N) (TArr A B).
Proof. exact (present_q_lam (aligned d) Γ A B A1 A2 M N). Qed.
Lemma q_app d Γ A B M N V W :
  qC d Γ M N (TArr A B) -∗ qV d Γ V W A -∗ qC d Γ (App M V) (App N W) B.
Proof. exact (present_q_app (aligned d) Γ A B M N V W). Qed.
Lemma q_tlamC d Γ B M N : qC d (shiftC Γ) M N B -∗ qC d Γ (TLamC M) (TLamC N) (TAllC B).
Proof. exact (present_q_tlamC (aligned d) Γ B M N). Qed.
Lemma q_tappC d Γ B M N A1 A2 A :
  qC d Γ M N (TAllC B) -∗ qC d Γ (TAppC M A1) (TAppC N A2) (cinst B A).
Proof. exact (present_q_tappC (aligned d) Γ B M N A1 A2 A). Qed.
Lemma q_recB d Γ V W M M' N N' B :
  qV d Γ V W TBool -∗ qC d Γ M M' B -∗ qC d Γ N N' B -∗
  qC d Γ (RecB V M N) (RecB W M' N') B.
Proof. exact (present_q_recB (aligned d) Γ V W M M' N N' B). Qed.
Lemma q_recPair d Γ V W M N A B C :
  qV d Γ V W (TProd A B) -∗ qC d (B :: A :: Γ) M N C -∗ qC d Γ (RecProd V M) (RecProd W N) C.
Proof. exact (present_q_recPair (aligned d) Γ V W M N A B C). Qed.
Lemma q_halt d Γ V W : qV d Γ V W TBool -∗ qC d Γ (Halt V) (Halt W) TObs.
Proof. exact (present_q_halt (aligned d) Γ V W). Qed.
Lemma q_err d Γ B : ⊢ qC d Γ Err Err B.
Proof. exact (present_q_err (aligned d) Γ B). Qed.
Lemma q_fix d Γ B1 B2 M N B :
  qC d (TU B :: Γ) M N B -∗ qC d Γ (Fix B1 M) (Fix B2 N) B.
Proof. exact (present_q_fix (aligned d) Γ B1 B2 M N B). Qed.
Global Instance G_persist (d : bool) Γ δ γ γ' : Persistent (G d Γ δ γ γ') :=
 present_G_persist (aligned d) Γ δ γ γ'.
Lemma q_tlamV Γ B M N : qC true (shiftV Γ) M N B -∗ qC true Γ (TLamV M) (TLamV N) (TAllV B).
Proof. exact (present_q_tlamV Γ B M N). Qed.
Lemma q_tappV Γ B M N A1 A2 A :
  qC true Γ M N (TAllV B) -∗ qC true Γ (TAppV M A1) (TAppV N A2) (vinst B A).
Proof. exact (present_q_tappV Γ B M N A1 A2 A). Qed.
Lemma q_inj Γ s s' V V' A :
  qV true Γ s s' (TCase A) -∗ qV true Γ V V' A -∗ qV true Γ (VInj s V) (VInj s' V') TOSum.
Proof. exact (present_q_inj Γ s s' V V' A). Qed.
Lemma q_new Γ A1 A2 A M N B :
  qC true (TCase A :: Γ) M N B -∗ qC true Γ (New A1 M) (New A2 N) B.
Proof. exact (present_q_new Γ A1 A2 A M N B). Qed.
Lemma q_recOSum Γ s s' V V' M M' N N' A B :
  qV true Γ s s' (TCase A) -∗ qV true Γ V V' TOSum -∗ qC true (A :: Γ) M M' B -∗ qC true Γ N N' B -∗
  qC true Γ (RecOSum s V M N) (RecOSum s' V' M' N') B.
Proof. exact (present_q_recOSum Γ s s' V V' M M' N N' A B). Qed.
Lemma q_tr_tlamV Γ B M N :
  qC false (shiftV Γ) M N B -∗
  qC false Γ (TLamV (Lam (TCase (var_vty 0)) (ren_cm id id unscoped.shift M)))
             (TLamV (Lam (TCase (var_vty 0)) (ren_cm id id unscoped.shift N))) (TAllV B).
Proof. exact (present_q_tr_tlamV Γ B M N). Qed.
Lemma q_tr_tappV Γ B M N A :
  qC false Γ M N (TAllV B) -∗ qC false Γ (fresh_app M (trV A)) (fresh_app N (trV A)) (vinst B A).
Proof. exact (present_q_tr_tappV Γ B M N A). Qed.
Lemma q_pack Γ A A' V W :
  qV true Γ V W (einst A A') -∗ qV true Γ (VPack A A' V) (VPack A A' W) (TEx A).
Proof. exact (present_q_pack Γ A A' V W). Qed.
Lemma q_unpack Γ V W M N A A1 A2 B B1 B2 :
  qV true Γ V W (TEx A) -∗ qC true (A :: shiftV Γ) M N (ren_cty unscoped.shift id B) -∗
  qC true Γ (Unpack A1 B1 V M) (Unpack A2 B2 W N) B.
Proof. exact (present_q_unpack Γ V W M N A A1 A2 B B1 B2). Qed.
Theorem raw_fundamental :
  (∀ S Γ V A, FPL ∣ S ∣ Γ ⊢v V : A → S = [] → ⊢ qV true Γ V V A) ∧
  (∀ S Γ M B, FPL ∣ S ∣ Γ ⊢c M : B → S = [] → ⊢ qC true Γ M M B).
Proof. exact present_raw_fundamental. Qed.
Theorem translated_fundamental :
  (∀ S Γ V A, PL ∣ S ∣ Γ ⊢v V : A → ⊢ qV false Γ (trv V) (trv V) A) ∧
  (∀ S Γ M B, PL ∣ S ∣ Γ ⊢c M : B → ⊢ qC false Γ (trc M) (trc M) B).
Proof. exact present_translated_fundamental. Qed.
End compat.
Print Assumptions present_raw_fundamental.
Print Assumptions present_translated_fundamental.
