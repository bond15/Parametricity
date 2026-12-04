(* One program uses the native, erased universal interface. The other uses
   the translated universal with a case argument. The argument name is free
   in the relation, independently of the relation chosen for the type. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.codexClean.Bridge Require Import TTCompat Boundary WrapperSubst TTExists.
From Revive.FreshParam Require Import Derived FPLSubst.
Section simulation.
Context `{fplG Σ}.

Definition protected_abs m := TLamV (Lam (TCase (var_vty 0)) (ren_cm id id unscoped.shift m)).
Lemma step_plain_abs ζ A M : pure_steps (TAppV (comp ζ (TLamV M)) A) (comp (typeV ζ A) M).
Proof. econstructor; [intros; apply S_BetaV|]. rewrite sub_tyV. constructor. Qed.
Lemma step_protected_abs ζ A m M :
 pure_steps (App (TAppV (comp ζ (protected_abs M)) A) (VName m)) (comp (typeV ζ A) M).
Proof.
 econstructor; [intros; apply S_App, S_BetaV|]. rewrite tsubstV_lam.
 econstructor; [intros; apply S_Beta|]. rewrite subst_under_lamV.
 replace (comp (push (typeV ζ A) (VName m)) (ren_cm id id unscoped.shift M)) with (comp (typeV ζ A) M).
 - constructor.
 - unfold comp,push. cbn [tv tc val]. rewrite renSubst_cm. apply ext_cm; reflexivity.
Qed.
Lemma left_abs Γ B M N : present_qC plain_left (shiftV Γ) M N B -∗
 present_qC plain_left Γ (TLamV M) (protected_abs N) (TAllV B).
Proof.
 iIntros "#H !>" (δ ζ ξ) "#present_G". rewrite tC_plain_left. iIntros "!>" (A A' m R).
 iApply (TT_expand _ _ _ _ _ (step_plain_abs ζ A M) (step_protected_abs ξ A' m N)).
 iApply ("H" $! _ (typeV ζ A) (typeV ξ A')). iApply (present_G_shiftV with "present_G").
Qed.
Lemma right_abs Γ B M N : present_qC plain_right (shiftV Γ) M N B -∗
 present_qC plain_right Γ (protected_abs M) (TLamV N) (TAllV B).
Proof.
 iIntros "#H !>" (δ ζ ξ) "#present_G". rewrite tC_plain_right. iIntros "!>" (A A' n R).
 iApply (TT_expand _ _ _ _ _ (step_protected_abs ζ A n M) (step_plain_abs ξ A' N)).
 iApply ("H" $! _ (typeV ζ A) (typeV ξ A')). iApply (present_G_shiftV with "present_G").
Qed.
Lemma left_inst Γ B M N A : present_qC plain_left Γ M N (TAllV B) -∗
 present_qC plain_left Γ (TAppV M A) (fresh_app N (trV A)) (vinst B A).
Proof.
 iIntros "#H !>" (δ ζ ξ) "#present_G". iPoseProof ("H" with "present_G") as "Hf".
 iEval (rewrite tC_plain_left) in "Hf".
 rewrite /presentC (TT_proper _ _ _ _ (present_kvinst plain_left B A δ)). unfold comp. rewrite subst_fresh_app.
 iApply TT_new_right. iIntros "!>" (m). rewrite fresh_step. iApply "Hf".
Qed.
Lemma right_inst Γ B M N A : present_qC plain_right Γ M N (TAllV B) -∗
 present_qC plain_right Γ (fresh_app M (trV A)) (TAppV N A) (vinst B A).
Proof.
 iIntros "#H !>" (δ ζ ξ) "#present_G". iPoseProof ("H" with "present_G") as "Hf".
 iEval (rewrite tC_plain_right) in "Hf".
 rewrite /presentC (TT_proper _ _ _ _ (present_kvinst plain_right B A δ)). unfold comp. rewrite subst_fresh_app.
 iApply TT_new_left. iIntros "!>" (n). rewrite fresh_step. iApply "Hf".
Qed.

(* ---------- ∃ in the mixed presentations ---------- *)

(* a translated package runs into the continuation with its translated contents *)
Lemma run_tr_pack ξ A A' V m Y T M t :
  pure_steps (run t (run_contents true (value ξ (VThunk (Lam (TCase (trV A'))
                       (ret (einst (trV A) (trV A')) (ren_vl id id unscoped.shift (trv V)))))) m Y T M))
             (run t (vsubst1 M (value ξ (trv V)))).
Proof.
  set (Lx := Lam (subst_vty (WrapperSubst.tv ξ) (WrapperSubst.tc ξ) (TCase (trV A')))
                 (subst_cm (up_vl_vty (WrapperSubst.tv ξ)) (up_vl_cty (WrapperSubst.tc ξ)) (up_vl_vl (WrapperSubst.val ξ))
                    (ret (einst (trV A) (trV A')) (ren_vl id id unscoped.shift (trv V))))).
  match goal with |- pure_steps (run t (run_contents true ?c m Y T M)) _ =>
    change (run t (run_contents true c m Y T M))
      with (run (AppCtx (VName m) :: TAppCCtx Y :: AppCtx (VThunk (Lam T M)) :: t) (Force (VThunk Lx))) end.
  eapply pure_comp; [apply run_pure, step_force|].
  change (run (AppCtx (VName m) :: TAppCCtx Y :: AppCtx (VThunk (Lam T M)) :: t) Lx)
    with (run (TAppCCtx Y :: AppCtx (VThunk (Lam T M)) :: t) (App Lx (VName m))).
  eapply pure_comp; [apply run_pure, step_beta|]. rewrite sub_vl1.
  change (subst_cm (WrapperSubst.tv ξ) (WrapperSubst.tc ξ) (scons (VName m) (WrapperSubst.val ξ)) ?X) with (comp (push ξ (VName m)) X).
  rewrite comp_ret_shift.
  eapply pure_comp; [apply ret_run|].
  change (run t (App (Force (VThunk (Lam T M))) (value ξ (trv V))))
    with (run (AppCtx (value ξ (trv V)) :: t) (Force (VThunk (Lam T M)))).
  eapply pure_comp; [apply run_pure, step_force|].
  change (run (AppCtx (value ξ (trv V)) :: t) (Lam T M)) with (run t (App (Lam T M) (value ξ (trv V)))).
  eapply pure_comp; [apply run_pure, step_beta|]. constructor.
Qed.

Lemma mixed_pack_left Γ A A' V :
  present_qV plain_left Γ V (trv V) (einst A A') -∗
  present_qV plain_left Γ (VPack A A' V) (trv (VPack A A' V)) (TEx A).
Proof.
  set (L := Lam (TCase (trV A')) (ret (einst (trV A) (trV A')) (ren_vl id id unscoped.shift (trv V)))).
  iIntros "#H !>" (δ ζ ξ) "#present_G". cbn [trv presentV].
  iExists (presentV plain_left A' δ), _, _, _, _, (value ζ V), (value ξ (VThunk L)).
  iSplit; [done|]. iRight. iSplit; [done|].
  iIntros "!>" (n m Y Y2 K T T2 M M2) "#Hk". iIntros "!>" (s t) "#HK". cbn [left_tagged right_tagged run_contents].
  iApply (OE_expand _ _ _ _ (PS_refl _) (run_tr_pack _ _ _ _ _ _ _ _ _)).
  iPoseProof ("Hk" $! (value ζ V) (value ξ (trv V)) with "[]") as "Ht".
  { rewrite -present_keinst. iApply ("H" with "present_G"). }
  iApply "Ht". iExact "HK".
Qed.

Lemma mixed_pack_right Γ A A' V :
  present_qV plain_right Γ (trv V) V (einst A A') -∗
  present_qV plain_right Γ (trv (VPack A A' V)) (VPack A A' V) (TEx A).
Proof.
  set (L := Lam (TCase (trV A')) (ret (einst (trV A) (trV A')) (ren_vl id id unscoped.shift (trv V)))).
  iIntros "#H !>" (δ ζ ξ) "#present_G". cbn [trv presentV].
  iExists (presentV plain_right A' δ), _, _, _, _, (value ζ (VThunk L)), (value ξ V).
  iSplit; [done|]. iRight. iSplit; [done|].
  iIntros "!>" (n m Y Y2 K T T2 M M2) "#Hk". iIntros "!>" (s t) "#HK". cbn [left_tagged right_tagged run_contents].
  iApply (OE_expand _ _ _ _ (run_tr_pack _ _ _ _ _ _ _ _ _) (PS_refl _)).
  iPoseProof ("Hk" $! (value ζ (trv V)) (value ξ V) with "[]") as "Ht".
  { rewrite -present_keinst. iApply ("H" with "present_G"). }
  iApply "Ht". iExact "HK".
Qed.

Lemma mixed_unpack_left Γ A0 B V M :
  present_qV plain_left Γ V (trv V) (TEx A0) -∗
  present_qC plain_left (A0 :: shiftV Γ) M (trc M) (ren_cty unscoped.shift id B) -∗
  present_qC plain_left Γ (Unpack A0 B V M) (trc (Unpack A0 B V M)) B.
Proof.
  set (Body := bind (trV A0) (ren_cty unscoped.shift id (trC B)) (App (Force (var_vl 1)) (var_vl 0))
                    (ren_cm id id (up_ren (fun n => S (S n))) (trc M))).
  iIntros "#HV #HM !>" (δ ζ ξ) "#present_G".
  iDestruct ("HV" with "present_G") as (R C1 C2 W1 W2 v w Eq) "[[%Habs _]|[_ #Hc]]"; [discriminate|].
  injection Eq as E1 E2.
  iIntros "!>" (s t) "#Hst".
  change (comp ζ (Unpack A0 B V M)) with (Unpack (subst_vty (up_vty_vty (WrapperSubst.tv ζ)) (up_vty_cty (WrapperSubst.tc ζ)) A0)
            (subst_cty (WrapperSubst.tv ζ) (WrapperSubst.tc ζ) B) (value ζ V)
            (subst_cm (up_vl_vty (up_vty_vty (WrapperSubst.tv ζ))) (up_vl_cty (up_vty_cty (WrapperSubst.tc ζ)))
                      (up_vl_vl (up_vty_vl (WrapperSubst.val ζ))) M)).
  change (comp ξ (trc (Unpack A0 B V M))) with (Unpack (subst_vty (up_vty_vty (WrapperSubst.tv ξ)) (up_vty_cty (WrapperSubst.tc ξ)) (exTy (trV A0)))
            (subst_cty (WrapperSubst.tv ξ) (WrapperSubst.tc ξ) (trC B)) (value ξ (trv V))
            (subst_cm (up_vl_vty (up_vty_vty (WrapperSubst.tv ξ))) (up_vl_cty (up_vty_cty (WrapperSubst.tc ξ)))
                      (up_vl_vl (up_vty_vl (WrapperSubst.val ξ))) (New (var_vty 0) Body))).
  rewrite E1 E2.
  iApply (OE_expand _ _ (run s (comp (push (typeV ζ W1) v) M))
                        (run t (comp (push (typeV ξ W2) w) (New (var_vty 0) Body))));
    [apply run_pure; econstructor; [intros; apply S_Unpack|]; rewrite unpack_comp; constructor ..|].
  change (comp (push (typeV ξ W2) w) (New (var_vty 0) Body)) with
    (New W2 (subst_cm (up_vl_vty (WrapperSubst.tv (push (typeV ξ W2) w))) (up_vl_cty (WrapperSubst.tc ξ))
                      (up_vl_vl (WrapperSubst.val (push (typeV ξ W2) w))) Body)).
  iApply OE_new_right. iIntros (m'). rewrite sub_vl1.
  rewrite /Body /bind. cbn [subst_cm subst_vl WrapperSubst.tv WrapperSubst.tc WrapperSubst.val push typeV scons].
  change (comp (push (typeV ζ W1) v) M) with
    (subst_cm (scons W1 (WrapperSubst.tv ζ)) (WrapperSubst.tc ζ) (scons v (WrapperSubst.val ζ)) M).
  rewrite -(sub_vl1 (scons W1 (WrapperSubst.tv ζ)) (WrapperSubst.tc ζ) (WrapperSubst.val ζ) M v).
  match goal with |- context [OE _ (run t (App (TAppC (App (Force w) (VName m')) ?F2) (VThunk (Lam ?T2 ?B2))))] =>
    iPoseProof ("Hc" $! 0 m' F2 F2 (presentK plain_left B δ) T2 T2
                  (subst_cm (up_vl_vty (scons W1 (WrapperSubst.tv ζ))) (up_vl_cty (WrapperSubst.tc ζ))
                            (up_vl_vl (WrapperSubst.val ζ)) M) B2 with "[]") as "#Ht" end.
  - iIntros "!>" (x y) "#Hxy". iIntros "!>" (s1 t1) "#HK1".
    rewrite !sub_vl1.
    change (subst_cm (scons W1 (WrapperSubst.tv ζ)) (WrapperSubst.tc ζ) (scons x (WrapperSubst.val ζ)) M)
      with (comp (push (typeV ζ W1) x) M).
    change (subst_cm (scons W2 (WrapperSubst.tv ξ)) (WrapperSubst.tc ξ)
              (scons y (scons (VName m') (scons w (WrapperSubst.val ξ)))) ?X)
      with (comp (push (push (push (typeV ξ W2) w) (VName m')) y) X).
    rewrite comp_upSS.
    iPoseProof ("HM" $! (kconsV R δ) (push (typeV ζ W1) x) (push (typeV ξ W2) y) with "[]") as "HM'".
    { iApply (present_G_cons with "[] Hxy"). iApply (present_G_shiftV with "present_G"). }
    iApply "HM'"; try (rewrite present_kshift_C; iExact "HK1").
  - iApply "Ht". iModIntro. iExact "Hst".
Qed.

Lemma mixed_unpack_right Γ A0 B V M :
  present_qV plain_right Γ (trv V) V (TEx A0) -∗
  present_qC plain_right (A0 :: shiftV Γ) (trc M) M (ren_cty unscoped.shift id B) -∗
  present_qC plain_right Γ (trc (Unpack A0 B V M)) (Unpack A0 B V M) B.
Proof.
  set (Body := bind (trV A0) (ren_cty unscoped.shift id (trC B)) (App (Force (var_vl 1)) (var_vl 0))
                    (ren_cm id id (up_ren (fun n => S (S n))) (trc M))).
  iIntros "#HV #HM !>" (δ ζ ξ) "#present_G".
  iDestruct ("HV" with "present_G") as (R C1 C2 W1 W2 v w Eq) "[[%Habs _]|[_ #Hc]]"; [discriminate|].
  injection Eq as E1 E2.
  iIntros "!>" (s t) "#Hst".
  change (comp ζ (trc (Unpack A0 B V M))) with (Unpack (subst_vty (up_vty_vty (WrapperSubst.tv ζ)) (up_vty_cty (WrapperSubst.tc ζ)) (exTy (trV A0)))
            (subst_cty (WrapperSubst.tv ζ) (WrapperSubst.tc ζ) (trC B)) (value ζ (trv V))
            (subst_cm (up_vl_vty (up_vty_vty (WrapperSubst.tv ζ))) (up_vl_cty (up_vty_cty (WrapperSubst.tc ζ)))
                      (up_vl_vl (up_vty_vl (WrapperSubst.val ζ))) (New (var_vty 0) Body))).
  change (comp ξ (Unpack A0 B V M)) with (Unpack (subst_vty (up_vty_vty (WrapperSubst.tv ξ)) (up_vty_cty (WrapperSubst.tc ξ)) A0)
            (subst_cty (WrapperSubst.tv ξ) (WrapperSubst.tc ξ) B) (value ξ V)
            (subst_cm (up_vl_vty (up_vty_vty (WrapperSubst.tv ξ))) (up_vl_cty (up_vty_cty (WrapperSubst.tc ξ)))
                      (up_vl_vl (up_vty_vl (WrapperSubst.val ξ))) M)).
  rewrite E1 E2.
  iApply (OE_expand _ _ (run s (comp (push (typeV ζ W1) v) (New (var_vty 0) Body)))
                        (run t (comp (push (typeV ξ W2) w) M)));
    [apply run_pure; econstructor; [intros; apply S_Unpack|]; rewrite unpack_comp; constructor ..|].
  change (comp (push (typeV ζ W1) v) (New (var_vty 0) Body)) with
    (New W1 (subst_cm (up_vl_vty (WrapperSubst.tv (push (typeV ζ W1) v))) (up_vl_cty (WrapperSubst.tc ζ))
                      (up_vl_vl (WrapperSubst.val (push (typeV ζ W1) v))) Body)).
  iApply OE_new_left. iIntros (n'). rewrite sub_vl1.
  rewrite /Body /bind. cbn [subst_cm subst_vl WrapperSubst.tv WrapperSubst.tc WrapperSubst.val push typeV scons].
  change (comp (push (typeV ξ W2) w) M) with
    (subst_cm (scons W2 (WrapperSubst.tv ξ)) (WrapperSubst.tc ξ) (scons w (WrapperSubst.val ξ)) M).
  rewrite -(sub_vl1 (scons W2 (WrapperSubst.tv ξ)) (WrapperSubst.tc ξ) (WrapperSubst.val ξ) M w).
  match goal with |- context [OE (run s (App (TAppC (App (Force v) (VName n')) ?F1) (VThunk (Lam ?T1 ?B1)))) _] =>
    iPoseProof ("Hc" $! n' 0 F1 F1 (presentK plain_right B δ) T1 T1 B1
                  (subst_cm (up_vl_vty (scons W2 (WrapperSubst.tv ξ))) (up_vl_cty (WrapperSubst.tc ξ))
                            (up_vl_vl (WrapperSubst.val ξ)) M) with "[]") as "#Ht" end.
  - iIntros "!>" (x y) "#Hxy". iIntros "!>" (s1 t1) "#HK1".
    rewrite !sub_vl1.
    change (subst_cm (scons W2 (WrapperSubst.tv ξ)) (WrapperSubst.tc ξ) (scons y (WrapperSubst.val ξ)) M)
      with (comp (push (typeV ξ W2) y) M).
    change (subst_cm (scons W1 (WrapperSubst.tv ζ)) (WrapperSubst.tc ζ)
              (scons x (scons (VName n') (scons v (WrapperSubst.val ζ)))) ?X)
      with (comp (push (push (push (typeV ζ W1) v) (VName n')) x) X).
    rewrite comp_upSS.
    iPoseProof ("HM" $! (kconsV R δ) (push (typeV ζ W1) x) (push (typeV ξ W2) y) with "[]") as "HM'".
    { iApply (present_G_cons with "[] Hxy"). iApply (present_G_shiftV with "present_G"). }
    iApply "HM'"; try (rewrite present_kshift_C; iExact "HK1").
  - iApply "Ht". iModIntro. iExact "Hst".
Qed.

Theorem raw_translated :
 (∀ S Γ V A, PL ∣ S ∣ Γ ⊢v V : A → (⊢ present_qV plain_left Γ V (trv V) A) ∧ (⊢ present_qV plain_right Γ (trv V) V A)) ∧
 (∀ S Γ M B, PL ∣ S ∣ Γ ⊢c M : B → (⊢ present_qC plain_left Γ M (trc M) B) ∧ (⊢ present_qC plain_right Γ (trc M) M B)).
Proof.
 apply (typed_ind PL); intros; try discriminate;
 try match goal with |- context [Unpack _ _ _ _] => fail 1 | |- _ => cbn [trv trc] end;
 repeat match goal with H : _ ∧ _ |- _ => destruct H end.
 - split; iApply present_q_var; done.
 - split; iApply present_q_true.
 - split; iApply present_q_false.
 - split; iApply present_q_pair; done.
 - split; iApply present_q_thunk; done.
 - split; [iApply mixed_pack_left|iApply mixed_pack_right]; done.
 - split; iApply present_q_force; done.
 - split; iApply present_q_lam; done.
 - split; iApply present_q_app; done.
 - split; [iApply left_abs|iApply right_abs]; done.
 - split; [iApply left_inst|iApply right_inst]; done.
 - split; iApply present_q_tlamC; done.
 - split; iApply present_q_tappC; done.
 - split; iApply present_q_recB; done.
 - split; iApply present_q_recPair; done.
 - split; iApply present_q_halt; done.
 - split; iApply present_q_err.
 - split; iApply present_q_fix; done.
 - match goal with |- context [present_qC plain_left ?G (Unpack ?A0 ?B0 ?V0 ?M0) _ _] =>
     split; [iApply (mixed_unpack_left G A0 B0 V0 M0) | iApply (mixed_unpack_right G A0 B0 V0 M0)] end.
   all: first
     [ match goal with H : bi_emp_valid (present_qV plain_left _ _ _ _) |- environments.envs_entails _ (present_qV plain_left _ _ _ _) => iApply H end
     | match goal with H : bi_emp_valid (present_qC plain_left _ _ _ _) |- environments.envs_entails _ (present_qC plain_left _ _ _ _) => iApply H end
     | match goal with H : bi_emp_valid (present_qV plain_right _ _ _ _) |- environments.envs_entails _ (present_qV plain_right _ _ _ _) => iApply H end
     | match goal with H : bi_emp_valid (present_qC plain_right _ _ _ _) |- environments.envs_entails _ (present_qC plain_right _ _ _ _) => iApply H end ].
Qed.
End simulation.
Print Assumptions raw_translated.
