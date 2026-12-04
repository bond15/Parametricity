(* The remaining compatibility lemmas, and the fundamental property.

   Proved here:  rec_𝔹, rec_×, inj, rec_OSum, new, fix, ΛX, [A], ΛX̲, [B̲].
   - rec_OSum: [wf]'s bijection decides hit/miss identically on both sides. On a hit the
     payload is related only below k, and the S_Match step pays for that ([tt_later_l]).
   - new: the world grows by the fresh pair at V⟦A⟧ρ ([walloc]), and the allocation step
     is absorbed by [obs_step].
   - fix: induction on k, using [tt_later_l]. No unwinding theorem.

   - ΛX/[A], ΛX̲/[B̲]: via the semantic substitution lemma of SemSubst: B̲[A/X] at ρ is
     B̲ at (ρ, X ↦ (A[σL ρ], A[σR ρ], V⟦A⟧ρ)). *)

From Stdlib Require Import List PeanoNat Lia Wf_nat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Typing OpSem.
From Revive.FreshParam.ClaudeTT Require Export SemSubst.
Import ListNotations.

(* ---------- rec_𝔹 ---------- *)

Lemma compat_recb Γ V0 V0' M M' N N' B :
  sem_v Γ V0 V0' TBool -> sem_c Γ M M' B -> sem_c Γ N N' B ->
  sem_c Γ (RecB V0 M N) (RecB V0' M' N') B.
Proof.
  intros (HtV & HtV' & HV) (HtM & HtM' & HM) (HtN & HtN' & HN).
  split; [constructor; assumption |]. split; [constructor; assumption |].
  intros ρ Hρ k w Hw γ γ' HG.
  pose proof (close_typedL Γ (RecB V0 M N) B ρ k w γ γ' ltac:(constructor; assumption) HG) as HtL.
  pose proof (close_typedR Γ (RecB V0' M' N') B ρ k w γ γ' ltac:(constructor; assumption) HG) as HtR.
  pose proof (HM ρ Hρ k w Hw γ γ' HG) as HM1. pose proof (HN ρ Hρ k w Hw γ γ' HG) as HN1.
  destruct (HV ρ Hρ k w Hw γ γ' HG) as (_ & _ & [[EL ER] | [EL ER]]);
    unfold closeL, closeR in *; cbn in HtL, HtR |- *;
    fold (vcloseL ρ γ V0) (vcloseR ρ γ' V0') in *; rewrite EL, ER in *.
  - eapply tt_expand_l; [intros Σ; constructor | exact HtL |].
    eapply tt_expand_r; [intros Σ; constructor | exact HtR | exact HM1].
  - eapply tt_expand_l; [intros Σ; constructor | exact HtL |].
    eapply tt_expand_r; [intros Σ; constructor | exact HtR | exact HN1].
Qed.

(* ---------- rec_× ---------- *)

Lemma close_beta2 σv σc γ M v1 v2 :
  vsubst2 (subst_cm (up_vl_vty (up_vl_vty σv)) (up_vl_cty (up_vl_cty σc)) (up_vl_vl (up_vl_vl γ)) M) v1 v2
  = subst_cm σv σc (scons v2 (scons v1 γ)) M.
Proof. unfold vsubst2. asimpl. reflexivity. Qed.

Lemma compat_recprod Γ V0 V0' M M' A A' B :
  sem_v Γ V0 V0' (TProd A A') -> sem_c (A' :: A :: Γ) M M' B ->
  sem_c Γ (RecProd V0 M) (RecProd V0' M') B.
Proof.
  intros (HtV & HtV' & HV) (HtM & HtM' & HM).
  split; [econstructor; eassumption |]. split; [econstructor; eassumption |].
  intros ρ Hρ k w Hw γ γ' HG.
  pose proof (close_typedL Γ (RecProd V0 M) B ρ k w γ γ' ltac:(econstructor; eassumption) HG) as HtL.
  pose proof (close_typedR Γ (RecProd V0' M') B ρ k w γ γ' ltac:(econstructor; eassumption) HG) as HtR.
  destruct (HV ρ Hρ k w Hw γ γ' HG) as (_ & _ & v1 & v2 & v1' & v2' & EL & ER & H1 & H2).
  pose proof (HM ρ Hρ k w Hw (scons v2 (scons v1 γ)) (scons v2' (scons v1' γ'))
                (G_cons _ _ _ _ _ _ _ _ _ H2 (G_cons _ _ _ _ _ _ _ _ _ H1 HG))) as HM1.
  unfold closeL, closeR in *; cbn in HtL, HtR |- *.
  fold (vcloseL ρ γ V0) (vcloseR ρ γ' V0') in *; rewrite EL, ER in *.
  eapply tt_expand_l; [intros Σ; constructor | exact HtL |].
  eapply tt_expand_r; [intros Σ; constructor | exact HtR |].
  rewrite !close_beta2. exact HM1.
Qed.

(* ---------- inj ---------- *)

Lemma compat_inj Γ s s' V0 V0' A :
  sem_v Γ s s' (TCase A) -> sem_v Γ V0 V0' A -> sem_v Γ (VInj s V0) (VInj s' V0') TOSum.
Proof.
  intros (Hts & Hts' & Hs) (HtV & HtV' & HV).
  split; [econstructor; [reflexivity | eassumption | eassumption] |].
  split; [econstructor; [reflexivity | eassumption | eassumption] |].
  intros ρ Hρ k w Hw γ γ' HG.
  split; [apply (vclose_typedL Γ (VInj s V0) _ _ _ _ _ γ'); [econstructor; [reflexivity | eassumption | eassumption] | exact HG] |].
  split; [apply (vclose_typedR Γ (VInj s' V0') _ _ _ _ γ); [econstructor; [reflexivity | eassumption | eassumption] | exact HG] |].
  destruct (Hs ρ Hρ k w Hw γ γ' HG) as (_ & _ & c & d & R & Ec & Ed & Hin & Ha).
  pose proof (HV ρ Hρ k w Hw γ γ' HG) as HV1.
  exists c, d, R, (vcloseL ρ γ V0), (vcloseR ρ γ' V0').
  split; [unfold vcloseL; cbn; fold (vcloseL ρ γ s); rewrite Ec; reflexivity |].
  split; [unfold vcloseR; cbn; fold (vcloseR ρ γ' s'); rewrite Ed; reflexivity |].
  split; [exact Hin |].
  intros j u Hu Hj. apply (Ha j Hj u). eapply V_mono; eauto.
Qed.

(* ---------- rec_OSum ---------- *)

Lemma compat_recosum Γ s s' V0 V0' M M' N N' A B :
  sem_v Γ s s' (TCase A) -> sem_v Γ V0 V0' TOSum ->
  sem_c (A :: Γ) M M' B -> sem_c Γ N N' B ->
  sem_c Γ (RecOSum s V0 M N) (RecOSum s' V0' M' N') B.
Proof.
  intros (Hts & Hts' & Hs) (HtV & HtV' & HV) (HtM & HtM' & HM) (HtN & HtN' & HN).
  split; [eapply T_RecOSum; [reflexivity | eassumption ..] |].
  split; [eapply T_RecOSum; [reflexivity | eassumption ..] |].
  intros ρ Hρ k w Hw γ γ' HG.
  pose proof (close_typedL Γ (RecOSum s V0 M N) B ρ k w γ γ'
                ltac:(eapply T_RecOSum; [reflexivity | eassumption ..]) HG) as HtL.
  pose proof (close_typedR Γ (RecOSum s' V0' M' N') B ρ k w γ γ'
                ltac:(eapply T_RecOSum; [reflexivity | eassumption ..]) HG) as HtR.
  destruct (Hs ρ Hρ k w Hw γ γ' HG) as (_ & _ & c & d & R & Ec & Ed & Hin & Ha).
  destruct (HV ρ Hρ k w Hw γ γ' HG) as (_ & _ & c2 & d2 & R2 & x & x' & Ex & Ex' & Hin2 & Hx).
  pose proof (HN ρ Hρ k w Hw γ γ' HG) as HN1.
  unfold closeL, closeR in *; cbn in HtL, HtR |- *.
  fold (vcloseL ρ γ s) (vcloseR ρ γ' s') (vcloseL ρ γ V0) (vcloseR ρ γ' V0') in *.
  rewrite Ec, Ed, Ex, Ex' in *.
  destruct (Nat.eq_dec c c2) as [<- | Hne].
  - (* hit: the bijection matches d too, with the same relation *)
    destruct (proj2 Hw _ _ _ _ _ _ Hin Hin2 (or_introl eq_refl)) as (_ & <- & <-).
    eapply tt_later_l; [intros Σ; constructor | exact HtL | exact HtR |].
    intros j w' Hf Hw' Hj.
    eapply tt_expand_r; [intros Σ; constructor | eapply tyc_futureR; eauto |].
    rewrite !close_beta.
    apply (HM ρ Hρ j w' Hw' (scons x γ) (scons x' γ')).
    apply G_cons; [| eapply G_mono; eauto].
    apply (Ha j Hj w' x x'). exact (Hx j w' Hf Hj).
  - (* miss on the left, hence on the right *)
    assert (Hne' : d <> d2).
    { intros <-. destruct (proj2 Hw _ _ _ _ _ _ Hin Hin2 (or_intror eq_refl)) as (? & _). contradiction. }
    eapply tt_expand_l; [intros Σ; apply S_NoMatch, Hne | exact HtL |].
    eapply tt_expand_r; [intros Σ; apply S_NoMatch, Hne' | exact HtR | exact HN1].
Qed.

(* ---------- new ---------- *)

Lemma nth_error_snoc {X} (l : list X) (a : X) : nth_error (l ++ [a]) (length l) = Some a.
Proof. induction l; cbn; auto. Qed.

Lemma compat_new Γ A M M' B :
  sem_c (TCase A :: Γ) M M' B -> sem_c Γ (New A M) (New A M') B.
Proof.
  intros (HtM & HtM' & HM).
  split; [constructor; [reflexivity | assumption] |]. split; [constructor; [reflexivity | assumption] |].
  intros ρ Hρ k w Hw γ γ' HG.
  split; [apply (close_typedL Γ (New A M) _ _ _ _ _ γ'); [constructor; [reflexivity | assumption] | exact HG] |].
  split; [apply (close_typedR Γ (New A M') _ _ _ _ γ); [constructor; [reflexivity | assumption] | exact HG] |].
  intros j w' Hf Hw' K K' HK HK' HKK.
  set (w2 := walloc w' (sLv ρ A) (sRv ρ A) (V A ρ)).
  assert (Hf2 : future w' w2) by apply future_walloc.
  assert (Hw2 : wf w2) by (apply wf_walloc, Hw').
  set (c := length (wL w')). set (d := length (wR w')).
  apply (obs_step j w' w2 K K' _ (closeL ρ (scons (VName c) γ) M) _ (closeR ρ (scons (VName d) γ') M')).
  - unfold closeL. cbn. rewrite <- close_beta. apply S_New.
  - unfold closeR. cbn. rewrite <- close_beta. apply S_New.
  - assert (Hc : V (TCase A) ρ j w2 (VName c) (VName d)).
    { split; [constructor; [reflexivity | exact (nth_error_snoc (wL w') (sLv ρ A))] |].
      split; [constructor; [reflexivity | exact (nth_error_snoc (wR w') (sRv ρ A))] |].
      exists c, d, (mk j (V A ρ)). do 2 (split; [reflexivity |]).
      split; [left; reflexivity |].
      intros i Hi u x x'. rewrite at_mk by exact Hi. reflexivity. }
    destruct (HM ρ Hρ j w2 Hw2 (scons (VName c) γ) (scons (VName d) γ')
                (G_cons _ _ _ _ _ _ _ _ _ Hc (G_mono _ _ _ _ _ _ _ _ Hρ (future_trans _ _ _ _ _ _ Hf Hf2) HG)))
      as (_ & _ & H).
    apply (H j w2 (future_refl _ _) Hw2).
    + exact (styped_futureL _ _ _ _ _ _ Hf2 HK).
    + exact (styped_futureR _ _ _ _ _ _ Hf2 HK').
    + exact (perp_mono _ _ _ _ _ _ _ Hf2 HKK).
Qed.

(* ---------- fix ---------- *)

Lemma compat_fix Γ B M M' :
  sem_c (TU B :: Γ) M M' B -> sem_c Γ (Fix B M) (Fix B M') B.
Proof.
  intros (HtM & HtM' & HM).
  split; [constructor; [exact I | assumption] |]. split; [constructor; [exact I | assumption] |].
  intros ρ Hρ k. induction k as [k IH] using lt_wf_ind. intros w Hw γ γ' HG.
  pose proof (close_typedL Γ (Fix B M) B ρ k w γ γ' ltac:(constructor; [exact I | assumption]) HG) as HtL.
  pose proof (close_typedR Γ (Fix B M') B ρ k w γ γ' ltac:(constructor; [exact I | assumption]) HG) as HtR.
  set (FL := closeL ρ γ (Fix B M)) in *. set (FR := closeR ρ γ' (Fix B M')) in *.
  apply (tt_later_l _ _ _ _ _ _ (closeL ρ (scons (VThunk FL) γ) M)).
  - intros Σ. subst FL. unfold closeL. cbn. rewrite <- close_beta. apply S_Fix.
  - exact HtL.
  - exact HtR.
  - intros j w' Hf Hw' Hj.
    apply (tt_expand_r _ _ _ _ _ _ _ (closeR ρ (scons (VThunk FR) γ') M')).
    + intros Σ. subst FR. unfold closeR. cbn. rewrite <- close_beta. apply S_Fix.
    + eapply tyc_futureR; eauto.
    + apply (HM ρ Hρ j w' Hw'). apply G_cons; [| eapply G_mono; eauto].
      split; [constructor; eapply tyc_futureL; eauto |].
      split; [constructor; eapply tyc_futureR; eauto |].
      exists FL, FR. do 2 (split; [reflexivity |]).
      pose proof Hf as [Hjk _].
      apply (IH j ltac:(lia) w' Hw' γ γ'). eapply G_mono; [exact Hρ | exact Hf | exact HG].
Qed.

(* ---------- Type abstraction and application ---------- *)

Lemma close_tbetaV σ τ γ M A σ' τ' :
  (forall n, σ' n = scons A σ n) -> (forall n, τ' n = τ n) ->
  tsubstV (subst_cm (up_vty_vty σ) (up_vty_cty τ) (up_vty_vl γ) M) A = subst_cm σ' τ' γ M.
Proof.
  intros Hσ Hτ. unfold tsubstV. rewrite compSubstSubst_cm with
    (theta_vty := σ') (theta_cty := τ') (theta_vl := γ); [reflexivity | ..].
  - intros [| n]; [exact (eq_sym (Hσ 0)) |]. cbn. unfold funcomp. asimpl. exact (eq_sym (Hσ (S n))).
  - intros n. cbn. unfold funcomp. asimpl. exact (eq_sym (Hτ n)).
  - intros n. cbn. unfold funcomp. asimpl. reflexivity.
Qed.

Lemma close_tbetaC σ τ γ M B σ' τ' :
  (forall n, σ' n = σ n) -> (forall n, τ' n = scons B τ n) ->
  tsubstC (subst_cm (up_cty_vty σ) (up_cty_cty τ) (up_cty_vl γ) M) B = subst_cm σ' τ' γ M.
Proof.
  intros Hσ Hτ. unfold tsubstC. rewrite compSubstSubst_cm with
    (theta_vty := σ') (theta_cty := τ') (theta_vl := γ); [reflexivity | ..].
  - intros n. cbn. unfold funcomp. asimpl. exact (eq_sym (Hσ n)).
  - intros [| n]; [exact (eq_sym (Hτ 0)) |]. cbn. unfold funcomp. asimpl. exact (eq_sym (Hτ (S n))).
  - intros n. cbn. unfold funcomp. asimpl. reflexivity.
Qed.

Lemma G_shiftV Γ ρ k (w : World k) γ γ' A A' R :
  G Γ ρ k w γ γ' -> G (shiftV Γ) (extV ρ A A' R) k w γ γ'.
Proof.
  intros HG n A1 Hn. unfold shiftV in Hn. rewrite nth_error_map in Hn.
  destruct (nth_error Γ n) as [A0 |] eqn:E; [injection Hn as <- | discriminate].
  apply (proj1 V_T_ren _ _ _ _ _ (env_ren_shiftV ρ A A' R)). exact (HG _ _ E).
Qed.

Lemma G_shiftC Γ ρ k (w : World k) γ γ' B B' R :
  G Γ ρ k w γ γ' -> G (shiftC Γ) (extC ρ B B' R) k w γ γ'.
Proof.
  intros HG n A1 Hn. unfold shiftC in Hn. rewrite nth_error_map in Hn.
  destruct (nth_error Γ n) as [A0 |] eqn:E; [injection Hn as <- | discriminate].
  apply (proj1 V_T_ren _ _ _ _ _ (env_ren_shiftC ρ B B' R)). exact (HG _ _ E).
Qed.

Lemma compat_tlamV Γ M M' B :
  sem_c (shiftV Γ) M M' B -> sem_c Γ (TLamV M) (TLamV M') (TAllV B).
Proof.
  intros (Ht & Ht' & HM).
  split; [constructor; exact Ht |]. split; [constructor; exact Ht' |].
  intros ρ Hρ k w Hw γ γ' HG. apply tt_unit; [apply T_typed | apply T_mono, Hρ |].
  split; [apply (close_typedL Γ (TLamV M) _ _ _ _ _ γ'); [constructor; exact Ht | exact HG] |].
  split; [apply (close_typedR Γ (TLamV M') _ _ _ _ γ); [constructor; exact Ht' | exact HG] |].
  unfold closeL, closeR. cbn. do 2 eexists. do 2 (split; [reflexivity |]).
  intros A A' R HR.
  rewrite (close_tbetaV _ _ _ _ _ (σL (extV ρ A A' R)) (τL (extV ρ A A' R)));
    [| intros [| n]; reflexivity | intros n; reflexivity].
  rewrite (close_tbetaV _ _ _ _ _ (σR (extV ρ A A' R)) (τR (extV ρ A A' R)));
    [| intros [| n]; reflexivity | intros n; reflexivity].
  exact (HM (extV ρ A A' R) (env_ok_extV _ _ _ _ HR Hρ) k w Hw γ γ' (G_shiftV _ _ _ _ _ _ _ _ _ HG)).
Qed.

Lemma compat_tlamC Γ M M' B :
  sem_c (shiftC Γ) M M' B -> sem_c Γ (TLamC M) (TLamC M') (TAllC B).
Proof.
  intros (Ht & Ht' & HM).
  split; [constructor; exact Ht |]. split; [constructor; exact Ht' |].
  intros ρ Hρ k w Hw γ γ' HG. apply tt_unit; [apply T_typed | apply T_mono, Hρ |].
  split; [apply (close_typedL Γ (TLamC M) _ _ _ _ _ γ'); [constructor; exact Ht | exact HG] |].
  split; [apply (close_typedR Γ (TLamC M') _ _ _ _ γ); [constructor; exact Ht' | exact HG] |].
  unfold closeL, closeR. cbn. do 2 eexists. do 2 (split; [reflexivity |]).
  intros B0 B0' R HR.
  rewrite (close_tbetaC _ _ _ _ _ (σL (extC ρ B0 B0' R)) (τL (extC ρ B0 B0' R)));
    [| intros n; reflexivity | intros [| n]; reflexivity].
  rewrite (close_tbetaC _ _ _ _ _ (σR (extC ρ B0 B0' R)) (τR (extC ρ B0 B0' R)));
    [| intros n; reflexivity | intros [| n]; reflexivity].
  exact (HM (extC ρ B0 B0' R) (env_ok_extC _ _ _ _ HR Hρ) k w Hw γ γ' (G_shiftC _ _ _ _ _ _ _ _ _ HG)).
Qed.

Lemma compat_tappV Γ M M' B A :
  sem_c Γ M M' (TAllV B) -> sem_c Γ (TAppV M A) (TAppV M' A) (vinst B A).
Proof.
  intros (Ht & Ht' & HM).
  split; [constructor; [exact I | exact Ht] |]. split; [constructor; [exact I | exact Ht'] |].
  intros ρ Hρ k w Hw γ γ' HG.
  pose proof (close_typedL Γ (TAppV M A) _ ρ k w γ γ' ltac:(constructor; [exact I | exact Ht]) HG) as HtL.
  pose proof (close_typedR Γ (TAppV M' A) _ ρ k w γ γ' ltac:(constructor; [exact I | exact Ht']) HG) as HtR.
  pose proof (HM ρ Hρ k w Hw γ γ' HG) as (_ & _ & HM').
  set (AL := sLv ρ A). set (AR := sRv ρ A).
  set (ρA := extV ρ AL AR (V A ρ)).
  pose proof (env_sub_instV ρ A) as Hsub. fold AL AR ρA in Hsub.
  pose proof (sLc_sub _ _ _ _ Hsub B) as EBL. pose proof (sRc_sub _ _ _ _ Hsub B) as EBR.
  change (C (vinst B A) ρ k w (TAppV (closeL ρ γ M) AL) (TAppV (closeR ρ γ' M') AR)).
  split; [exact HtL |]. split; [exact HtR |].
  intros j w' Hf Hw' K K' HK HK' HKK.
  change (Obs w' (splug (FTAppV AL :: K) (closeL ρ γ M)) (splug (FTAppV AR :: K') (closeR ρ γ' M'))).
  apply (HM' j w' Hf Hw').
  - change (styped (wL w') (FTAppV AL :: K) (TAllV (subst_cty (up_vty_vty (σL ρ)) (up_vty_cty (τL ρ)) B))).
    apply ST_TAppV. unfold sLc in HK. rewrite subst_vinst in HK. exact HK.
  - change (styped (wR w') (FTAppV AR :: K') (TAllV (subst_cty (up_vty_vty (σR ρ)) (up_vty_cty (τR ρ)) B))).
    apply ST_TAppV. unfold sRc in HK'. rewrite subst_vinst in HK'. exact HK'.
  - intros i u Hu Hwu T0 T0' (_ & _ & N & N' & -> & -> & HT). cbn [splug fplug].
    eapply obs_expand; [intros Σ; constructor | intros Σ; constructor |].
    destruct (HT AL AR (V A ρ) (V_mono A ρ Hρ)) as (_ & _ & HN).
    apply (HN i u (future_refl _ _) Hwu).
    + exact (eq_ind _ (fun X => styped (wL u) K X) (styped_futureL _ _ _ _ _ _ Hu HK) _ EBL).
    + exact (eq_ind _ (fun X => styped (wR u) K' X) (styped_futureR _ _ _ _ _ _ Hu HK') _ EBR).
    + eapply perp_impl; [| exact (perp_mono _ _ _ _ _ _ _ Hu HKK)].
      intros k0 w0 M0 M0' H0. apply (proj2 V_T_sub _ _ _ _ _ Hsub). exact H0.
Qed.

Lemma compat_tappC Γ M M' B B' :
  sem_c Γ M M' (TAllC B) -> sem_c Γ (TAppC M B') (TAppC M' B') (cinst B B').
Proof.
  intros (Ht & Ht' & HM).
  split; [constructor; [exact I | exact Ht] |]. split; [constructor; [exact I | exact Ht'] |].
  intros ρ Hρ k w Hw γ γ' HG.
  pose proof (close_typedL Γ (TAppC M B') _ ρ k w γ γ' ltac:(constructor; [exact I | exact Ht]) HG) as HtL.
  pose proof (close_typedR Γ (TAppC M' B') _ ρ k w γ γ' ltac:(constructor; [exact I | exact Ht']) HG) as HtR.
  pose proof (HM ρ Hρ k w Hw γ γ' HG) as (_ & _ & HM').
  set (BL := sLc ρ B'). set (BR := sRc ρ B').
  set (ρB := extC ρ BL BR (T B' ρ)).
  pose proof (env_sub_instC ρ B') as Hsub. fold BL BR ρB in Hsub.
  pose proof (sLc_sub _ _ _ _ Hsub B) as EBL. pose proof (sRc_sub _ _ _ _ Hsub B) as EBR.
  change (C (cinst B B') ρ k w (TAppC (closeL ρ γ M) BL) (TAppC (closeR ρ γ' M') BR)).
  split; [exact HtL |]. split; [exact HtR |].
  intros j w' Hf Hw' K K' HK HK' HKK.
  change (Obs w' (splug (FTAppC BL :: K) (closeL ρ γ M)) (splug (FTAppC BR :: K') (closeR ρ γ' M'))).
  apply (HM' j w' Hf Hw').
  - change (styped (wL w') (FTAppC BL :: K) (TAllC (subst_cty (up_cty_vty (σL ρ)) (up_cty_cty (τL ρ)) B))).
    apply ST_TAppC. unfold sLc in HK. rewrite subst_cinst in HK. exact HK.
  - change (styped (wR w') (FTAppC BR :: K') (TAllC (subst_cty (up_cty_vty (σR ρ)) (up_cty_cty (τR ρ)) B))).
    apply ST_TAppC. unfold sRc in HK'. rewrite subst_cinst in HK'. exact HK'.
  - intros i u Hu Hwu T0 T0' (_ & _ & N & N' & -> & -> & HT). cbn [splug fplug].
    eapply obs_expand; [intros Σ; constructor | intros Σ; constructor |].
    destruct (HT BL BR (T B' ρ) (T_mono B' ρ Hρ)) as (_ & _ & HN).
    apply (HN i u (future_refl _ _) Hwu).
    + exact (eq_ind _ (fun X => styped (wL u) K X) (styped_futureL _ _ _ _ _ _ Hu HK) _ EBL).
    + exact (eq_ind _ (fun X => styped (wR u) K' X) (styped_futureR _ _ _ _ _ _ Hu HK') _ EBR).
    + eapply perp_impl; [| exact (perp_mono _ _ _ _ _ _ _ Hu HKK)].
      intros k0 w0 M0 M0' H0. apply (proj2 V_T_sub _ _ _ _ _ Hsub). exact H0.
Qed.

(* ---------- The fundamental property ---------- *)

Lemma fundamental_aux :
  (forall Σ Γ V0 A, FPL ∣ Σ ∣ Γ ⊢v V0 : A -> Σ = [] -> sem_v Γ V0 V0 A) /\
  (forall Σ Γ M B, FPL ∣ Σ ∣ Γ ⊢c M : B -> Σ = [] -> sem_c Γ M M B).
Proof.
  apply typed_ind; intros; subst;
    repeat match goal with H : _ = [] -> _ |- _ => specialize (H eq_refl) end.
  all: first
    [ solve [match goal with H : nth_error [] ?n = _ |- _ => destruct n; discriminate end]
    | solve [eapply compat_var; eassumption]
    | solve [apply compat_true] | solve [apply compat_false]
    | solve [eapply compat_pair; eassumption] | solve [eapply compat_thunk; eassumption]
    | solve [eapply compat_inj; eassumption] | solve [eapply compat_force; eassumption]
    | solve [eapply compat_lam; eassumption] | solve [eapply compat_app; eassumption]
    | solve [eapply compat_tlamV; eassumption] | solve [eapply compat_tappV; eassumption]
    | solve [eapply compat_tlamC; eassumption] | solve [eapply compat_tappC; eassumption]
    | solve [eapply compat_recb; eassumption] | solve [eapply compat_recprod; eassumption]
    | solve [eapply compat_halt; eassumption] | solve [apply compat_err]
    | solve [eapply compat_fix; eassumption] | solve [eapply compat_new; eassumption]
    | solve [eapply compat_recosum; eassumption] ].
Qed.

(* every well-typed FPL source term is related to itself *)
Theorem fundamental :
  (forall Γ V0 A, FPL ∣ [] ∣ Γ ⊢v V0 : A -> sem_v Γ V0 V0 A) /\
  (forall Γ M B, FPL ∣ [] ∣ Γ ⊢c M : B -> sem_c Γ M M B).
Proof.
  split; intros; [eapply (proj1 fundamental_aux) | eapply (proj2 fundamental_aux)]; eauto.
Qed.
