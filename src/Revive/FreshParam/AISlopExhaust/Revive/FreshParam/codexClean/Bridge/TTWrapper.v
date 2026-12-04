(* Type-directed wrapping converts in both directions between public
   target tests and extensional parametric tests. Both sides may substitute
   different types and values. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate Derived FPLSubst.

From Revive.FreshParam.codexClean.Bridge Require Import WrapperSubst TTSubst TTExists.
From Revive.FreshParam.codexClean.Bridge Require Export TTBoundary.
Section wrapper.
Context `{fplG Σ}.

Definition wrapped_value d A δ ζ ξ V X : iProp Σ :=
  ∃ v w, rv (negb d) A δ (v,w) ∗
    ⌜∀ C K, pure_steps (comp ζ (Wv A V C K)) (comp (push ζ v) K)⌝ ∗
    ⌜∀ C K, pure_steps (comp ξ (Wv A X C K)) (comp (push ξ w) K)⌝.

Definition value_conversion A := ∀ d δ ζ ξ V X,
  rv d A δ (value ζ V,value ξ X) ⊢ wrapped_value d A δ ζ ξ V X.
Definition comp_conversion B := ∀ d δ ζ ξ M N,
  rc d B δ (comp ζ M) (comp ξ N) ⊢
  rc (negb d) B δ (comp ζ (Wc B M)) (comp ξ (Wc B N)).

Lemma convert_atomic_value A :
  (∀ V C K, Wv A V C K = vsubst1 K V) →
  (∀ d δ p, rv d A δ p = rv (negb d) A δ p) → value_conversion A.
Proof.
  intros HW HV d δ ζ ξ V X. iIntros "#H". iExists (value ζ V),(value ξ X).
  iSplit; [rewrite -(HV d); done|]. iSplit; iPureIntro; intros C K; rewrite HW comp_sub1; constructor.
Qed.
Lemma convert_atomic_comp B :
  (∀ M, Wc B M = M) → (∀ d δ M N, rc d B δ M N = rc (negb d) B δ M N) →
  comp_conversion B.
Proof. intros HW HE d δ ζ ξ M N. rewrite !HW -(HE d). done. Qed.

Lemma convert_thunk B : comp_conversion B → value_conversion (TU B).
Proof.
  intros HC d δ ζ ξ V X. iIntros "#H".
  iPoseProof (rv_force with "H") as "#HF".
  iPoseProof (HC d δ ζ ξ (Force V) (Force X) with "HF") as "#HW".
  iExists (value ζ (VThunk (Wc B (Force V)))), (value ξ (VThunk (Wc B (Force X)))).
  iSplit; [iApply (rv_thunk with "HW")|]. iSplit; iPureIntro; intros C K; cbn [Wv]; rewrite comp_sub1; constructor.
Qed.

Lemma rv_prod d A B δ p :
  rv d (TProd A B) δ p ⊣⊢ ∃ a b a' b',
    ⌜p = (VPair a b,VPair a' b')⌝ ∗ rv d A δ (a,a') ∗ rv d B δ (b,b').
Proof. destruct d; reflexivity. Qed.

Lemma convert_pair A B : value_conversion A → value_conversion B → value_conversion (TProd A B).
Proof.
  intros HA HB d δ ζ ξ V X. rewrite rv_prod.
  iDestruct 1 as (v w v' w' Eq) "[#H1 #H2]". injection Eq as HV HX.
  set (ζ2 := push (push ζ v) w). set (ξ2 := push (push ξ v') w').
  iDestruct (HA d δ ζ2 ξ2 (var_vl 1) (var_vl 1) with "H1") as (a a') "(#Ha & %Hal & %Har)".
  iDestruct (HB d δ (push ζ2 a) (push ξ2 a') (var_vl 1) (var_vl 1) with "H2") as (b b') "(#Hb & %Hbl & %Hbr)".
  iExists (VPair a b),(VPair a' b'). iSplit.
  { rewrite rv_prod. iExists _,_,_,_. iFrame "Ha Hb". done. }
  iSplit; iPureIntro; intros C K; cbn [Wv].
  - unfold comp at 1. cbn [subst_cm]. fold (value ζ V). rewrite HV.
    econstructor; [intros; apply S_RecProd|]. rewrite sub_vl2.
    eapply pure_comp; [apply Hal|]. eapply pure_comp; [apply Hbl|].
    change (pure_steps (comp (push (push (push (push ζ v) w) a) b) (subst_cm var_vty var_cty pair_sub K)) (comp (push ζ (VPair a b)) K)).
    rewrite comp_pair. constructor.
  - unfold comp at 1. cbn [subst_cm]. fold (value ξ X). rewrite HX.
    econstructor; [intros; apply S_RecProd|]. rewrite sub_vl2.
    eapply pure_comp; [apply Har|]. eapply pure_comp; [apply Hbr|].
    change (pure_steps (comp (push (push (push (push ξ v') w') a') b') (subst_cm var_vty var_cty pair_sub K)) (comp (push ξ (VPair a' b')) K)).
    rewrite comp_pair. constructor.
Qed.
Lemma convert_arrow A B : value_conversion A → comp_conversion B → comp_conversion (TArr A B).
Proof.
  intros HA HB d δ ζ ξ M N. iIntros "#H". iApply rc_lam. iIntros "!>" (v w) "#Hv".
  rewrite !sub_vl1.
  iDestruct (HA (negb d) δ (push ζ v) (push ξ w) (var_vl 0) (var_vl 0) with "Hv")
    as (a b) "(#Hab & %Hal & %Har)".
  iEval (rewrite Bool.negb_involutive) in "Hab".
  iApply (rc_expand _ _ _ _ _ _ _ (Hal _ _) (Har _ _)).
  iApply (HB d δ (push (push ζ v) a) (push (push ξ w) b)).
  rewrite !comp_arg. iApply (rc_app with "H Hab").
Qed.

Lemma convert_allV B : comp_conversion B → comp_conversion (TAllV B).
Proof.
  intros HB d δ ζ ξ M N. iIntros "#H". iApply rc_tlamV. iIntros "!>" (A A' n m R).
  rewrite !subst_under_lamV.
  iApply (HB d _ (push (typeV ζ A) (VName n)) (push (typeV ξ A') (VName m))).
  fold (app_under M) (app_under N). rewrite !comp_instV.
  iApply (rc_fresh with "H").
Qed.

Lemma convert_allC B : comp_conversion B → comp_conversion (TAllC B).
Proof.
  intros HB d δ ζ ξ M N. iIntros "#H". iApply rc_tlamC. iIntros "!>" (A A' R).
  rewrite !sub_tyC.
  iApply (HB d _ (typeC ζ A) (typeC ξ A')).
  rewrite !comp_instC. iApply (rc_tappC with "H").
Qed.

(* ---------- ∃: the wrapper's lazy repack ---------- *)


(* the repacked contents: thunk (λσ. new σ'. x ← (force p) σ'; ret (W_A x)), p = var_vl 0 *)
Definition wbody A := bind (trV A) (FTy (trV A)) (App (Force (var_vl 2)) (var_vl 0))
                           (Wv A (var_vl 0) (FTy (trV A)) (ret (trV A) (var_vl 0))).
Definition wcontents A := VThunk (Lam (TCase (var_vty 0)) (New (var_vty 0) (wbody A))).
Definition wpack A := VPack (ren_vty (up_ren unscoped.shift) id (exTy (trV A))) (var_vty 0) (wcontents A).
Lemma Wv_ex A V C K : Wv (TEx A) V C K =
  Unpack (exTy (trV A)) C V
    (subst_cm var_vty var_cty (scons (wpack A) (fun n => var_vl (S n))) (ren_cm unscoped.shift id id K)).
Proof. reflexivity. Qed.

Lemma comp_unpack_body ζ P K W v :
  unpack_subst (subst_cm (up_vl_vty (up_vty_vty (WrapperSubst.tv ζ))) (up_vl_cty (up_vty_cty (WrapperSubst.tc ζ)))
                         (up_vl_vl (up_vty_vl (WrapperSubst.val ζ)))
     (subst_cm var_vty var_cty (scons P (fun n => var_vl (S n))) (ren_cm unscoped.shift id id K))) W v
  = comp (push ζ (value (push (typeV ζ W) v) P)) K.
Proof.
  unfold unpack_subst, comp, push, value, typeV. cbn [WrapperSubst.tv WrapperSubst.tc WrapperSubst.val].
  rewrite !substSubst_cm renSubst_cm. apply ext_cm.
  - intros n. unfold funcomp, up_vl_vty, up_vty_vty. cbn. timeout 30 (asimpl; reflexivity).
  - intros n. unfold funcomp, up_vl_cty, up_vty_cty. cbn. timeout 30 (asimpl; reflexivity).
  - intros [|n]; unfold funcomp, up_vl_vl, up_vty_vl; cbn;
      [apply ext_vl; [intros [|m] | intros m | intros [|m]]; cbn; unfold funcomp; try reflexivity;
         timeout 30 (asimpl; reflexivity)
      | timeout 30 (asimpl; reflexivity)].
Qed.

Lemma Wv_ex_steps A ζ V C K B W v : value ζ V = VPack B W v ->
  pure_steps (comp ζ (Wv (TEx A) V C K)) (comp (push ζ (value (push (typeV ζ W) v) (wpack A))) K).
Proof.
  intros E. rewrite Wv_ex. unfold comp at 1. cbn [subst_cm]. fold (value ζ V). rewrite E.
  econstructor; [intros; apply S_Unpack|]. rewrite comp_unpack_body. constructor.
Qed.

Lemma rv_ex_true A δ p : rv true (TEx A) δ p ⊣⊢
  ∃ (R : VR) (B1 B2 W1 W2 : vty) v w, ⌜p = (VPack B1 W1 v, VPack B2 W2 w)⌝ ∗
    tV true (exTy (trV A)) (kconsV R δ) (v,w).
Proof.
  rewrite /rv /tV /=. iSplit.
  - iDestruct 1 as (R B1 B2 W1 W2 v w ->) "[[_ H]|[%Hne _]]"; [|done]. iExists R,B1,B2,W1,W2,v,w. by iFrame "H".
  - iDestruct 1 as (R B1 B2 W1 W2 v w ->) "H". iExists R,B1,B2,W1,W2,v,w. iSplit; [done|]. iLeft. by iFrame "H".
Qed.

Lemma rv_ex_false A δ p : rv false (TEx A) δ p ⊣⊢
  ∃ (R : VR) (B1 B2 W1 W2 : vty) v w, ⌜p = (VPack B1 W1 v, VPack B2 W2 w)⌝ ∗
    □ ∀ n m (Y Y' : cty) (K : KR) (T T' : vty) M M',
      (□ ∀ x y, tV false A (kconsV R δ) (x,y) -∗ TT (λ q, □ K q) (vsubst1 M x) (vsubst1 M' y)) -∗
      TT (λ q, □ K q) (run_contents true v n Y T M) (run_contents true w m Y' T' M').
Proof.
  rewrite /rv /tV /=. iSplit.
  - iDestruct 1 as (R B1 B2 W1 W2 v w ->) "[[%Heq _]|[_ H]]"; [discriminate|]. iExists R,B1,B2,W1,W2,v,w. by iFrame "H".
  - iDestruct 1 as (R B1 B2 W1 W2 v w ->) "H". iExists R,B1,B2,W1,W2,v,w. iSplit; [done|]. iRight. by iFrame "H".
Qed.

Definition ζin ζ W v n := push (push (typeV ζ W) v) (VName n).

(* forcing the repacked contents at a case n allocates σ' and runs the body *)
Lemma run_wcontents A ζ W v n Y T M0 s :
  pure_steps (run s (run_contents true (value (push (typeV ζ W) v) (wcontents A)) n Y T M0))
    (run (TAppCCtx Y :: AppCtx (VThunk (Lam T M0)) :: s) (comp (ζin ζ W v n) (New (var_vty 0) (wbody A)))).
Proof.
  change (run s (run_contents true (value (push (typeV ζ W) v) (wcontents A)) n Y T M0))
    with (run (AppCtx (VName n) :: TAppCCtx Y :: AppCtx (VThunk (Lam T M0)) :: s) (Force (value (push (typeV ζ W) v) (wcontents A)))).
  eapply pure_comp; [apply run_pure, pure_force|].
  change (run (AppCtx (VName n) :: TAppCCtx Y :: AppCtx (VThunk (Lam T M0)) :: s) ?L) with (run (TAppCCtx Y :: AppCtx (VThunk (Lam T M0)) :: s) (App L (VName n))).
  eapply pure_comp; [apply run_pure, pure_beta|].
  match goal with |- pure_steps (run _ ?L) _ =>
    replace L with (comp (ζin ζ W v n) (New (var_vty 0) (wbody A))) by
      (unfold ζin, comp, push, typeV, value; cbn [WrapperSubst.tv WrapperSubst.tc WrapperSubst.val]; symmetry;
       change (vsubst1 ?X (VName n)) with
         (vsubst1 (subst_cm (up_vl_vty (scons W (WrapperSubst.tv ζ))) (up_vl_cty (WrapperSubst.tc ζ))
                     (up_vl_vl (scons v (WrapperSubst.val ζ))) (New (var_vty 0) (wbody A))) (VName n));
       apply sub_vl1) end.
  constructor.
Qed.

(* the wrapped body after allocating σ' = n' *)
Lemma wbody_inst A ζ :
  comp ζ (wbody A) =
  App (TAppC (App (Force (WrapperSubst.val ζ 2)) (WrapperSubst.val ζ 0)) (subst_cty (WrapperSubst.tv ζ) (WrapperSubst.tc ζ) (FTy (trV A))))
      (VThunk (Lam (subst_vty (WrapperSubst.tv ζ) (WrapperSubst.tc ζ) (trV A))
         (subst_cm (up_vl_vty (WrapperSubst.tv ζ)) (up_vl_cty (WrapperSubst.tc ζ)) (up_vl_vl (WrapperSubst.val ζ))
            (Wv A (var_vl 0) (FTy (trV A)) (ret (trV A) (var_vl 0)))))).
Proof. reflexivity. Qed.




(* target contents, wrapped, satisfy the protected continuation law *)
Lemma ex_target_protected A δ R ζ ξ W W' v w :
  value_conversion A →
  tV true (exTy (trV A)) (kconsV R δ) (v,w) ⊢
  □ ∀ n m (Y Y' : cty) (K : KR) (T T' : vty) M M',
    (□ ∀ x y, tV false A (kconsV R δ) (x,y) -∗ TT (λ q, □ K q) (vsubst1 M x) (vsubst1 M' y)) -∗
    TT (λ q, □ K q) (run_contents true (value (push (typeV ζ W) v) (wcontents A)) n Y T M)
                    (run_contents true (value (push (typeV ξ W') w) (wcontents A)) m Y' T' M').
Proof.
  intros HA. rewrite /tV /exTy /=. iDestruct 1 as (Mv Mw Ev) "#Hvw". injection Ev as -> ->.
  iIntros "!>" (n m Y Y2 K T T2 M M2) "#Hk". iIntros "!>" (s t) "#HK".
  iApply (OE_expand _ _ _ _ (run_wcontents _ _ _ _ _ _ _ _ _) (run_wcontents _ _ _ _ _ _ _ _ _)).
  rewrite /comp. cbn [subst_cm]. fold (comp (ζin ζ W (VThunk Mv) n) (wbody A)). fold (comp (ζin ξ W' (VThunk Mw) m) (wbody A)).
  iApply (OE_new_spine _ _ (tV true (var_vty 0) (kconsV R δ))). iIntros (n' m') "#Hnm".
  rewrite !sub_vl1 /wbody /bind. cbn [subst_cm subst_vl WrapperSubst.tv WrapperSubst.tc WrapperSubst.val ζin push typeV scons].
  match goal with |- context [OE (run ?s1 (App (TAppC (App (Force (VThunk Mv)) (VName n')) ?F1) ?k1))
                                (run ?t1 (App (TAppC (App (Force (VThunk Mw)) (VName m')) ?F2) ?k3))] =>
    change (OE (run s1 (App (TAppC (App (Force (VThunk Mv)) (VName n')) F1) k1))
               (run t1 (App (TAppC (App (Force (VThunk Mw)) (VName m')) F2) k3)))
      with (OE (run (AppCtx (VName n') :: TAppCCtx F1 :: AppCtx k1 :: s1) (Force (VThunk Mv)))
               (run (AppCtx (VName m') :: TAppCCtx F2 :: AppCtx k3 :: t1) (Force (VThunk Mw)))) end.
  iApply (OE_expand _ _ _ _ (run_pure _ _ _ (pure_force _)) (run_pure _ _ _ (pure_force _))).
  iApply "Hvw".
  iExists (VName n'), (VName m'), _, _. iSplit; [done|]. iSplit; [iExists n', m'; iSplit; [done|]; iExact "Hnm"|].
  iExists _, _, (under_ret Y Y2 (VThunk (Lam T M)) (VThunk (Lam T2 M2)) K), _, _. iSplit; [done|].
  iExists _, _, _, _. iSplit; [done|]. iSplit.
  - iExists _, _. iSplit; [done|]. iIntros "!>" (s1 t1). iDestruct 1 as (a b s3 t3 E) "[#Hab #Hs3]".
    injection E as -> ->. iDestruct "Hs3" as (s0 t0 E) "#HK0". injection E as -> ->.
    match goal with |- context [OE (run (AppCtx ?x :: ?s1) (Lam ?T1 ?B1)) (run (AppCtx ?y :: ?t1) (Lam ?T2 ?B2))] =>
      change (OE (run (AppCtx x :: s1) (Lam T1 B1)) (run (AppCtx y :: t1) (Lam T2 B2)))
        with (OE (run s1 (App (Lam T1 B1) x)) (run t1 (App (Lam T2 B2) y))) end.
    iApply (OE_expand _ _ _ _ (run_pure _ _ _ (pure_beta _ _ _)) (run_pure _ _ _ (pure_beta _ _ _))).
    rewrite !sub_vl1.
    iEval (rewrite present_kshiftc_V) in "Hab".
    iDestruct (HA true (kconsV R δ) (push (push (ζin ζ W (VThunk Mv) n) (VName n')) a)
                 (push (push (ζin ξ W' (VThunk Mw) m) (VName m')) b) (var_vl 0) (var_vl 0) with "Hab")
      as (ua ub) "(#Hu & %Hul & %Hur)".
    iApply (OE_expand _ _ _ _ (run_pure _ _ _ (Hul (FTy (trV A)) (ret (trV A) (var_vl 0))))
                             (run_pure _ _ _ (Hur (FTy (trV A)) (ret (trV A) (var_vl 0))))).
    rewrite !comp_ret.
    iApply (OE_expand _ _ _ _ (ret_run _ _ _ _ _) (ret_run _ _ _ _ _)).
    change (OE (run s0 (App (Force (VThunk (Lam T M))) ua)) (run t0 (App (Force (VThunk (Lam T2 M2))) ub)))
      with (OE (run (AppCtx ua :: s0) (Force (VThunk (Lam T M)))) (run (AppCtx ub :: t0) (Force (VThunk (Lam T2 M2))))).
    iApply (OE_expand _ _ _ _ (run_pure _ _ _ (pure_force _)) (run_pure _ _ _ (pure_force _))).
    change (OE (run (AppCtx ua :: s0) (Lam T M)) (run (AppCtx ub :: t0) (Lam T2 M2)))
      with (OE (run s0 (App (Lam T M) ua)) (run t0 (App (Lam T2 M2) ub))).
    iApply (OE_expand _ _ _ _ (run_pure _ _ _ (pure_beta _ _ _)) (run_pure _ _ _ (pure_beta _ _ _))).
    iPoseProof ("Hk" with "Hu") as "Ht". iApply "Ht". iExact "HK0".
  - iModIntro. iExists s, t. iSplit; [done|]. iExact "HK".
Qed.

(* the same steps, starting from the thunk's body *)
Lemma run_wcontents_body A ζ W v n Y k s :
  pure_steps (run (AppCtx (VName n) :: TAppCCtx Y :: AppCtx k :: s)
                (comp (push (typeV ζ W) v) (Lam (TCase (var_vty 0)) (New (var_vty 0) (wbody A)))))
    (run (TAppCCtx Y :: AppCtx k :: s) (comp (ζin ζ W v n) (New (var_vty 0) (wbody A)))).
Proof.
  set (ζ1 := push (typeV ζ W) v).
  change (pure_steps (run (TAppCCtx Y :: AppCtx k :: s)
            (App (Lam (subst_vty (WrapperSubst.tv ζ1) (WrapperSubst.tc ζ1) (TCase (var_vty 0)))
                      (subst_cm (up_vl_vty (WrapperSubst.tv ζ1)) (up_vl_cty (WrapperSubst.tc ζ1))
                                (up_vl_vl (WrapperSubst.val ζ1)) (New (var_vty 0) (wbody A)))) (VName n)))
            (run (TAppCCtx Y :: AppCtx k :: s) (comp (ζin ζ W v n) (New (var_vty 0) (wbody A))))).
  eapply pure_comp; [apply run_pure, pure_beta|]. rewrite sub_vl1. constructor.
Qed.

(* protected contents, wrapped, are target contents *)
Lemma ex_protected_target A δ R ζ ξ W W' v w :
  value_conversion A →
  (□ ∀ n m (Y Y2 : cty) (K : KR) (T T2 : vty) M M2,
     (□ ∀ x y, tV false A (kconsV R δ) (x,y) -∗ TT (λ q, □ K q) (vsubst1 M x) (vsubst1 M2 y)) -∗
     TT (λ q, □ K q) (run_contents true v n Y T M) (run_contents true w m Y2 T2 M2)) ⊢
  tV true (exTy (trV A)) (kconsV R δ) (value (push (typeV ζ W) v) (wcontents A), value (push (typeV ξ W') w) (wcontents A)).
Proof.
  intros HA. iIntros "#Hc". rewrite /tV /exTy /=.
  iExists (comp (push (typeV ζ W) v) (Lam (TCase (var_vty 0)) (New (var_vty 0) (wbody A)))),
          (comp (push (typeV ξ W') w) (Lam (TCase (var_vty 0)) (New (var_vty 0) (wbody A)))).
  iSplit; [done|].
  iIntros "!>" (s t). iDestruct 1 as (a b s1 t1 E) "[#Hab Hrest]". injection E as -> ->.
  iDestruct "Hab" as (n m E) "_". injection E as -> ->.
  rewrite /FTy /=. iDestruct "Hrest" as (Y Y2 Rk r r2 E) "Hrest". injection E as -> ->.
  iDestruct "Hrest" as (k k2 s2 t2 E) "[#Hk #HR]". injection E as -> ->.
  iApply (OE_expand _ _ _ _ (run_wcontents_body _ _ _ _ _ _ _ _) (run_wcontents_body _ _ _ _ _ _ _ _)).
  rewrite /comp. cbn [subst_cm].
  iApply (OE_new_spine _ _ (λ _, True)%I). iIntros (n' m') "_".
  rewrite !sub_vl1 /wbody /bind. cbn [subst_cm subst_vl WrapperSubst.tv WrapperSubst.tc WrapperSubst.val ζin push typeV scons].
  iDestruct "Hk" as (Mk Nk E) "#HMk". injection E as -> ->.
  match goal with |- context [OE (run _ (App (TAppC (App (Force v) (VName n')) ?F1) (VThunk (Lam ?T1 ?B1))))
                                (run _ (App (TAppC (App (Force w) (VName m')) ?F2) (VThunk (Lam ?T2 ?B2))))] =>
    iDestruct ("Hc" $! n' m' F1 F2 (under_ret Y Y2 (VThunk Mk) (VThunk Nk) Rk) T1 T2 B1 B2 with "[]") as "#Ht" end.
  - iIntros "!>" (x y) "#Hxy". iIntros "!>" (s3 t3) "#HK3". iDestruct "HK3" as (s0 t0 E) "#HR0".
    injection E as -> ->.
    rewrite !sub_vl1.
    iDestruct (HA false (kconsV R δ) (push (push (ζin ζ W v n) (VName n')) x)
                 (push (push (ζin ξ W' w m) (VName m')) y) (var_vl 0) (var_vl 0) with "Hxy")
      as (ua ub) "(#Hu & %Hul & %Hur)".
    iApply (OE_expand _ _ _ _ (run_pure _ _ _ (Hul (FTy (trV A)) (ret (trV A) (var_vl 0))))
                             (run_pure _ _ _ (Hur (FTy (trV A)) (ret (trV A) (var_vl 0))))).
    rewrite !comp_ret.
    iApply (OE_expand _ _ _ _ (ret_run _ _ _ _ _) (ret_run _ _ _ _ _)).
    change (OE (run s0 (App (Force (VThunk Mk)) ua)) (run t0 (App (Force (VThunk Nk)) ub)))
      with (OE (run (AppCtx ua :: s0) (Force (VThunk Mk))) (run (AppCtx ub :: t0) (Force (VThunk Nk)))).
    iApply (OE_expand _ _ _ _ (run_pure _ _ _ (pure_force _)) (run_pure _ _ _ (pure_force _))).
    iApply "HMk". iExists ua, ub, s0, t0. iSplit; [done|]. iSplit; [|iExact "HR0"].
    rewrite present_kshiftc_V. iExact "Hu".
  - iApply "Ht". iModIntro. iExists s2, t2. iSplit; [done|]. iExact "HR".
Qed.

Lemma convert_ex A : value_conversion A → value_conversion (TEx A).
Proof.
  intros HA d δ ζ ξ V X. destruct d.
  - rewrite rv_ex_true. iDestruct 1 as (R B1 B2 W1 W2 v w Eq) "#Hc". injection Eq as HV HX.
    iExists (value (push (typeV ζ W1) v) (wpack A)), (value (push (typeV ξ W2) w) (wpack A)).
    iSplit; [| iSplit; iPureIntro; intros C K; eapply Wv_ex_steps; eassumption].
    cbn [negb]. rewrite rv_ex_false.
    iExists R, _, _, W1, W2, (value (push (typeV ζ W1) v) (wcontents A)), (value (push (typeV ξ W2) w) (wcontents A)).
    iSplit; [done|]. iApply (ex_target_protected A δ R ζ ξ W1 W2 v w HA with "Hc").
  - rewrite rv_ex_false. iDestruct 1 as (R B1 B2 W1 W2 v w Eq) "#Hc". injection Eq as HV HX.
    iExists (value (push (typeV ζ W1) v) (wpack A)), (value (push (typeV ξ W2) w) (wpack A)).
    iSplit; [| iSplit; iPureIntro; intros C K; eapply Wv_ex_steps; eassumption].
    cbn [negb]. rewrite rv_ex_true.
    iExists R, _, _, W1, W2, (value (push (typeV ζ W1) v) (wcontents A)), (value (push (typeV ξ W2) w) (wcontents A)).
    iSplit; [done|]. iApply (ex_protected_target A δ R ζ ξ W1 W2 v w HA with "Hc").
Qed.

Theorem wrapper_conversion :
  (∀ A, plV A = true → value_conversion A) ∧ (∀ B, plC B = true → comp_conversion B).
Proof.
  apply vty_cty_ind.
  - intros. apply convert_atomic_value; [reflexivity|intros []; reflexivity].
  - intros. apply convert_atomic_value; [reflexivity|intros []; reflexivity].
  - intros A HA B HB Hpl. apply andb_true_iff in Hpl as [H1 H2].
    apply convert_pair; auto.
  - intros B HB Hb. apply convert_thunk,HB,Hb.
  - intros; discriminate.
  - intros; discriminate.
  - intros A HA Hpl. apply convert_ex, HA, Hpl.
  - intros. apply convert_atomic_comp; [reflexivity|intros [];reflexivity].
  - intros. apply convert_atomic_comp; [reflexivity|intros [];reflexivity].
  - intros A HA B HB Hpl. apply andb_true_iff in Hpl as [H1 H2].
    apply convert_arrow; auto.
  - intros B HB Hpl. apply convert_allV,HB,Hpl.
  - intros B HB Hpl. apply convert_allC,HB,Hpl.
Qed.
End wrapper.
Print Assumptions wrapper_conversion.
