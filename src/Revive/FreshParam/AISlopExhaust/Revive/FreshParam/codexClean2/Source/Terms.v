(* The fundamental lemma: every PL-typed term, erased, is related to itself.
     Γ ⊢PL M : B̲,  ρ well formed,  γ ~ γ' at Γ   ⟹   ⟦B̲⟧ρ (γ ⌊M⌋) (γ' ⌊M⌋)
   where γ ~ γ' relates each variable at its type and keeps each side in the domain. *)

From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export Erase.
From Revive.FreshParam.codexClean2.Source Require Export Substitution.
Import ListNotations.

Module Terms (O : OBSERVATIONS).
Module Export SemanticSubstitution := Substitution.Substitution O.


(* At a closed type, domain membership suffices for a closed value to
   be related to itself in any open relational environment. *)
Definition fixed_env := PEnv (fun _ => boolPER) (fun _ => obsC).
Lemma ground_env ρ : req (renv_subst (fun _ => TBool) (fun _ => TObs) ρ) (diag fixed_env).
Proof. split;[split|split;[split|split]];intros n x y;reflexivity. Qed.

Lemma fixN_step n M : UFixN (S n) M ⤳* usubst1 M (UThunk (UFixN n M)).
Proof. econstructor; [constructor | constructor]. Qed.

(* ---------- Related substitutions ---------- *)

Definition Grel (ρ : renv) (Γ : list vty) (γ γ' : nat -> uv) : Prop :=
  forall x A, nth_error Γ x = Some A ->
    tRV (semV A) ρ (γ x) (γ' x) /\ tPV (semV A) (eL ρ) (γ x) (γ x) /\ tPV (semV A) (eR ρ) (γ' x) (γ' x).

Lemma Grel_cons ρ Γ γ γ' A v w :
  Grel ρ Γ γ γ' -> tRV (semV A) ρ v w -> tPV (semV A) (eL ρ) v v -> tPV (semV A) (eR ρ) w w ->
  Grel ρ (A :: Γ) (scons v γ) (scons w γ').
Proof. intros H H1 H2 H3 [|x] B E; cbn in E; [injection E as <-; auto | apply H, E]. Qed.

Lemma Grel_diagL ρ Γ γ γ' : Grel ρ Γ γ γ' -> Grel (diag (eL ρ)) Γ γ γ.
Proof.
  intros H x A E. destruct (H x A E) as (_ & HL & _). cbn.
  split; [apply (tRV_id (semV A)), HL | split; exact HL].
Qed.

Lemma Grel_diagR ρ Γ γ γ' : Grel ρ Γ γ γ' -> Grel (diag (eR ρ)) Γ γ' γ'.
Proof.
  intros H x A E. destruct (H x A E) as (_ & _ & HR). cbn.
  split; [apply (tRV_id (semV A)), HR | split; exact HR].
Qed.

Lemma Grel_shiftV ρ Γ γ γ' P Q R :
  Grel ρ Γ γ γ' -> Grel (rconsV P Q R ρ) (shiftV Γ) γ γ'.
Proof.
  intros H x A' E. unfold shiftV in E. rewrite nth_error_map in E.
  destruct (nth_error Γ x) as [A|] eqn:EA; [| discriminate]. injection E as <-.
  destruct (H x A EA) as (H1 & H2 & H3). cbn.
  split; [apply (shiftV_R A P Q R ρ), H1 | split; [apply (shiftV_P A P (eL ρ)), H2 | apply (shiftV_P A Q (eR ρ)), H3]].
Qed.

Lemma Grel_shiftC ρ Γ γ γ' P Q R :
  Grel ρ Γ γ γ' -> Grel (rconsC P Q R ρ) (shiftC Γ) γ γ'.
Proof.
  intros H x A' E. unfold shiftC in E. rewrite nth_error_map in E.
  destruct (nth_error Γ x) as [A|] eqn:EA; [| discriminate]. injection E as <-.
  destruct (H x A EA) as (H1 & H2 & H3). cbn.
  split; [apply (shiftC_R A P Q R ρ), H1 | split; [apply (shiftC_P A P (eL ρ)), H2 | apply (shiftC_P A Q (eR ρ)), H3]].
Qed.

(* substituting under one and two binders *)
Lemma usubst1_up γ M v : usubst1 (subst_uc (up_uv_uv γ) M) v = subst_uc (scons v γ) M.
Proof.
  unfold usubst1. rewrite substSubst_uc. apply ext_uc. intros [|n]; [reflexivity |].
  unfold up_uv_uv, funcomp. cbn. rewrite renSubst_uv. apply instId'_uv.
Qed.

Lemma usubst2_up γ M v w :
  usubst2 (subst_uc (up_uv_uv (up_uv_uv γ)) M) v w = subst_uc (scons w (scons v γ)) M.
Proof.
  unfold usubst2. rewrite substSubst_uc. apply ext_uc. intros [|[|n]]; [reflexivity | reflexivity |].
  unfold up_uv_uv, funcomp. cbn. rewrite !renSubst_uv. apply instId'_uv.
Qed.

(* ---------- The fundamental lemma ---------- *)

Lemma ustep1 M N : M ⤳ N -> M ⤳* N.
Proof. intros H. econstructor; [exact H | constructor]. Qed.

(* the relation of a computation type is closed under expansion *)
Lemma rc_expand B ρ M N M' N' :
  wf ρ -> M ⤳* N -> M' ⤳* N' -> tPC (semC B) (eL ρ) N N -> tPC (semC B) (eR ρ) N' N' ->
  tRC (semC B) ρ N N' -> tRC (semC B) ρ M M'.
Proof.
  intros Hρ H H' HN HN' HR. apply (closedR_expand _ _ _ _ N _ N' (tRC_closed _ ρ Hρ)); try assumption;
    eapply per_expand; eassumption.
Qed.

Lemma rc_expand1 B ρ M N M' N' :
  wf ρ -> M ⤳ N -> M' ⤳ N' -> tPC (semC B) (eL ρ) N N -> tPC (semC B) (eR ρ) N' N' ->
  tRC (semC B) ρ N N' -> tRC (semC B) ρ M M'.
Proof. intros Hρ H H'. apply rc_expand; [exact Hρ | apply ustep1, H | apply ustep1, H']. Qed.

Lemma diag_domV A η v w : tRV (semV A) (diag η) v w -> tPV (semV A) η v w.
Proof. apply (tRV_id (semV A)). Qed.
Lemma diag_domC B η c d : tRC (semC B) (diag η) c d -> tPC (semC B) η c d.
Proof. apply (tRC_id (semC B)). Qed.

Definition rawC Γ (X Y:uc) B : Prop :=
  forall ρ γ γ', wf ρ -> Grel ρ Γ γ γ' -> tRC (semC B) ρ (subst_uc γ X) (subst_uc γ' Y).
Definition rawV Γ (V W:uv) A : Prop :=
  forall ρ γ γ', wf ρ -> Grel ρ Γ γ γ' -> tRV (semV A) ρ (subst_uv γ V) (subst_uv γ' W).

Lemma closed_value_self G v A : (forall σ, subst_uv σ v = v) ->
  subst_vty (fun _ => TBool) (fun _ => TObs) A = A ->
  (forall η, vdom (tPV (semV A) η) v) -> rawV G v v A.
Proof.
  intros closed type_closed typed ρ γ δ wf related. rewrite !closed.
  rewrite <-type_closed. apply (proj1 sem_subst A).
  apply (tRV_ext (semV A) _ _ (ground_env ρ)), (tRV_id (semV A)), typed.
Qed.

Lemma rawC_dom Γ X Y B ρ γ γ' : rawC Γ X Y B -> wf ρ -> Grel ρ Γ γ γ' ->
  tPC (semC B) (eL ρ) (subst_uc γ X) (subst_uc γ X) /\
  tPC (semC B) (eR ρ) (subst_uc γ' Y) (subst_uc γ' Y).
Proof.
  intros H Hρ HG. split.
  - exact (cdom_l _ _ _ (diag_domC _ _ _ _ (H _ _ _ (wf_diag (eL ρ)) (Grel_diagL _ _ _ _ HG)))).
  - exact (cdom_r _ _ _ (diag_domC _ _ _ _ (H _ _ _ (wf_diag (eR ρ)) (Grel_diagR _ _ _ _ HG)))).
Qed.

Lemma rawV_dom Γ V W A ρ γ γ' : rawV Γ V W A -> wf ρ -> Grel ρ Γ γ γ' ->
  tPV (semV A) (eL ρ) (subst_uv γ V) (subst_uv γ V) /\
  tPV (semV A) (eR ρ) (subst_uv γ' W) (subst_uv γ' W).
Proof.
  intros H Hρ HG. split.
  - exact (vdom_l _ _ _ (diag_domV _ _ _ _ (H _ _ _ (wf_diag (eL ρ)) (Grel_diagL _ _ _ _ HG)))).
  - exact (vdom_r _ _ _ (diag_domV _ _ _ _ (H _ _ _ (wf_diag (eR ρ)) (Grel_diagR _ _ _ _ HG)))).
Qed.

(* ---------- Compatibility ---------- *)

Lemma c_force Γ V W B : rawV Γ V W (TU B) -> rawC Γ (UForce V) (UForce W) B.
Proof.
  intros H ρ γ γ' Hρ HG. cbn. destruct (rawV_dom _ _ _ _ _ _ _ H Hρ HG) as [DL DR].
  pose proof (H ρ γ γ' Hρ HG) as (c & d & E1 & E2 & Hcd).
  rewrite E1 in DL. rewrite E2 in DR.
  destruct DL as (c1 & c2 & F1 & F2 & Hc). injection F1 as <-. injection F2 as <-.
  destruct DR as (d1 & d2 & G1 & G2 & Hd). injection G1 as <-. injection G2 as <-.
  rewrite E1, E2. exact (rc_expand1 B ρ _ _ _ _ Hρ (US_Force c) (US_Force d) Hc Hd Hcd).
Qed.

Lemma c_lam Γ A X Y B : rawC (A :: Γ) X Y B -> rawC Γ (ULam X) (ULam Y) (TArr A B).
Proof.
  intros H ρ γ γ' Hρ HG. cbn. intros v w Hv Hw Hvw.
  pose proof (Grel_cons _ _ _ _ _ _ _ HG Hvw Hv Hw) as HG'.
  destruct (rawC_dom _ _ _ _ _ _ _ H Hρ HG') as [DL DR].
  apply (rc_expand1 B ρ _ _ _ _ Hρ (US_Beta _ _) (US_Beta _ _)); rewrite !usubst1_up; [exact DL | exact DR |].
  exact (H _ _ _ Hρ HG').
Qed.

Lemma c_app Γ X Y V W A B : rawC Γ X Y (TArr A B) -> rawV Γ V W A -> rawC Γ (UApp X V) (UApp Y W) B.
Proof.
  intros HX HV ρ γ γ' Hρ HG. destruct (rawV_dom _ _ _ _ _ _ _ HV Hρ HG) as [DL DR].
  exact (HX ρ γ γ' Hρ HG _ _ DL DR (HV ρ γ γ' Hρ HG)).
Qed.

Lemma c_tlamV Γ X Y B : rawC (shiftV Γ) X Y B -> rawC Γ X Y (TAllV B).
Proof. intros H ρ γ γ' Hρ HG. cbn. intros P Q R HR. apply H; [apply wf_rconsV; assumption | apply Grel_shiftV, HG]. Qed.

Lemma c_tappV Γ X Y B A : rawC Γ X Y (TAllV B) -> rawC Γ X Y (vinst B A).
Proof.
  intros H ρ γ γ' Hρ HG.  apply (sem_vinst B A ρ). pose proof (H ρ γ γ' Hρ HG) as H1. cbn in H1.
  apply H1, (tRV_sat (semV A) ρ Hρ).
Qed.

Lemma c_tlamC Γ X Y B : rawC (shiftC Γ) X Y B -> rawC Γ X Y (TAllC B).
Proof. intros H ρ γ γ' Hρ HG. cbn. intros P Q R HR HC. apply H; [apply wf_rconsC; assumption | apply Grel_shiftC, HG]. Qed.

Lemma c_tappC Γ X Y B B' : rawC Γ X Y (TAllC B) -> rawC Γ X Y (cinst B B').
Proof.
  intros H ρ γ γ' Hρ HG.  apply (sem_cinst B B' ρ). pose proof (H ρ γ γ' Hρ HG) as H1. cbn in H1.
  apply H1; [apply (tRC_sat (semC B') ρ Hρ) | apply (tRC_closed (semC B') ρ Hρ)].
Qed.

Lemma c_recB Γ V W M M' N N' B :
  rawV Γ V W TBool -> rawC Γ M M' B -> rawC Γ N N' B -> rawC Γ (URecB V M N) (URecB W M' N') B.
Proof.
  intros HV HM HN ρ γ γ' Hρ HG. cbn. pose proof (HV ρ γ γ' Hρ HG) as Hb. cbn in Hb.
  destruct Hb as [[E1 E2] | [E1 E2]]; rewrite E1, E2.
  - destruct (rawC_dom _ _ _ _ _ _ _ HM Hρ HG) as [DL DR].
    exact (rc_expand1 B ρ _ _ _ _ Hρ (US_RecT _ _) (US_RecT _ _) DL DR (HM ρ γ γ' Hρ HG)).
  - destruct (rawC_dom _ _ _ _ _ _ _ HN Hρ HG) as [DL DR].
    exact (rc_expand1 B ρ _ _ _ _ Hρ (US_RecF _ _) (US_RecF _ _) DL DR (HN ρ γ γ' Hρ HG)).
Qed.

Lemma c_recProd Γ V W M N A A' B :
  rawV Γ V W (TProd A A') -> rawC (A' :: A :: Γ) M N B -> rawC Γ (URecProd V M) (URecProd W N) B.
Proof.
  intros HV HM ρ γ γ' Hρ HG. cbn. destruct (rawV_dom _ _ _ _ _ _ _ HV Hρ HG) as [DL DR].
  pose proof (HV ρ γ γ' Hρ HG) as (v1 & v2 & w1 & w2 & E1 & E2 & H1 & H2).
  rewrite E1 in DL. rewrite E2 in DR.
  destruct DL as (a1 & a2 & b1 & b2 & F1 & F2 & Ha1 & Ha2). injection F1 as <- <-. injection F2 as <- <-.
  destruct DR as (c1 & c2 & d1 & d2 & G1 & G2 & Hc1 & Hc2). injection G1 as <- <-. injection G2 as <- <-.
  rewrite E1, E2.
  pose proof (Grel_cons _ _ _ _ _ _ _ (Grel_cons _ _ _ _ _ _ _ HG H1 Ha1 Hc1) H2 Ha2 Hc2) as HG'.
  destruct (rawC_dom _ _ _ _ _ _ _ HM Hρ HG') as [DL DR].
  apply (rc_expand1 B ρ _ _ _ _ Hρ (US_RecProd _ _ _) (US_RecProd _ _ _)); rewrite !usubst2_up; [exact DL | exact DR |].
  exact (HM _ _ _ Hρ HG').
Qed.

Lemma c_halt Γ V W : rawV Γ V W TBool -> rawC Γ (UHalt V) (UHalt W) TObs.
Proof.
  intros HV ρ γ γ' Hρ HG. cbn. pose proof (HV ρ γ γ' Hρ HG) as Hb. cbn in Hb.
  destruct Hb as [[E1 E2] | [E1 E2]]; rewrite E1, E2; apply TT_incl; right; right; do 2 eexists;
    (split; [split; [constructor | constructor] |]); (split; [split; [constructor | constructor] |]);
    (split; [discriminate |]); (split; [discriminate |]);
    eexists; (split; [reflexivity | split; [reflexivity |]]);
    first [left; split; reflexivity | right; split; reflexivity].
Qed.

Lemma c_fix Γ B M N : rawC (TU B :: Γ) M N B -> rawC Γ (UFix M) (UFix N) B.
Proof.
  intros H ρ γ γ' Hρ HG. cbn.
  set (ML := subst_uc (up_uv_uv γ) M). set (NR := subst_uc (up_uv_uv γ') N).
  assert (Happ : forall n, tRC (semC B) ρ (UFixN n ML) (UFixN n NR) /\
                           tPC (semC B) (eL ρ) (UFixN n ML) (UFixN n ML) /\
                           tPC (semC B) (eR ρ) (UFixN n NR) (UFixN n NR)).
  { induction n as [| n (H1 & H2 & H3)].
    - split; [| split]; [apply (closedR_fix0 _ _ _ _ _ (tRC_closed _ ρ Hρ)) | |]; apply per_fix0.
    - assert (HG' : Grel ρ (TU B :: Γ) (scons (UThunk (UFixN n ML)) γ) (scons (UThunk (UFixN n NR)) γ')).
      { apply Grel_cons; [exact HG | | |]; cbn; do 2 eexists; (split; [reflexivity | split; [reflexivity |]]);
          first [exact H1 | exact H2 | exact H3]. }
      destruct (rawC_dom _ _ _ _ _ _ _ H Hρ HG') as [DL DR].
      assert (DL' : tPC (semC B) (eL ρ) (usubst1 ML (UThunk (UFixN n ML))) (usubst1 ML (UThunk (UFixN n ML))))
        by (unfold ML; rewrite usubst1_up; exact DL).
      assert (DR' : tPC (semC B) (eR ρ) (usubst1 NR (UThunk (UFixN n NR))) (usubst1 NR (UThunk (UFixN n NR))))
        by (unfold NR; rewrite usubst1_up; exact DR).
      split; [| split].
      + apply (rc_expand B ρ _ _ _ _ Hρ (fixN_step n ML) (fixN_step n NR) DL' DR').
        unfold ML, NR. rewrite !usubst1_up. exact (H _ _ _ Hρ HG').
      + exact (per_expand _ _ _ _ _ (fixN_step n ML) (fixN_step n ML) DL').
      + exact (per_expand _ _ _ _ _ (fixN_step n NR) (fixN_step n NR) DR'). }
  apply (closedR_fix_approx _ _ _ _ _ (tRC_closed _ ρ Hρ)); [| | intros n; apply (Happ n)];
    apply per_fix_approx; intros n; apply (Happ n).
Qed.

Lemma v_pair Γ V V' W W' A A' : rawV Γ V V' A -> rawV Γ W W' A' -> rawV Γ (UPair V W) (UPair V' W') (TProd A A').
Proof.
  intros H1 H2 ρ γ γ' Hρ HG. cbn. do 4 eexists.
  split; [reflexivity | split; [reflexivity | split; [apply H1 | apply H2]; assumption]].
Qed.

Lemma v_thunk Γ M N B : rawC Γ M N B -> rawV Γ (UThunk M) (UThunk N) (TU B).
Proof. intros H ρ γ γ' Hρ HG. cbn. do 2 eexists. split; [reflexivity | split; [reflexivity | apply H; assumption]]. Qed.


Lemma raw_var G i A : nth_error G i=Some A -> rawV G (var_uv i) (var_uv i) A.
Proof. intros T ρ γ δ W Gd. exact (proj1 (Gd _ _ T)). Qed.
Lemma raw_true G : rawV G UTru UTru TBool.
Proof. intros ρ γ δ W Gd;left;auto. Qed.
Lemma raw_false G : rawV G UFls UFls TBool.
Proof. intros ρ γ δ W Gd;right;auto. Qed.
Lemma raw_err G B : rawC G UErr UErr B.
Proof. intros ρ γ δ W Gd;exact (closedR_err _ _ _ (tRC_closed (semC B) ρ W) (per_err _) (per_err _)). Qed.
Lemma raw_rename G D a b g p q B : ren_ok a b g G D -> rawC G p q B ->
 rawC D (ren_uc g p) (ren_uc g q) (ren_cty a b B).
Proof.
 intros E R ρ γ δ W HG;rewrite !renSubst_uc;apply (proj2 sem_ren B);apply R.
 - destruct W as [WV WC];split;intro i;[exact (WV (a i))|exact (WC (b i))].
 - intros i A H;specialize (E i);rewrite H in E. destruct (HG (g i) _ E) as (T & L & K).
   split;[apply (proj1 sem_ren A a b ρ),T|split;apply (sem_renP_V A a b);assumption].
Qed.
Lemma raw_value_rename G D a b g p q A : ren_ok a b g G D -> rawV G p q A ->
 rawV D (ren_uv g p) (ren_uv g q) (ren_vty a b A).
Proof.
 intros E R ρ γ δ W HG;rewrite !renSubst_uv;apply (proj1 sem_ren A);apply R.
 - destruct W as [WV WC];split;intro i;[exact (WV (a i))|exact (WC (b i))].
 - intros i X H;specialize (E i);rewrite H in E. destruct (HG (g i) _ E) as (T & L & K).
   split;[apply (proj1 sem_ren X a b ρ),T|split;apply (sem_renP_V X a b);assumption].
Qed.
Lemma raw_weaken G D g p q A : (forall i,nth_error D (g i)=nth_error G i) -> rawV G p q A ->
 rawV D (ren_uv g p) (ren_uv g q) A.
Proof.
 intros E H;rewrite <-(rinstId'_vty A) at 1;eapply raw_value_rename;[|exact H].
 intro i;rewrite E;destruct (nth_error G i);[cbn;now rewrite rinstId'_vty|reflexivity].
Qed.

Theorem fundamental :
  (forall Σ Γ V A, PL ∣ Σ ∣ Γ ⊢v V : A -> forall ρ γ γ', wf ρ -> Grel ρ Γ γ γ' ->
     tRV (semV A) ρ (subst_uv γ (erv V)) (subst_uv γ' (erv V))) /\
  (forall Σ Γ M B, PL ∣ Σ ∣ Γ ⊢c M : B -> forall ρ γ γ', wf ρ -> Grel ρ Γ γ γ' ->
     tRC (semC B) ρ (subst_uc γ (erc M)) (subst_uc γ' (erc M))).
Proof.
  change ((forall Σ Γ v A, PL ∣ Σ ∣ Γ ⊢v v : A -> rawV Γ (erv v) (erv v) A) /\
          (forall Σ Γ m B, PL ∣ Σ ∣ Γ ⊢c m : B -> rawC Γ (erc m) (erc m) B)).
  apply (typed_ind PL); repeat lazymatch goal with
    | |- rawV _ _ _ _ => fail | |- rawC _ _ _ _ => fail
    | |- forall _, _ => intro end; cbn [erv erc] in *;
    try discriminate;
    first [assumption|solve [eapply raw_var; eassumption]
          |apply raw_true|apply raw_false|apply raw_err
          |solve [apply v_pair; assumption]|solve [apply v_thunk; assumption]
          |solve [apply c_force; assumption]|solve [apply c_lam; assumption]
          |solve [eapply c_app; eassumption]|solve [eapply c_tappV; eassumption]
          |solve [apply c_tlamV; assumption]|solve [eapply c_tappC; eassumption]
          |solve [apply c_tlamC; assumption]|solve [apply c_recB; assumption]
          |solve [eapply c_recProd; eassumption]|solve [apply c_halt; assumption]
          |solve [apply c_fix; assumption]].
Qed.

(* a closed PL computation is in the PER of its type, at every environment *)
Corollary fundamental_closed Σ M B η :
  PL ∣ Σ ∣ [] ⊢c M : B -> tPC (semC B) η (erc M) (erc M).
Proof.
  intros H. apply (tRC_id (semC B)). rewrite <- (instId'_uc (erc M)).
  apply (proj2 fundamental _ _ _ _ H); [apply wf_diag | intros [|x] A E; discriminate].
Qed.

End Terms.
