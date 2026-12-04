(* Layer 3: the binary logical relation for L_FPL.

   By mutual induction on FPL types, with ρ assigning to each type variable a pair of
   types and a step-indexed Kripke relation. Every clause first requires both sides to
   be typed over the world's stores, the left at A[σL ρ] and the right at A[σR ρ]:

     V⟦X⟧ρ          = ρ(X)                       (restricted to typed values by the above)
     V⟦𝔹⟧ρ          = equality on booleans
     V⟦A × A'⟧ρ     = componentwise
     V⟦U B̲⟧ρ        = thunks whose bodies are in C⟦B̲⟧ρ
     V⟦Case A⟧ρ     = (σ_c, σ_d) with (c, d) ∈ w, whose relation agrees with V⟦A⟧ρ below k
     V⟦OSum⟧ρ       = (inj σ_c v, inj σ_d v') with (c, d) ∈ w at R, and R(v, v') at every
                      future (j, u) with j < k        ("later": this is where step-indexing
                                                       pays for storing V⟦A⟧ in the world)
     T⟦X̲⟧ρ          = ρ(X̲)                                  (terminal relations)
     T⟦Obs⟧ρ        = halt b ~ halt b
     T⟦A → B̲⟧ρ      = λ's that send V⟦A⟧ρ at future worlds into C⟦B̲⟧ρ
     T⟦∀X. B̲⟧ρ      = Λ's: ∀ A A' R, instances in C⟦B̲⟧(ρ, X ↦ (A, A', R))
     T⟦∀X̲. B̲⟧ρ      = likewise, over terminal relations
     C⟦B̲⟧ρ          = (T⟦B̲⟧ρ)^⊤⊤, typed at B̲[σL ρ] and B̲[σR ρ]

   OSum quantifies over future worlds rather than reading R at one truncated world. As a
   result the stored relations never need to be monotone, and [wf] stays non-recursive.

   Open terms are related (sem_v, sem_c) when both are syntactically typed and every
   closing instance is related. *)

From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Typing OpSem.
From Revive.FreshParam.ClaudeTT Require Export TopTop.
Import ListNotations.

(* ---------- Environments ---------- *)

Record envV : Type := EV { eL : vty; eR : vty; eRel : URel }.
Record envC : Type := EC { cL : cty; cR : cty; cRel : TRel }.
Record env : Type := Env { ρV : nat -> envV; ρC : nat -> envC }.

Definition extV (ρ : env) (A A' : vty) (R : URel) : env :=
  Env (scons (EV A A' R) (ρV ρ)) (ρC ρ).
Definition extC (ρ : env) (B B' : cty) (R : TRel) : env :=
  Env (ρV ρ) (scons (EC B B' R) (ρC ρ)).

Definition env_ok (ρ : env) : Prop :=
  (forall n, umono (eRel (ρV ρ n))) /\ (forall n, tmono (cRel (ρC ρ n))).

Lemma env_ok_extV ρ A A' R : umono R -> env_ok ρ -> env_ok (extV ρ A A' R).
Proof. intros HR [HV HC]. split; [intros [| n]; cbn; auto | exact HC]. Qed.

Lemma env_ok_extC ρ B B' R : tmono R -> env_ok ρ -> env_ok (extC ρ B B' R).
Proof. intros HR [HV HC]. split; [exact HV | intros [| n]; cbn; auto]. Qed.

(* the closing type substitutions of each side *)
Definition σL (ρ : env) : nat -> vty := fun n => eL (ρV ρ n).
Definition σR (ρ : env) : nat -> vty := fun n => eR (ρV ρ n).
Definition τL (ρ : env) : nat -> cty := fun n => cL (ρC ρ n).
Definition τR (ρ : env) : nat -> cty := fun n => cR (ρC ρ n).

Definition sLv (ρ : env) (A : vty) : vty := subst_vty (σL ρ) (τL ρ) A.
Definition sRv (ρ : env) (A : vty) : vty := subst_vty (σR ρ) (τR ρ) A.
Definition sLc (ρ : env) (B : cty) : cty := subst_cty (σL ρ) (τL ρ) B.
Definition sRc (ρ : env) (B : cty) : cty := subst_cty (σR ρ) (τR ρ) B.

(* a stored relation agrees with a uniform one below k *)
Definition agreeU (k : nat) (R : SRel k) (F : URel) : Prop :=
  forall j, j < k -> forall (u : World j) v v', at_ k R j u v v' <-> F j u v v'.

(* ---------- The relation ---------- *)

Fixpoint V (A : vty) (ρ : env) {struct A} : URel := fun k w v v' =>
  tyv (wL w) v (sLv ρ A) /\ tyv (wR w) v' (sRv ρ A) /\
  match A with
  | var_vty n => eRel (ρV ρ n) k w v v'
  | TBool => (v = VTru /\ v' = VTru) \/ (v = VFls /\ v' = VFls)
  | TProd A1 A2 => exists v1 v2 v1' v2',
      v = VPair v1 v2 /\ v' = VPair v1' v2' /\ V A1 ρ k w v1 v1' /\ V A2 ρ k w v2 v2'
  | TU B => exists M M',
      v = VThunk M /\ v' = VThunk M' /\ tt (sLc ρ B) (sRc ρ B) (T B ρ) k w M M'
  | TCase A => exists c d R,
      v = VName c /\ v' = VName d /\ In (c, d, R) (wT w) /\ agreeU k R (V A ρ)
  | TOSum => exists c d R x x',
      v = VInj (VName c) x /\ v' = VInj (VName d) x' /\ In (c, d, R) (wT w) /\
      forall j (u : World j), future w u -> j < k -> at_ k R j u x x'
  end
with T (B : cty) (ρ : env) {struct B} : TRel := fun k w M M' =>
  tyc (wL w) M (sLc ρ B) /\ tyc (wR w) M' (sRc ρ B) /\
  match B with
  | var_cty n => cRel (ρC ρ n) k w M M'
  | TObs => exists b, M = Halt b /\ M' = Halt b /\ (b = VTru \/ b = VFls)
  | TArr A B => exists A0 A0' N N',
      M = Lam A0 N /\ M' = Lam A0' N' /\
      forall j (w' : World j), future w w' -> wf w' ->
        forall v v', V A ρ j w' v v' ->
          tt (sLc ρ B) (sRc ρ B) (T B ρ) j w' (vsubst1 N v) (vsubst1 N' v')
  | TAllV B => exists N N',
      M = TLamV N /\ M' = TLamV N' /\
      forall A A' R, umono R ->
        tt (sLc (extV ρ A A' R) B) (sRc (extV ρ A A' R) B) (T B (extV ρ A A' R))
           k w (tsubstV N A) (tsubstV N' A')
  | TAllC B => exists N N',
      M = TLamC N /\ M' = TLamC N' /\
      forall B0 B0' R, tmono R ->
        tt (sLc (extC ρ B0 B0' R) B) (sRc (extC ρ B0 B0' R) B) (T B (extC ρ B0 B0' R))
           k w (tsubstC N B0) (tsubstC N' B0')
  end.

Definition C (B : cty) (ρ : env) : TRel := tt (sLc ρ B) (sRc ρ B) (T B ρ).

Lemma T_typed B ρ : rtyped (sLc ρ B) (sRc ρ B) (T B ρ).
Proof. intros k w M M' H. destruct B; destruct H as (HL & HR & _); split; assumption. Qed.

Lemma V_typed A ρ k (w : World k) v v' : V A ρ k w v v' -> tyv (wL w) v (sLv ρ A) /\ tyv (wR w) v' (sRv ρ A).
Proof. destruct A; intros (HL & HR & _); split; assumption. Qed.

(* ---------- Monotonicity: downward closed and Kripke ---------- *)

Lemma T_mono B ρ : env_ok ρ -> tmono (T B ρ).
Proof.
  intros [HV HC] k j w w' M M' Hf H.
  destruct B as [n | | A B | B | B]; destruct H as (HL & HR & H);
    (split; [eapply tyc_futureL; eauto |]); (split; [eapply tyc_futureR; eauto |]).
  - eapply HC; eauto.
  - exact H.
  - destruct H as (A0 & A0' & N & N' & -> & -> & H).
    exists A0, A0', N, N'. split; [reflexivity |]. split; [reflexivity |].
    intros i u Hu. apply H. eapply future_trans; eauto.
  - destruct H as (N & N' & -> & -> & H).
    exists N, N'. do 2 (split; [reflexivity |]). intros A A' R HR'.
    eapply tt_mono; [exact Hf | apply H, HR'].
  - destruct H as (N & N' & -> & -> & H).
    exists N, N'. do 2 (split; [reflexivity |]). intros B0 B0' R HR'.
    eapply tt_mono; [exact Hf | apply H, HR'].
Qed.

Lemma V_mono A : forall ρ, env_ok ρ -> umono (V A ρ).
Proof.
  induction A as [n | | A1 IH1 A2 IH2 | B | A IH | ]; intros ρ Hρ k j w w' v v' Hf H;
    destruct H as (HL & HR & H);
    (split; [eapply tyv_futureL; eauto |]); (split; [eapply tyv_futureR; eauto |]).
  - eapply (proj1 Hρ); eauto.
  - exact H.
  - destruct H as (v1 & v2 & v1' & v2' & -> & -> & H1 & H2).
    exists v1, v2, v1', v2'. do 2 (split; [reflexivity |]).
    split; [eapply IH1 | eapply IH2]; eauto.
  - destruct H as (M & M' & -> & -> & H).
    exists M, M'. do 2 (split; [reflexivity |]). eapply tt_mono; eauto.
  - destruct H as (c & d & R & -> & -> & Hin & Ha).
    pose proof Hf as (Hjk & _ & _ & HT).
    destruct (HT _ _ _ Hin) as (R' & Hin' & Ha').
    exists c, d, R'. do 2 (split; [reflexivity |]). split; [exact Hin' |].
    intros i Hi u x x'. rewrite <- (Ha' i Hi u x x'). apply Ha. lia.
  - destruct H as (c & d & R & x & x' & -> & -> & Hin & H).
    pose proof Hf as (Hjk & _ & _ & HT).
    destruct (HT _ _ _ Hin) as (R' & Hin' & Ha').
    exists c, d, R', x, x'. do 2 (split; [reflexivity |]). split; [exact Hin' |].
    intros i u Hu Hi. apply (Ha' i Hi). apply H; [eapply future_trans; eauto | lia].
Qed.

(* ---------- Open terms ---------- *)

Definition closeL (ρ : env) (γ : nat -> vl) (M : cm) : cm := subst_cm (σL ρ) (τL ρ) γ M.
Definition closeR (ρ : env) (γ : nat -> vl) (M : cm) : cm := subst_cm (σR ρ) (τR ρ) γ M.
Definition vcloseL (ρ : env) (γ : nat -> vl) (V : vl) : vl := subst_vl (σL ρ) (τL ρ) γ V.
Definition vcloseR (ρ : env) (γ : nat -> vl) (V : vl) : vl := subst_vl (σR ρ) (τR ρ) γ V.

Definition G (Γ : list vty) (ρ : env) (k : nat) (w : World k) (γ γ' : nat -> vl) : Prop :=
  forall n A, nth_error Γ n = Some A -> V A ρ k w (γ n) (γ' n).

Lemma G_mono Γ ρ k j (w : World k) (w' : World j) γ γ' :
  env_ok ρ -> future w w' -> G Γ ρ k w γ γ' -> G Γ ρ j w' γ γ'.
Proof. intros Hρ Hf HG n A Hn. eapply V_mono; eauto. Qed.

Lemma G_cons Γ ρ k (w : World k) γ γ' A v v' :
  V A ρ k w v v' -> G Γ ρ k w γ γ' -> G (A :: Γ) ρ k w (scons v γ) (scons v' γ').
Proof. intros Hv HG [| n] A0 Hn; cbn in *; [injection Hn as <-; exact Hv | exact (HG _ _ Hn)]. Qed.

Lemma G_okL Γ ρ k (w : World k) γ γ' : G Γ ρ k w γ γ' -> subst_ok FPL (σL ρ) (τL ρ) γ (wL w) Γ [].
Proof. intros HG n A Hn. exact (proj1 (V_typed _ _ _ _ _ _ (HG _ _ Hn))). Qed.

Lemma G_okR Γ ρ k (w : World k) γ γ' : G Γ ρ k w γ γ' -> subst_ok FPL (σR ρ) (τR ρ) γ' (wR w) Γ [].
Proof. intros HG n A Hn. exact (proj2 (V_typed _ _ _ _ _ _ (HG _ _ Hn))). Qed.

Lemma close_typedL Γ M B ρ k (w : World k) γ γ' :
  FPL ∣ [] ∣ Γ ⊢c M : B -> G Γ ρ k w γ γ' -> tyc (wL w) (closeL ρ γ M) (sLc ρ B).
Proof. intros HM HG. exact (proj2 typed_close _ _ _ _ HM eq_refl _ _ _ _ _ (G_okL _ _ _ _ _ _ HG)). Qed.

Lemma close_typedR Γ M B ρ k (w : World k) γ γ' :
  FPL ∣ [] ∣ Γ ⊢c M : B -> G Γ ρ k w γ γ' -> tyc (wR w) (closeR ρ γ' M) (sRc ρ B).
Proof. intros HM HG. exact (proj2 typed_close _ _ _ _ HM eq_refl _ _ _ _ _ (G_okR _ _ _ _ _ _ HG)). Qed.

Lemma vclose_typedL Γ V0 A ρ k (w : World k) γ γ' :
  FPL ∣ [] ∣ Γ ⊢v V0 : A -> G Γ ρ k w γ γ' -> tyv (wL w) (vcloseL ρ γ V0) (sLv ρ A).
Proof. intros HV HG. exact (proj1 typed_close _ _ _ _ HV eq_refl _ _ _ _ _ (G_okL _ _ _ _ _ _ HG)). Qed.

Lemma vclose_typedR Γ V0 A ρ k (w : World k) γ γ' :
  FPL ∣ [] ∣ Γ ⊢v V0 : A -> G Γ ρ k w γ γ' -> tyv (wR w) (vcloseR ρ γ' V0) (sRv ρ A).
Proof. intros HV HG. exact (proj1 typed_close _ _ _ _ HV eq_refl _ _ _ _ _ (G_okR _ _ _ _ _ _ HG)). Qed.

Definition sem_v (Γ : list vty) (V0 V0' : vl) (A : vty) : Prop :=
  FPL ∣ [] ∣ Γ ⊢v V0 : A /\ FPL ∣ [] ∣ Γ ⊢v V0' : A /\
  forall ρ, env_ok ρ -> forall k (w : World k), wf w -> forall γ γ', G Γ ρ k w γ γ' ->
    V A ρ k w (vcloseL ρ γ V0) (vcloseR ρ γ' V0').

Definition sem_c (Γ : list vty) (M M' : cm) (B : cty) : Prop :=
  FPL ∣ [] ∣ Γ ⊢c M : B /\ FPL ∣ [] ∣ Γ ⊢c M' : B /\
  forall ρ, env_ok ρ -> forall k (w : World k), wf w -> forall γ γ', G Γ ρ k w γ γ' ->
    C B ρ k w (closeL ρ γ M) (closeR ρ γ' M').

(* ---------- Compatibility lemmas ---------- *)

Lemma compat_var Γ n A : nth_error Γ n = Some A -> sem_v Γ (var_vl n) (var_vl n) A.
Proof.
  intros Hn. split; [constructor; exact Hn |]. split; [constructor; exact Hn |].
  intros ρ _ k w _ γ γ' HG. exact (HG _ _ Hn).
Qed.

Lemma compat_true Γ : sem_v Γ VTru VTru TBool.
Proof.
  split; [constructor |]. split; [constructor |].
  intros ρ _ k w _ γ γ' _. split; [constructor |]. split; [constructor |]. left. split; reflexivity.
Qed.

Lemma compat_false Γ : sem_v Γ VFls VFls TBool.
Proof.
  split; [constructor |]. split; [constructor |].
  intros ρ _ k w _ γ γ' _. split; [constructor |]. split; [constructor |]. right. split; reflexivity.
Qed.

Lemma compat_pair Γ V1 V1' V2 V2' A1 A2 :
  sem_v Γ V1 V1' A1 -> sem_v Γ V2 V2' A2 -> sem_v Γ (VPair V1 V2) (VPair V1' V2') (TProd A1 A2).
Proof.
  intros (Ht1 & Ht1' & H1) (Ht2 & Ht2' & H2).
  split; [constructor; assumption |]. split; [constructor; assumption |].
  intros ρ Hρ k w Hw γ γ' HG.
  split; [apply (vclose_typedL Γ (VPair V1 V2) _ _ _ _ _ γ'); [constructor |]; assumption |].
  split; [apply (vclose_typedR Γ (VPair V1' V2') _ _ _ _ γ); [constructor |]; assumption |].
  do 4 eexists. do 2 (split; [reflexivity |]). split; [apply H1 | apply H2]; assumption.
Qed.

Lemma compat_thunk Γ M M' B : sem_c Γ M M' B -> sem_v Γ (VThunk M) (VThunk M') (TU B).
Proof.
  intros (Ht & Ht' & HM).
  split; [constructor; assumption |]. split; [constructor; assumption |].
  intros ρ Hρ k w Hw γ γ' HG.
  split; [apply (vclose_typedL Γ (VThunk M) _ _ _ _ _ γ'); [constructor |]; assumption |].
  split; [apply (vclose_typedR Γ (VThunk M') _ _ _ _ γ); [constructor |]; assumption |].
  do 2 eexists. do 2 (split; [reflexivity |]). exact (HM ρ Hρ k w Hw γ γ' HG).
Qed.

Lemma compat_force Γ V0 V0' B : sem_v Γ V0 V0' (TU B) -> sem_c Γ (Force V0) (Force V0') B.
Proof.
  intros (Ht & Ht' & HV).
  split; [constructor; assumption |]. split; [constructor; assumption |].
  intros ρ Hρ k w Hw γ γ' HG.
  pose proof (close_typedL Γ (Force V0) B ρ k w γ γ' ltac:(constructor; assumption) HG) as HtL.
  pose proof (close_typedR Γ (Force V0') B ρ k w γ γ' ltac:(constructor; assumption) HG) as HtR.
  destruct (HV ρ Hρ k w Hw γ γ' HG) as (_ & _ & M & M' & EL & ER & HM).
  unfold closeL, closeR in *. cbn in *. fold (vcloseL ρ γ V0) (vcloseR ρ γ' V0') in *.
  rewrite EL, ER in *.
  eapply tt_expand_l; [intros Σ; constructor | exact HtL |].
  eapply tt_expand_r; [intros Σ; constructor | exact HtR | exact HM].
Qed.

Lemma compat_halt Γ V0 V0' : sem_v Γ V0 V0' TBool -> sem_c Γ (Halt V0) (Halt V0') TObs.
Proof.
  intros (Ht & Ht' & HV).
  split; [constructor; assumption |]. split; [constructor; assumption |].
  intros ρ Hρ k w Hw γ γ' HG. apply tt_unit; [apply T_typed | apply T_mono, Hρ |].
  split; [apply (close_typedL Γ (Halt V0) _ _ _ _ _ γ'); [constructor |]; assumption |].
  split; [apply (close_typedR Γ (Halt V0') _ _ _ _ γ); [constructor |]; assumption |].
  destruct (HV ρ Hρ k w Hw γ γ' HG) as (_ & _ & [[EL ER] | [EL ER]]);
    unfold closeL, closeR; cbn; fold (vcloseL ρ γ V0) (vcloseR ρ γ' V0'); rewrite EL, ER; eauto.
Qed.

Lemma compat_err Γ B : sem_c Γ Err Err B.
Proof.
  split; [constructor; exact I |]. split; [constructor; exact I |].
  intros ρ _ k w _ γ γ' _. apply tt_err.
Qed.

(* the body of a closed λ, instantiated *)
Lemma close_beta σv σc γ M v :
  vsubst1 (subst_cm (up_vl_vty σv) (up_vl_cty σc) (up_vl_vl γ) M) v = subst_cm σv σc (scons v γ) M.
Proof. unfold vsubst1. asimpl. reflexivity. Qed.

Lemma compat_lam Γ A M M' B :
  sem_c (A :: Γ) M M' B -> sem_c Γ (Lam A M) (Lam A M') (TArr A B).
Proof.
  intros (Ht & Ht' & HM).
  split; [constructor; [exact I | assumption] |]. split; [constructor; [exact I | assumption] |].
  intros ρ Hρ k w Hw γ γ' HG. apply tt_unit; [apply T_typed | apply T_mono, Hρ |].
  split; [apply (close_typedL Γ (Lam A M) _ _ _ _ _ γ'); [constructor; [exact I |] |]; assumption |].
  split; [apply (close_typedR Γ (Lam A M') _ _ _ _ γ); [constructor; [exact I |] |]; assumption |].
  unfold closeL, closeR. cbn. do 4 eexists. do 2 (split; [reflexivity |]).
  intros j w' Hf Hw' v v' Hv. rewrite !close_beta.
  apply (HM ρ Hρ j w' Hw'). apply G_cons; [exact Hv | eapply G_mono; eauto].
Qed.

Lemma compat_app Γ M M' V0 V0' A B :
  sem_c Γ M M' (TArr A B) -> sem_v Γ V0 V0' A -> sem_c Γ (App M V0) (App M' V0') B.
Proof.
  intros (HtM & HtM' & HM) (HtV & HtV' & HV).
  split; [econstructor; eassumption |]. split; [econstructor; eassumption |].
  intros ρ Hρ k w Hw γ γ' HG.
  pose proof (close_typedL Γ (App M V0) B ρ k w γ γ' ltac:(econstructor; eassumption) HG) as HtL.
  pose proof (close_typedR Γ (App M' V0') B ρ k w γ γ' ltac:(econstructor; eassumption) HG) as HtR.
  pose proof (HM ρ Hρ k w Hw γ γ' HG) as (_ & _ & HM').
  pose proof (HV ρ Hρ k w Hw γ γ' HG) as HV'.
  unfold closeL, closeR in *. cbn in *. fold (vcloseL ρ γ V0) (vcloseR ρ γ' V0') in *.
  set (v := vcloseL ρ γ V0) in *. set (v' := vcloseR ρ γ' V0') in *.
  split; [exact HtL |]. split; [exact HtR |].
  intros j w' Hf Hw' K K' HK HK' HKK.
  pose proof (V_mono _ _ Hρ _ _ _ _ _ _ Hf HV') as HVj.
  destruct (V_typed _ _ _ _ _ _ HVj) as [Hv Hv'].
  change (Obs w' (splug (FApp v :: K) (subst_cm (σL ρ) (τL ρ) γ M))
                 (splug (FApp v' :: K') (subst_cm (σR ρ) (τR ρ) γ' M'))).
  apply (HM' j w' Hf Hw'); [constructor; assumption | constructor; assumption |].
  intros i u Hu Hwu T0 T0' (_ & _ & A0 & A0' & N & N' & -> & -> & HT). cbn.
  eapply obs_expand; [intros Σ; constructor | intros Σ; constructor |].
  destruct (HT i u (future_refl _ _) Hwu v v' (V_mono _ _ Hρ _ _ _ _ _ _ Hu HVj)) as (_ & _ & HN).
  apply (HN i u (future_refl _ _) Hwu).
  - exact (styped_futureL _ _ _ _ _ _ Hu HK).
  - exact (styped_futureR _ _ _ _ _ _ Hu HK').
  - exact (perp_mono _ _ _ w' u _ _ Hu HKK).
Qed.
