(* Contextual equivalence implies CIU equivalence.

     ciu Γ M M' B̲ : for every store Σ, type substitution τ, closing values γ : Γ[τ] over Σ,
                    and stack K : B̲[τ] ⇒ Obs over Σ, the programs K[M[τ,γ]] and K[M'[τ,γ]]
                    reach the same outcomes.

   The proof peels the CIU data off one piece at a time, each time trading it for a bigger
   context, until a single explicit context at the empty store suffices.

     Γ        induction on Γ: CIU for λx:A.M at Γ' gives CIU for M at A :: Γ', by pushing
              the argument γ 0 onto the stack and taking one β-step.
     τ        free type variables are bounded (fvV and fvC). Induction on the bound: CIU
              for ΛX.M gives CIU for M, by pushing the type τ 0 onto the stack. Once the
              terms are closed, τ acts as the identity.
     K        a stack is a program with one free thunk variable: K[M] ≈ Q[thunk M / x]
              where Q = K[force x].
     Σ        induction on Σ from the right: the last name m of Σ ++ [A] is abstracted to a
              variable (nabC), and Q becomes new A. Q°, which allocates exactly name m.
     Σ = []   the context (λx:U B̲. Q) [thunk [·]] is closed, and contextual equivalence
              gives the same outcome.

   Each step relates the two programs by one deterministic step, so [reaches_step]
   transfers outcomes in both directions. *)

From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OpSem CtxEquiv.
From Revive.FreshParam.ClaudeTT Require Import Typed TopTop LogRel Compat.
Import ListNotations.

(* ---------- Determinism moves outcomes across a step ---------- *)

Lemma steps_inv Σ M Σ'' N :
  ⟨Σ ∣ M⟩ ↦* ⟨Σ'' ∣ N⟩ ->
  (Σ = Σ'' /\ M = N) \/ exists Σ1 M1, ⟨Σ ∣ M⟩ ↦ ⟨Σ1 ∣ M1⟩ /\ ⟨Σ1 ∣ M1⟩ ↦* ⟨Σ'' ∣ N⟩.
Proof. destruct 1; [left; split; reflexivity | right; eauto]. Qed.

Lemma reaches_step Σ M Σ' M' o :
  ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> (reaches Σ M o <-> reaches Σ' M' o).
Proof.
  intros H. split.
  - intros [Σ'' Hs]. destruct (steps_inv _ _ _ _ Hs) as [[_ E] | (Σ1 & M1 & H1 & H2)].
    + subst. exfalso. exact (oterm_stuck _ _ _ _ H).
    + destruct (step_det _ _ _ _ H _ _ H1) as [<- <-]. exists Σ''. exact H2.
  - intros [Σ'' Hs]. exists Σ''. econstructor; eassumption.
Qed.

Lemma step_eq Σ M Σ' N N' : ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ N⟩ -> N = N' -> ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ N'⟩.
Proof. intros H <-. exact H. Qed.

(* ---------- The empty store: an explicit context ---------- *)

(* Q is a program over Σ with a free thunk variable x : U B̲ *)
Definition ciuQ (Σ : list vty) (M M' : cm) (B : cty) : Prop :=
  forall Q, FPL ∣ Σ ∣ [TU B] ⊢c Q : TObs ->
  forall o, reaches Σ (vsubst1 Q (VThunk M)) o <-> reaches Σ (vsubst1 Q (VThunk M')) o.

Lemma ciuQ_nil M M' B : [] ⊢FPL M ≅ M' : B -> ciuQ [] M M' B.
Proof.
  intros (_ & _ & Heq) Q HQ o.
  assert (HC : ctx_typed FPL (CAppR (Lam (TU B) Q) (VCThunk CHole)) [] B).
  { eapply CT_AppR; [constructor; [exact I | exact HQ] | constructor; constructor]. }
  destruct (Heq _ HC) as [Hh He]. cbn in Hh, He.
  rewrite <- (reaches_step _ _ _ _ o (S_Beta [] (TU B) Q (VThunk M))).
  rewrite <- (reaches_step _ _ _ _ o (S_Beta [] (TU B) Q (VThunk M'))).
  destruct o as [b |]; [apply Hh | apply He].
Qed.

(* ---------- Abstracting the last name ---------- *)

(* nabV m d V: at depth d (term binders passed), name m becomes variable d and the free
   variables at or above d move up by one *)
Fixpoint nabV (m d : nat) (V : vl) : vl :=
  match V with
  | var_vl x => if x <? d then var_vl x else var_vl (S x)
  | VTru => VTru
  | VFls => VFls
  | VPair V W => VPair (nabV m d V) (nabV m d W)
  | VThunk M => VThunk (nabC m d M)
  | VInj s V => VInj (nabV m d s) (nabV m d V)
  | VName n => if n =? m then var_vl d else VName n
  end
with nabC (m d : nat) (M : cm) : cm :=
  match M with
  | Force V => Force (nabV m d V)
  | Lam A M => Lam A (nabC m (S d) M)
  | App M V => App (nabC m d M) (nabV m d V)
  | TLamV M => TLamV (nabC m d M)
  | TAppV M A => TAppV (nabC m d M) A
  | TLamC M => TLamC (nabC m d M)
  | TAppC M B => TAppC (nabC m d M) B
  | RecB V M N => RecB (nabV m d V) (nabC m d M) (nabC m d N)
  | RecProd V M => RecProd (nabV m d V) (nabC m (S (S d)) M)
  | Halt V => Halt (nabV m d V)
  | Err => Err
  | Fix B M => Fix B (nabC m (S d) M)
  | New A M => New A (nabC m (S d) M)
  | RecOSum s V M N => RecOSum (nabV m d s) (nabV m d V) (nabC m (S d) M) (nabC m d N)
  end.

Scheme vl_ind_c := Induction for vl Sort Prop
  with cm_ind_c := Induction for cm Sort Prop.
Combined Scheme vl_cm_ind_c from vl_ind_c, cm_ind_c.

Lemma nab_var_typed Σ Γ1 Γ2 A0 n A :
  nth_error (Γ1 ++ Γ2) n = Some A ->
  FPL ∣ Σ ∣ Γ1 ++ TCase A0 :: Γ2 ⊢v (if n <? length Γ1 then var_vl n else var_vl (S n)) : A.
Proof.
  intros H. destruct (n <? length Γ1) eqn:E; constructor.
  - apply Nat.ltb_lt in E. rewrite nth_error_app1 in * by exact E. exact H.
  - apply Nat.ltb_ge in E. rewrite nth_error_app2 in * by lia.
    replace (S n - length Γ1) with (S (n - length Γ1)) by lia. exact H.
Qed.

Lemma nab_typed :
  (forall Σ0 Γ V A, FPL ∣ Σ0 ∣ Γ ⊢v V : A -> forall Σ A0 Γ1 Γ2, Σ0 = Σ ++ [A0] -> Γ = Γ1 ++ Γ2 ->
     FPL ∣ Σ ∣ Γ1 ++ TCase A0 :: Γ2 ⊢v nabV (length Σ) (length Γ1) V : A) /\
  (forall Σ0 Γ M B, FPL ∣ Σ0 ∣ Γ ⊢c M : B -> forall Σ A0 Γ1 Γ2, Σ0 = Σ ++ [A0] -> Γ = Γ1 ++ Γ2 ->
     FPL ∣ Σ ∣ Γ1 ++ TCase A0 :: Γ2 ⊢c nabC (length Σ) (length Γ1) M : B).
Proof.
  apply typed_ind.
  - intros S0 G n A e S A0 G1 G2 -> ->. apply nab_var_typed; assumption.
  - intros. constructor.
  - intros. constructor.
  - intros S0 G V W A A' _ IH1 _ IH2 S A0 G1 G2 E1 E2. cbn. constructor; eauto.
  - intros S0 G M B _ IH S A0 G1 G2 E1 E2. cbn. constructor; eauto.
  - intros S0 G s V A e _ IH1 _ IH2 S A0 G1 G2 E1 E2. cbn. econstructor; eauto.
  - intros S0 G n A e e0 S A0 G1 G2 -> ->. cbn.
    destruct (n =? length S) eqn:E.
    + apply Nat.eqb_eq in E. subst n. rewrite nth_error_app2, Nat.sub_diag in e0 by lia.
      injection e0 as <-. constructor. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
    + apply Nat.eqb_neq in E. constructor; [reflexivity |].
      assert (Hn : n < length (S ++ [A0])) by (apply nth_error_Some; congruence).
      rewrite length_app in Hn. cbn in Hn. rewrite nth_error_app1 in e0 by lia. exact e0.
  - intros S0 G V B _ IH S A0 G1 G2 E1 E2. cbn. constructor; eauto.
  - intros S0 G A M B o _ IH S A0 G1 G2 -> ->. cbn.
    constructor; [assumption |]. apply (IH _ _ (A :: G1) _ eq_refl eq_refl).
  - intros S0 G M V A B _ IH1 _ IH2 S A0 G1 G2 E1 E2. cbn. econstructor; eauto.
  - intros S0 G M B _ IH S A0 G1 G2 -> ->. cbn. constructor.
    specialize (IH (shiftV S) (ren_vty shift id A0) (shiftV G1) (shiftV G2)).
    unfold shiftV in *. rewrite !length_map in IH. rewrite map_app.
    apply IH; rewrite map_app; reflexivity.
  - intros S0 G M B A o _ IH S A0 G1 G2 E1 E2. cbn. constructor; eauto.
  - intros S0 G M B _ IH S A0 G1 G2 -> ->. cbn. constructor.
    specialize (IH (shiftC S) (ren_vty id shift A0) (shiftC G1) (shiftC G2)).
    unfold shiftC in *. rewrite !length_map in IH. rewrite map_app.
    apply IH; rewrite map_app; reflexivity.
  - intros S0 G M B B' o _ IH S A0 G1 G2 E1 E2. cbn. constructor; eauto.
  - intros S0 G V M N B _ IH1 _ IH2 _ IH3 S A0 G1 G2 E1 E2. cbn. constructor; eauto.
  - intros S0 G V M A A' B _ IH1 _ IH2 S A0 G1 G2 -> ->. cbn.
    econstructor; [eauto |]. apply (IH2 _ _ (A' :: A :: G1) _ eq_refl eq_refl).
  - intros S0 G V _ IH S A0 G1 G2 E1 E2. cbn. constructor; eauto.
  - intros. cbn. constructor; assumption.
  - intros S0 G B M o _ IH S A0 G1 G2 -> ->. cbn.
    constructor; [assumption |]. apply (IH _ _ (TU B :: G1) _ eq_refl eq_refl).
  - intros S0 G A M B e _ IH S A0 G1 G2 -> ->. cbn.
    constructor; [assumption |]. apply (IH _ _ (TCase A :: G1) _ eq_refl eq_refl).
  - intros S0 G s V M N A B e _ IH1 _ IH2 _ IH3 _ IH4 S A0 G1 G2 -> ->. cbn.
    econstructor; eauto. apply (IH3 _ _ (A :: G1) _ eq_refl eq_refl).
Qed.

(* σ' agrees with σ around the abstracted slot d, which holds name m *)
Definition nab_ok (m d : nat) (σ σ' : nat -> vl) : Prop :=
  (forall x, x < d -> σ' x = σ x) /\ σ' d = VName m /\ (forall x, d <= x -> σ' (S x) = σ x).

Lemma nab_ok_up m d σ σ' : nab_ok m d σ σ' -> nab_ok m (S d) (up_vl_vl σ) (up_vl_vl σ').
Proof.
  intros (H1 & H2 & H3). split; [| split].
  - intros [| x] Hx; [reflexivity |]. cbv [up_vl_vl scons funcomp]. rewrite H1 by lia. reflexivity.
  - cbv [up_vl_vl scons funcomp]. rewrite H2. reflexivity.
  - intros [| x] Hx; [lia |]. cbv [up_vl_vl scons funcomp]. rewrite H3 by lia. reflexivity.
Qed.

Lemma nab_ok_upV m d σ σ' : nab_ok m d σ σ' -> nab_ok m d (up_vty_vl σ) (up_vty_vl σ').
Proof.
  intros (H1 & H2 & H3). split; [| split]; cbv [up_vty_vl funcomp].
  - intros x Hx. rewrite H1 by lia. reflexivity.
  - rewrite H2. reflexivity.
  - intros x Hx. rewrite H3 by lia. reflexivity.
Qed.

Lemma nab_ok_upC m d σ σ' : nab_ok m d σ σ' -> nab_ok m d (up_cty_vl σ) (up_cty_vl σ').
Proof.
  intros (H1 & H2 & H3). split; [| split]; cbv [up_cty_vl funcomp].
  - intros x Hx. rewrite H1 by lia. reflexivity.
  - rewrite H2. reflexivity.
  - intros x Hx. rewrite H3 by lia. reflexivity.
Qed.

Create HintDb nab.
#[local] Hint Resolve nab_ok_up nab_ok_upV nab_ok_upC : nab.

Lemma nab_subst m :
  (forall V d τv τc σ σ', nab_ok m d σ σ' -> subst_vl τv τc σ' (nabV m d V) = subst_vl τv τc σ V) /\
  (forall M d τv τc σ σ', nab_ok m d σ σ' -> subst_cm τv τc σ' (nabC m d M) = subst_cm τv τc σ M).
Proof.
  apply vl_cm_ind_c; intros; cbn [nabV nabC subst_vl subst_cm]; try (f_equal; eauto with nab; fail).
  - destruct H as (H1 & _ & H3). destruct (n <? d) eqn:E; cbn.
    + apply Nat.ltb_lt in E. apply H1, E.
    + apply Nat.ltb_ge in E. apply H3, E.
  - destruct (n =? m) eqn:E; cbn; [| reflexivity].
    apply Nat.eqb_eq in E. subst. apply H.
Qed.

Lemma ciuQ_snoc Σ A M M' B : ciuQ Σ M M' B -> ciuQ (Σ ++ [A]) M M' B.
Proof.
  intros H Q HQ o.
  assert (HQ' : FPL ∣ Σ ∣ [TU B] ⊢c New A (nabC (length Σ) 0 Q) : TObs).
  { constructor; [reflexivity |].
    exact (proj2 nab_typed _ _ _ _ HQ Σ A [] [TU B] eq_refl eq_refl). }
  assert (Hst : forall F, ⟨Σ ∣ vsubst1 (New A (nabC (length Σ) 0 Q)) F⟩ ↦ ⟨(Σ ++ [A]) ∣ vsubst1 Q F⟩).
  { intros F. unfold vsubst1 at 1. cbn [subst_cm]. rewrite instId'_vty.
    eapply step_eq; [apply S_New |]. unfold vsubst1.
    rewrite substSubst_cm.
    transitivity (subst_cm var_vty var_cty (scons (VName (length Σ)) (scons F var_vl))
                    (nabC (length Σ) 0 Q)).
    - apply ext_cm.
      + intros x. reflexivity.
      + intros x. reflexivity.
      + intros [| [| x]]; cbn; [reflexivity | | reflexivity]. unfold funcomp. asimpl. reflexivity.
    - apply (proj2 (nab_subst _)). split; [intros x Hx; lia | split; [reflexivity | intros x _; reflexivity]]. }
  rewrite <- !(reaches_step _ _ _ _ o (Hst _)). apply H, HQ'.
Qed.

Lemma ciuQ_all M M' B : [] ⊢FPL M ≅ M' : B -> forall Σ, ciuQ Σ M M' B.
Proof.
  intros H Σ. induction Σ as [| A Σ IH] using rev_ind; [apply ciuQ_nil, H | apply ciuQ_snoc, IH].
Qed.

(* ---------- Stacks are programs with a thunk variable ---------- *)

Definition fren (f : frame) : frame :=
  match f with FApp V => FApp (ren_vl id id shift V) | f => f end.

Lemma sren_typed Σ K B A0 : styped Σ K B ->
  forall N, FPL ∣ Σ ∣ [A0] ⊢c N : B -> FPL ∣ Σ ∣ [A0] ⊢c splug (map fren K) N : TObs.
Proof.
  induction 1; intros N HN; cbn; [exact HN | ..]; apply IHstyped.
  - econstructor; [exact HN | apply typed_wk, H].
  - constructor; [exact I | exact HN].
  - constructor; [exact I | exact HN].
Qed.

Lemma sren_subst K F : forall N,
  vsubst1 (splug (map fren K) N) F = splug K (vsubst1 N F).
Proof.
  induction K as [| f K IH]; intros N; [reflexivity |]. cbn [map splug]. rewrite IH. f_equal.
  destruct f; cbn [fren fplug]; unfold vsubst1; cbn [subst_cm]; f_equal; asimpl; reflexivity.
Qed.

Definition ciu0 (M M' : cm) (B : cty) : Prop :=
  forall Σ K, styped Σ K B -> forall o, reaches Σ (splug K M) o <-> reaches Σ (splug K M') o.

Lemma ciu0_of M M' B : [] ⊢FPL M ≅ M' : B -> ciu0 M M' B.
Proof.
  intros H Σ K HK o.
  pose proof (ciuQ_all _ _ _ H Σ (splug (map fren K) (Force (var_vl 0)))) as HQ.
  rewrite !sren_subst in HQ.
  rewrite <- (reaches_step _ _ _ _ o (splug_step K _ _ _ _ (S_Force Σ M))).
  rewrite <- (reaches_step _ _ _ _ o (splug_step K _ _ _ _ (S_Force Σ M'))).
  apply HQ. apply (sren_typed _ _ _ _ HK). do 2 constructor. reflexivity.
Qed.

(* ---------- Free type variables ---------- *)

(* fv_* true counts value-type variables, fv_* false computation-type variables:
   every free variable of that kind is below the bound *)
Fixpoint fv_vty (b : bool) (A : vty) : nat :=
  match A with
  | var_vty i => if b then S i else 0
  | TBool => 0
  | TProd A A' => max (fv_vty b A) (fv_vty b A')
  | TU B => fv_cty b B
  | TCase A => fv_vty b A
  | TOSum => 0
  end
with fv_cty (b : bool) (B : cty) : nat :=
  match B with
  | var_cty i => if b then 0 else S i
  | TObs => 0
  | TArr A B => max (fv_vty b A) (fv_cty b B)
  | TAllV B => if b then pred (fv_cty b B) else fv_cty b B
  | TAllC B => if b then fv_cty b B else pred (fv_cty b B)
  end.

Fixpoint fv_vl (b : bool) (V : vl) : nat :=
  match V with
  | var_vl _ | VTru | VFls | VName _ => 0
  | VPair V W => max (fv_vl b V) (fv_vl b W)
  | VThunk M => fv_cm b M
  | VInj s V => max (fv_vl b s) (fv_vl b V)
  end
with fv_cm (b : bool) (M : cm) : nat :=
  match M with
  | Force V => fv_vl b V
  | Lam A M => max (fv_vty b A) (fv_cm b M)
  | App M V => max (fv_cm b M) (fv_vl b V)
  | TLamV M => if b then pred (fv_cm b M) else fv_cm b M
  | TAppV M A => max (fv_cm b M) (fv_vty b A)
  | TLamC M => if b then fv_cm b M else pred (fv_cm b M)
  | TAppC M B => max (fv_cm b M) (fv_cty b B)
  | RecB V M N => max (fv_vl b V) (max (fv_cm b M) (fv_cm b N))
  | RecProd V M => max (fv_vl b V) (fv_cm b M)
  | Halt V => fv_vl b V
  | Err => 0
  | Fix B M => max (fv_cty b B) (fv_cm b M)
  | New A M => max (fv_vty b A) (fv_cm b M)
  | RecOSum s V M N => max (max (fv_vl b s) (fv_vl b V)) (max (fv_cm b M) (fv_cm b N))
  end.

Definition agr {X} (n : nat) (f g : nat -> X) : Prop := forall i, i < n -> f i = g i.

Lemma agr_le {X} n m (f g : nat -> X) : agr n f g -> m <= n -> agr m f g.
Proof. intros H Hm i Hi. apply H. lia. Qed.

Lemma agr_up_vty_vty n f g : agr n f g -> agr (S n) (up_vty_vty f) (up_vty_vty g).
Proof. intros H [| i] Hi; [reflexivity |]. cbv [up_vty_vty scons funcomp]. rewrite H by lia. reflexivity. Qed.
Lemma agr_up_cty_cty n f g : agr n f g -> agr (S n) (up_cty_cty f) (up_cty_cty g).
Proof. intros H [| i] Hi; [reflexivity |]. cbv [up_cty_cty scons funcomp]. rewrite H by lia. reflexivity. Qed.
Lemma agr_up_vl_vl n f g : agr n f g -> agr (S n) (up_vl_vl f) (up_vl_vl g).
Proof. intros H [| i] Hi; [reflexivity |]. cbv [up_vl_vl scons funcomp]. rewrite H by lia. reflexivity. Qed.
Lemma agr_up_vty_cty n f g : agr n f g -> agr n (up_vty_cty f) (up_vty_cty g).
Proof. intros H i Hi. cbv [up_vty_cty funcomp]. rewrite H by exact Hi. reflexivity. Qed.
Lemma agr_up_cty_vty n f g : agr n f g -> agr n (up_cty_vty f) (up_cty_vty g).
Proof. intros H i Hi. cbv [up_cty_vty funcomp]. rewrite H by exact Hi. reflexivity. Qed.
Lemma agr_up_vl_vty n f g : agr n f g -> agr n (up_vl_vty f) (up_vl_vty g).
Proof. intros H i Hi. cbv [up_vl_vty funcomp]. rewrite H by exact Hi. reflexivity. Qed.
Lemma agr_up_vl_cty n f g : agr n f g -> agr n (up_vl_cty f) (up_vl_cty g).
Proof. intros H i Hi. cbv [up_vl_cty funcomp]. rewrite H by exact Hi. reflexivity. Qed.
Lemma agr_up_vty_vl n f g : agr n f g -> agr n (up_vty_vl f) (up_vty_vl g).
Proof. intros H i Hi. cbv [up_vty_vl funcomp]. rewrite H by exact Hi. reflexivity. Qed.
Lemma agr_up_cty_vl n f g : agr n f g -> agr n (up_cty_vl f) (up_cty_vl g).
Proof. intros H i Hi. cbv [up_cty_vl funcomp]. rewrite H by exact Hi. reflexivity. Qed.

Ltac agr_core :=
  first
  [ match goal with H : agr _ ?f ?g |- agr _ ?f ?g => exact H end
  | apply agr_up_vty_vty; agr_core | apply agr_up_cty_cty; agr_core | apply agr_up_vl_vl; agr_core
  | apply agr_up_vty_cty; agr_core | apply agr_up_cty_vty; agr_core
  | apply agr_up_vl_vty; agr_core | apply agr_up_vl_cty; agr_core
  | apply agr_up_vty_vl; agr_core | apply agr_up_cty_vl; agr_core ].

Ltac agr_tac := eapply agr_le; [agr_core | cbn [length] in *; lia].

Ltac use_ih := match goal with IH : _ |- _ => solve [apply IH; agr_tac] end.

Lemma fv_ext_ty :
  (forall A τv τc τv' τc', agr (fv_vty true A) τv τv' -> agr (fv_vty false A) τc τc' ->
     subst_vty τv τc A = subst_vty τv' τc' A) /\
  (forall B τv τc τv' τc', agr (fv_cty true B) τv τv' -> agr (fv_cty false B) τc τc' ->
     subst_cty τv τc B = subst_cty τv' τc' B).
Proof.
  apply vty_cty_ind; intros; cbn in *;
    first [reflexivity | solve [apply H; lia] | solve [apply H0; lia] | f_equal; use_ih].
Qed.

Lemma fv_ext_tm :
  (forall V τv τc τv' τc' σ, agr (fv_vl true V) τv τv' -> agr (fv_vl false V) τc τc' ->
     subst_vl τv τc σ V = subst_vl τv' τc' σ V) /\
  (forall M τv τc τv' τc' σ, agr (fv_cm true M) τv τv' -> agr (fv_cm false M) τc τc' ->
     subst_cm τv τc σ M = subst_cm τv' τc' σ M).
Proof.
  apply vl_cm_ind_c; intros; cbn in *; try reflexivity; f_equal;
    first [ solve [apply (proj1 fv_ext_ty); agr_tac] | solve [apply (proj2 fv_ext_ty); agr_tac]
          | use_ih ].
Qed.

Lemma closed_cm M τv τc : fv_cm true M <= 0 -> fv_cm false M <= 0 -> subst_cm τv τc var_vl M = M.
Proof.
  intros H1 H2. rewrite (proj2 fv_ext_tm M τv τc var_vty var_cty var_vl).
  - apply instId'_cm.
  - intros i Hi. lia.
  - intros i Hi. lia.
Qed.

Lemma closed_cty B τv τc : fv_cty true B <= 0 -> fv_cty false B <= 0 -> subst_cty τv τc B = B.
Proof.
  intros H1 H2. rewrite (proj2 fv_ext_ty B τv τc var_vty var_cty).
  - apply instId'_cty.
  - intros i Hi. lia.
  - intros i Hi. lia.
Qed.

(* free term variables of a typed term lie in its context *)
Lemma typed_ext :
  (forall Σ Γ V A, FPL ∣ Σ ∣ Γ ⊢v V : A -> forall τv τc σ σ', agr (length Γ) σ σ' ->
     subst_vl τv τc σ V = subst_vl τv τc σ' V) /\
  (forall Σ Γ M B, FPL ∣ Σ ∣ Γ ⊢c M : B -> forall τv τc σ σ', agr (length Γ) σ σ' ->
     subst_cm τv τc σ M = subst_cm τv τc σ' M).
Proof.
  apply typed_ind;
    [intros Σ Γ n A e τv τc σ σ' H; cbn; apply H, nth_error_Some; congruence | ..];
    intros; cbn; unfold shiftV, shiftC in *; rewrite ?length_map in *; try reflexivity; f_equal; use_ih.
Qed.

(* ---------- Closing the type variables ---------- *)

Definition ciuT (M M' : cm) (B : cty) : Prop :=
  forall Σ τv τc K, styped Σ K (subst_cty τv τc B) ->
  forall o, reaches Σ (splug K (subst_cm τv τc var_vl M)) o <->
            reaches Σ (splug K (subst_cm τv τc var_vl M')) o.

Lemma vinst_up τv τc B :
  vinst (subst_cty (up_vty_vty (fun i => τv (S i))) (up_vty_cty τc) B) (τv 0) = subst_cty τv τc B.
Proof.
  unfold vinst. rewrite compSubstSubst_cty with (theta_vty := τv) (theta_cty := τc); [reflexivity | ..].
  - intros [| n]; [reflexivity |]. cbn. unfold funcomp. asimpl. reflexivity.
  - intros n. cbn. unfold funcomp. asimpl. reflexivity.
Qed.

Lemma cinst_up τv τc B :
  cinst (subst_cty (up_cty_vty τv) (up_cty_cty (fun i => τc (S i))) B) (τc 0) = subst_cty τv τc B.
Proof.
  unfold cinst. rewrite compSubstSubst_cty with (theta_vty := τv) (theta_cty := τc); [reflexivity | ..].
  - intros n. cbn. unfold funcomp. asimpl. reflexivity.
  - intros [| n]; [reflexivity |]. cbn. unfold funcomp. asimpl. reflexivity.
Qed.

Lemma ciuT_of n : forall k M M' B,
  fv_cm true M <= n -> fv_cm true M' <= n -> fv_cty true B <= n ->
  fv_cm false M <= k -> fv_cm false M' <= k -> fv_cty false B <= k ->
  [] ⊢FPL M ≅ M' : B -> ciuT M M' B.
Proof.
  induction n as [| n IHn]; intros k; [induction k as [| k IHk] |];
    intros M M' B H1 H2 H3 H4 H5 H6 Heq Σ τv τc K HK o.
  - rewrite closed_cty in HK by lia. rewrite !closed_cm by lia.
    exact (ciu0_of _ _ _ Heq Σ K HK o).
  - assert (Heq' : [] ⊢FPL TLamC M ≅ TLamC M' : TAllC B).
    { exact (ctx_equiv_cong _ _ _ _ _ (CTLamC CHole) [] (TAllC B) Heq (CT_TLamC FPL [] B CHole [] B (CT_Hole FPL [] B))). }
    specialize (IHk (TLamC M) (TLamC M') (TAllC B) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia)
                  ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia) Heq' Σ τv (fun i => τc (S i))
                  (FTAppC (τc 0) :: K)).
    rewrite <- (close_tbetaC τv (fun i => τc (S i)) var_vl M (τc 0) τv τc) by (intros [| i]; reflexivity).
    rewrite <- (close_tbetaC τv (fun i => τc (S i)) var_vl M' (τc 0) τv τc) by (intros [| i]; reflexivity).
    rewrite <- (reaches_step _ _ _ _ o (splug_step K _ _ _ _ (S_BetaC Σ _ (τc 0)))).
    rewrite <- (reaches_step _ _ _ _ o (splug_step K _ _ _ _ (S_BetaC Σ _ (τc 0)))).
    apply IHk. constructor. rewrite cinst_up. exact HK.
  - assert (Heq' : [] ⊢FPL TLamV M ≅ TLamV M' : TAllV B).
    { exact (ctx_equiv_cong _ _ _ _ _ (CTLamV CHole) [] (TAllV B) Heq (CT_TLamV FPL [] B CHole [] B (CT_Hole FPL [] B))). }
    specialize (IHn k (TLamV M) (TLamV M') (TAllV B) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia)
                  ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia) Heq' Σ (fun i => τv (S i)) τc
                  (FTAppV (τv 0) :: K)).
    rewrite <- (close_tbetaV (fun i => τv (S i)) τc var_vl M (τv 0) τv τc) by (intros [| i]; reflexivity).
    rewrite <- (close_tbetaV (fun i => τv (S i)) τc var_vl M' (τv 0) τv τc) by (intros [| i]; reflexivity).
    rewrite <- (reaches_step _ _ _ _ o (splug_step K _ _ _ _ (S_BetaV Σ _ (τv 0)))).
    rewrite <- (reaches_step _ _ _ _ o (splug_step K _ _ _ _ (S_BetaV Σ _ (τv 0)))).
    apply IHn. constructor. rewrite vinst_up. exact HK.
Qed.

(* ---------- CIU ---------- *)

(* closed instances of uses: for every store Σ, typed closing substitution over Σ and
   typed stack over Σ, both sides reach the same outcomes. The substitution and stack may
   mention the names in Σ. *)
Definition ciu (Γ : list vty) (M M' : cm) (B : cty) : Prop :=
  forall Σ τv τc γ K, subst_ok FPL τv τc γ Σ Γ [] -> styped Σ K (subst_cty τv τc B) ->
    forall o, reaches Σ (splug K (subst_cm τv τc γ M)) o <->
              reaches Σ (splug K (subst_cm τv τc γ M')) o.

Lemma beta_eta τv τc γ M :
  vsubst1 (subst_cm (up_vl_vty τv) (up_vl_cty τc) (up_vl_vl (fun i => γ (S i))) M) (γ 0)
  = subst_cm τv τc γ M.
Proof.
  rewrite close_beta. apply ext_cm; [intros x; reflexivity | intros x; reflexivity |].
  intros [| x]; reflexivity.
Qed.

Theorem ctx_equiv_ciu Γ : forall M M' B, Γ ⊢FPL M ≅ M' : B -> ciu Γ M M' B.
Proof.
  induction Γ as [| A Γ IH]; intros M M' B Heq Σ τv τc γ K Hγ HK o.
  - pose proof Heq as (HM & HM' & _).
    rewrite (proj2 typed_ext _ _ _ _ HM τv τc γ var_vl), (proj2 typed_ext _ _ _ _ HM' τv τc γ var_vl)
      by (intros i Hi; cbn in Hi; lia).
    refine (ciuT_of (max (max (fv_cm true M) (fv_cm true M')) (fv_cty true B))
                    (max (max (fv_cm false M) (fv_cm false M')) (fv_cty false B)) M M' B
                    _ _ _ _ _ _ Heq Σ τv τc K HK o); lia.
  - assert (Heq' : Γ ⊢FPL Lam A M ≅ Lam A M' : TArr A B).
    { exact (ctx_equiv_cong _ _ _ _ _ (CLam A CHole) Γ (TArr A B) Heq (CT_Lam FPL (A :: Γ) B CHole Γ A B I (CT_Hole FPL (A :: Γ) B))). }
    rewrite <- (beta_eta τv τc γ M), <- (beta_eta τv τc γ M').
    rewrite <- (reaches_step _ _ _ _ o (splug_step K _ _ _ _ (S_Beta Σ (subst_vty τv τc A) _ (γ 0)))).
    rewrite <- (reaches_step _ _ _ _ o (splug_step K _ _ _ _ (S_Beta Σ (subst_vty τv τc A) _ (γ 0)))).
    apply (IH _ _ _ Heq' Σ τv τc (fun i => γ (S i)) (FApp (γ 0) :: K)).
    + intros x A' Hx. apply Hγ. exact Hx.
    + constructor; [apply Hγ; reflexivity | exact HK].
Qed.
