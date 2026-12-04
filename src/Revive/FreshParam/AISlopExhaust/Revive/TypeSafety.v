(* Type safety for PL: progress. *)

From Stdlib Require Import List.
Require Import Revive.gen.unscoped Revive.PL Revive.Typing Revive.Semantics.
Import ListNotations.

(* ---------- Canonical forms for closed values ---------- *)

Lemma closed_var x A : ~ nth_error (@nil vty) x = Some A.
Proof. destruct x; discriminate. Qed.

Ltac cf := intros H; inversion H; subst;
  try (exfalso; eapply closed_var; eassumption); eauto.

Lemma cf_zero V : [] ⊢ᵛ V : TZero -> False.
Proof. cf. Qed.

Lemma cf_bool V : [] ⊢ᵛ V : TBool -> V = VTrue \/ V = VFalse.
Proof. cf. Qed.

Lemma cf_nat V : [] ⊢ᵛ V : TNat -> V = VZ \/ exists V', V = VS V'.
Proof. cf. Qed.

Lemma cf_prod V A A' : [] ⊢ᵛ V : TProd A A' -> exists W W', V = Pair W W'.
Proof. cf. Qed.

Lemma cf_U V B : [] ⊢ᵛ V : TU B -> exists M, V = Thunk M.
Proof. cf. Qed.

(* ---------- Progress ---------- *)

Theorem progress M B :
  [] ∣ None ⊢ᶜ M : B -> terminal M \/ exists M', M ↦ M'.
Proof.
  intros H. remember [] as Γ eqn:EΓ. remember None as Δ eqn:EΔ.
  revert EΓ EΔ. induction H; intros EΓ EΔ; subst; try discriminate;
    try (left; exact I).
  - (* rec_B *)
    right. destruct (cf_bool _ H) as [-> | ->]; eexists; apply S_Base; constructor.
  - (* rec_N *)
    right. destruct (cf_nat _ H) as [-> | [V' ->]]; eexists; apply S_Base; constructor.
  - (* rec_× *)
    right. destruct (cf_prod _ _ _ H) as [W [W' ->]]; eexists; apply S_Base; constructor.
  - (* force *)
    right. destruct (cf_U _ _ H) as [M' ->]; eexists; apply S_Base; constructor.
  - (* M V *)
    right. destruct (IHctyped eq_refl eq_refl) as [Ht | [M' Hs]].
    + destruct M; cbn in Ht; try contradiction; inversion H; subst;
        try (exfalso; eapply cf_zero; eassumption);
        eexists; apply S_Base; constructor.
    + eexists; apply S_App; exact Hs.
  - (* M[A] *)
    right. destruct (IHctyped eq_refl eq_refl) as [Ht | [M' Hs]].
    + destruct M; cbn in Ht; try contradiction; inversion H; subst;
        eexists; apply S_Base; constructor.
    + eexists; apply S_TApp; exact Hs.
  - (* M[B̲] *)
    right. destruct (IHctyped eq_refl eq_refl) as [Ht | [M' Hs]].
    + destruct M; cbn in Ht; try contradiction; inversion H; subst;
        eexists; apply S_Base; constructor.
    + eexists; apply S_CApp; exact Hs.
Qed.

(* ---------- Preservation ---------- *)

(* instantiating the type variable just shifted in gives the context back *)
Lemma inst_shiftV Γ A : map (subst_vty (scons A var_vty) var_cty) (shiftV Γ) = Γ.
Proof.
  unfold shiftV. rewrite map_map. rewrite <- (map_id Γ) at 2. apply map_ext; intros B.
  rewrite renSubst_vty. apply idSubst_vty; intros; reflexivity.
Qed.

Lemma inst_shiftC Γ B : map (subst_vty var_vty (scons B var_cty)) (shiftC Γ) = Γ.
Proof.
  unfold shiftC. rewrite map_map. rewrite <- (map_id Γ) at 2. apply map_ext; intros A.
  rewrite renSubst_vty. apply idSubst_vty; intros; reflexivity.
Qed.

Lemma base_preservation Γ Δ M M' B :
  Γ ∣ Δ ⊢ᶜ M : B -> base M M' -> Γ ∣ Δ ⊢ᶜ M' : B.
Proof.
  intros HT HB; destruct HB; inversion HT; subst.
  - (* force (thunk M) *) match goal with H : _ ⊢ᵛ Thunk _ : _ |- _ => inversion H; subst; clear H end. assumption.
  - (* (λx:A. M) V *) match goal with H : _ ∣ _ ⊢ᶜ Lam _ _ : _ |- _ => inversion H; subst; clear H end.
    eapply (proj2 typed_subst); [ eassumption | ].
    intros [|x] C E; cbn in E; [ inversion E; subst; assumption | apply T_Var, E ].
  - (* (ΛX. M)[A] *) match goal with H : _ ∣ _ ⊢ᶜ TLam _ : _ |- _ => inversion H; subst; clear H end.
    match goal with |- _ ∣ _ ⊢ᶜ _ : instV _ ?A => rewrite <- (inst_shiftV Γ A) end.
    apply (proj2 typed_tsubst) with (Δ := None). assumption.
  - (* (ΛX̲. M)[B̲] *) match goal with H : _ ∣ _ ⊢ᶜ CLam _ : _ |- _ => inversion H; subst; clear H end.
    match goal with |- _ ∣ _ ⊢ᶜ _ : instC _ ?B => rewrite <- (inst_shiftC Γ B) end.
    apply (proj2 typed_tsubst) with (Δ := None). assumption.
  - (* rec_B true *) assumption.
  - (* rec_B false *) assumption.
  - (* rec_N z *) assumption.
  - (* rec_N (s V) *) match goal with H : _ ⊢ᵛ VS _ : _ |- _ => inversion H; subst; clear H end.
    eapply (proj2 typed_subst); [ eassumption | ].
    intros [|x] C E; cbn in E.
    + inversion E; subst. apply T_Thunk. constructor; assumption.
    + apply T_Var, E.
  - (* rec_× (V, W) *) match goal with H : _ ⊢ᵛ Pair _ _ : _ |- _ => inversion H; subst; clear H end.
    eapply (proj2 typed_subst); [ eassumption | ].
    intros [|[|x]] C E; cbn in E; [ inversion E; subst; assumption | inversion E; subst; assumption | apply T_Var, E ].
  - (* ℧ V *) match goal with H : _ ∣ _ ⊢ᶜ Err _ : _ |- _ => inversion H; subst; clear H end. constructor.
  - (* ℧ [A] *) match goal with H : _ ∣ _ ⊢ᶜ Err _ : _ |- _ => inversion H; subst; clear H end. constructor.
  - (* ℧ [B̲] *) match goal with H : _ ∣ _ ⊢ᶜ Err _ : _ |- _ => inversion H; subst; clear H end. constructor.
Qed.

Theorem preservation Γ Δ M M' B :
  Γ ∣ Δ ⊢ᶜ M : B -> M ↦ M' -> Γ ∣ Δ ⊢ᶜ M' : B.
Proof.
  intros HT HS; revert Δ B HT; induction HS; intros Δ C HT.
  - eapply base_preservation; eassumption.
  - inversion HT; subst. econstructor; [ apply IHHS; eassumption | eassumption ].
  - inversion HT; subst. constructor. apply IHHS; assumption.
  - inversion HT; subst. constructor. apply IHHS; assumption.
Qed.

Corollary preservation_steps Γ Δ M M' B :
  Γ ∣ Δ ⊢ᶜ M : B -> M ↦* M' -> Γ ∣ Δ ⊢ᶜ M' : B.
Proof. intros HT HS; induction HS; eauto using preservation. Qed.
