(* Typing for the closed configurations the model runs: closed terms over a store,
   stacks, and closing substitutions.

     tyv Σ V A, tyc Σ M B      FPL ∣ Σ ∣ [] ⊢ … : …
     styped Σ K B̲              K takes a computation of type B̲ to a program of type Obs
     typed_close               a source term (Σ = []) closed by a type substitution and a
                               value substitution typed over any store Σ' is typed over Σ'.
                               This differs from Safety.typed_subst, which wants the values
                               typed over the substituted store. *)

From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export Safety.
Import ListNotations.

Definition tyv (Σ : list vty) (V : vl) (A : vty) : Prop := FPL ∣ Σ ∣ [] ⊢v V : A.
Definition tyc (Σ : list vty) (M : cm) (B : cty) : Prop := FPL ∣ Σ ∣ [] ⊢c M : B.

(* ---------- Stacks ---------- *)

Inductive frame : Type :=
| FApp (V : vl)
| FTAppV (A : vty)
| FTAppC (B : cty).

(* innermost frame first *)
Definition stack : Type := list frame.

Definition fplug (f : frame) (M : cm) : cm :=
  match f with
  | FApp V => App M V
  | FTAppV A => TAppV M A
  | FTAppC B => TAppC M B
  end.

Fixpoint splug (K : stack) (M : cm) : cm :=
  match K with
  | [] => M
  | f :: K => splug K (fplug f M)
  end.

Inductive styped (Σ : list vty) : stack -> cty -> Prop :=
| ST_Nil : styped Σ [] TObs
| ST_App V A B K : tyv Σ V A -> styped Σ K B -> styped Σ (FApp V :: K) (TArr A B)
| ST_TAppV A B K : styped Σ K (vinst B A) -> styped Σ (FTAppV A :: K) (TAllV B)
| ST_TAppC B B' K : styped Σ K (cinst B B') -> styped Σ (FTAppC B' :: K) (TAllC B).

Lemma styped_plug Σ K B M : styped Σ K B -> tyc Σ M B -> tyc Σ (splug K M) TObs.
Proof.
  intros HK. revert M. induction HK; intros M HM; cbn; [exact HM | ..]; apply IHHK.
  - econstructor; eassumption.
  - constructor; [exact I | exact HM].
  - constructor; [exact I | exact HM].
Qed.

(* ---------- Store extension ---------- *)

Lemma tyv_store Σ Σ0 V A : tyv Σ V A -> tyv (Σ ++ Σ0) V A.
Proof. intros H. exact (proj1 (typed_store FPL) _ _ _ _ H Σ0). Qed.

Lemma tyc_store Σ Σ0 M B : tyc Σ M B -> tyc (Σ ++ Σ0) M B.
Proof. intros H. exact (proj2 (typed_store FPL) _ _ _ _ H Σ0). Qed.

Lemma styped_store Σ Σ0 K B : styped Σ K B -> styped (Σ ++ Σ0) K B.
Proof. induction 1; constructor; auto using tyv_store. Qed.

(* ---------- Closing substitutions ---------- *)

Lemma typed_close :
  (forall Σ Γ V A, FPL ∣ Σ ∣ Γ ⊢v V : A -> Σ = [] -> forall τv τc σ Σ' Δ,
     subst_ok FPL τv τc σ Σ' Γ Δ -> FPL ∣ Σ' ∣ Δ ⊢v subst_vl τv τc σ V : subst_vty τv τc A) /\
  (forall Σ Γ M B, FPL ∣ Σ ∣ Γ ⊢c M : B -> Σ = [] -> forall τv τc σ Σ' Δ,
     subst_ok FPL τv τc σ Σ' Γ Δ -> FPL ∣ Σ' ∣ Δ ⊢c subst_cm τv τc σ M : subst_cty τv τc B).
Proof.
  apply typed_ind.
  - intros Σ Γ n A e _ τv τc σ Σ' Δ Hs. apply Hs, e.
  - intros. constructor.
  - intros. constructor.
  - intros Σ Γ V W A A' _ IH1 _ IH2 E τv τc σ Σ' Δ Hs. cbn.
    constructor; [apply IH1 | apply IH2]; assumption.
  - intros Σ Γ M B _ IH E τv τc σ Σ' Δ Hs. cbn. constructor. apply IH; assumption.
  - intros Σ Γ s V A e _ IH1 _ IH2 E τv τc σ Σ' Δ Hs. cbn.
    apply (T_Inj _ _ _ _ _ (subst_vty τv τc A)); [exact e | apply IH1 | apply IH2]; assumption.
  - intros Σ Γ n A _ e E. subst. destruct n; discriminate.
  - intros Σ Γ V B _ IH E τv τc σ Σ' Δ Hs. cbn. constructor. apply IH; assumption.
  - intros Σ Γ A M B _ _ IH E τv τc σ Σ' Δ Hs. cbn. rewrite subst_cm_upvl.
    constructor; [exact I |]. apply IH; [exact E | apply subst_ok_cons, Hs].
  - intros Σ Γ M V A B _ IH1 _ IH2 E τv τc σ Σ' Δ Hs. cbn.
    apply (T_App _ _ _ _ _ (subst_vty τv τc A)); [apply IH1 | apply IH2]; assumption.
  - intros Σ Γ M B _ IH E τv τc σ Σ' Δ Hs. cbn. constructor.
    apply IH; [subst; reflexivity | apply subst_ok_shiftV, Hs].
  - intros Σ Γ M B A _ _ IH E τv τc σ Σ' Δ Hs. cbn. rewrite subst_vinst.
    constructor; [exact I | apply IH; assumption].
  - intros Σ Γ M B _ IH E τv τc σ Σ' Δ Hs. cbn. constructor.
    apply IH; [subst; reflexivity | apply subst_ok_shiftC, Hs].
  - intros Σ Γ M B B' _ _ IH E τv τc σ Σ' Δ Hs. cbn. rewrite subst_cinst.
    constructor; [exact I | apply IH; assumption].
  - intros Σ Γ V M N B _ IH1 _ IH2 _ IH3 E τv τc σ Σ' Δ Hs. cbn.
    constructor; [apply IH1 | apply IH2 | apply IH3]; assumption.
  - intros Σ Γ V M A A' B _ IH1 _ IH2 E τv τc σ Σ' Δ Hs. cbn. rewrite !subst_cm_upvl.
    apply (T_RecProd _ _ _ _ _ (subst_vty τv τc A) (subst_vty τv τc A')); [apply IH1; assumption |].
    apply IH2; [exact E | apply subst_ok_cons, subst_ok_cons, Hs].
  - intros Σ Γ V _ IH E τv τc σ Σ' Δ Hs. cbn. constructor. apply IH; assumption.
  - intros. cbn. constructor. exact I.
  - intros Σ Γ B M _ _ IH E τv τc σ Σ' Δ Hs. cbn. rewrite subst_cm_upvl.
    constructor; [exact I |]. apply IH; [exact E |].
    apply (subst_ok_cons _ _ _ _ _ _ _ (TU B)), Hs.
  - intros Σ Γ A M B e _ IH E τv τc σ Σ' Δ Hs. cbn. rewrite subst_cm_upvl.
    constructor; [exact e |]. apply IH; [exact E |].
    apply (subst_ok_cons _ _ _ _ _ _ _ (TCase A)), Hs.
  - intros Σ Γ s V M N A B e _ IH1 _ IH2 _ IH3 _ IH4 E τv τc σ Σ' Δ Hs. cbn. rewrite subst_cm_upvl.
    apply (T_RecOSum _ _ _ _ _ _ _ (subst_vty τv τc A)); [exact e | apply IH1 | apply IH2 | | apply IH4];
      try assumption.
    apply IH3; [exact E | apply subst_ok_cons, Hs].
Qed.
