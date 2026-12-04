(* Typing for PL, over the Autosubst-generated syntax.

   Γ ⊢ᵛ V : A          values
   Γ ∣ Δ ⊢ᶜ M : B̲      computations; Δ is the stack context, empty or one B̲

   Γ : list vty, innermost variable first (var_val 0 is the head of Γ).
   Only App, TApp, CApp pass a nonempty Δ to their head; every other
   computation former requires Δ = None, so Hole occurs only in head position. *)

From Stdlib Require Import List.
Require Import Revive.gen.unscoped Revive.PL.
Import ListNotations.

(* weaken a context under ∀X and under ∀X̲ *)
Definition shiftV (Γ : list vty) : list vty := map (ren_vty shift id) Γ.
Definition shiftC (Γ : list vty) : list vty := map (ren_vty id shift) Γ.

Reserved Notation "Γ ⊢ᵛ V : A" (at level 70, V at next level).
Reserved Notation "Γ ∣ Δ ⊢ᶜ M : B" (at level 70, Δ at next level, M at next level).

Inductive vtyped : list vty -> val -> vty -> Prop :=
| T_Var Γ x A :
    nth_error Γ x = Some A ->
    Γ ⊢ᵛ var_val x : A
| T_True Γ  : Γ ⊢ᵛ VTrue : TBool
| T_False Γ : Γ ⊢ᵛ VFalse : TBool
| T_Z Γ     : Γ ⊢ᵛ VZ : TNat
| T_S Γ V :
    Γ ⊢ᵛ V : TNat ->
    Γ ⊢ᵛ VS V : TNat
| T_Pair Γ V W A A' :
    Γ ⊢ᵛ V : A ->
    Γ ⊢ᵛ W : A' ->
    Γ ⊢ᵛ Pair V W : TProd A A'
| T_Thunk Γ M B :
    Γ ∣ None ⊢ᶜ M : B ->
    Γ ⊢ᵛ Thunk M : TU B

with ctyped : list vty -> option cty -> comp -> cty -> Prop :=
| T_Hole Γ B :
    Γ ∣ Some B ⊢ᶜ Hole : B
| T_Absurd Γ B :                            (* absurd : 0 → B̲ *)
    Γ ∣ None ⊢ᶜ Absurd B : TArr TZero B
| T_RecBool Γ V M N B :
    Γ ⊢ᵛ V : TBool ->
    Γ ∣ None ⊢ᶜ M : B ->
    Γ ∣ None ⊢ᶜ N : B ->
    Γ ∣ None ⊢ᶜ RecBool V M N : B
| T_RecNat Γ V M N B :                       (* rec V {M | N. N'},  N : U B̲ *)
    Γ ⊢ᵛ V : TNat ->
    Γ ∣ None ⊢ᶜ M : B ->
    TU B :: Γ ∣ None ⊢ᶜ N : B ->
    Γ ∣ None ⊢ᶜ RecNat V M N : B
| T_RecProd Γ V M A A' B :                   (* rec_× V {x,y. M},  y = var 0 *)
    Γ ⊢ᵛ V : TProd A A' ->
    A' :: A :: Γ ∣ None ⊢ᶜ M : B ->
    Γ ∣ None ⊢ᶜ RecProd V M : B
| T_Force Γ V B :
    Γ ⊢ᵛ V : TU B ->
    Γ ∣ None ⊢ᶜ Force V : B
| T_HaultB Γ V :
    Γ ⊢ᵛ V : TBool ->
    Γ ∣ None ⊢ᶜ Hault V : TObs
| T_HaultN Γ V :
    Γ ⊢ᵛ V : TNat ->
    Γ ∣ None ⊢ᶜ Hault V : TObs
| T_Err Γ B :                               (* ℧_B̲ : B̲ *)
    Γ ∣ None ⊢ᶜ Err B : B
| T_Lam Γ M A B :
    A :: Γ ∣ None ⊢ᶜ M : B ->
    Γ ∣ None ⊢ᶜ Lam A M : TArr A B
| T_App Γ Δ M V A B :
    Γ ∣ Δ ⊢ᶜ M : TArr A B ->
    Γ ⊢ᵛ V : A ->
    Γ ∣ Δ ⊢ᶜ App M V : B
| T_TLam Γ M B :
    shiftV Γ ∣ None ⊢ᶜ M : B ->
    Γ ∣ None ⊢ᶜ TLam M : TAll B
| T_TApp Γ Δ M A B :
    Γ ∣ Δ ⊢ᶜ M : TAll B ->
    Γ ∣ Δ ⊢ᶜ TApp M A : instV B A
| T_CLam Γ M B :
    shiftC Γ ∣ None ⊢ᶜ M : B ->
    Γ ∣ None ⊢ᶜ CLam M : TCAll B
| T_CApp Γ Δ M B B' :
    Γ ∣ Δ ⊢ᶜ M : TCAll B ->
    Γ ∣ Δ ⊢ᶜ CApp M B' : instC B B'

where "Γ ⊢ᵛ V : A" := (vtyped Γ V A)
and   "Γ ∣ Δ ⊢ᶜ M : B" := (ctyped Γ Δ M B).

(* Γ ∣ x:B̲ ⊢ K : C̲  and  Γ ∣ Δ ⊢ M : B̲  give  Γ ∣ Δ ⊢ K[M] : C̲ *)
Lemma plug_typed Γ Δ K M B C :
  Γ ∣ Some B ⊢ᶜ K : C ->
  Γ ∣ Δ ⊢ᶜ M : B ->
  Γ ∣ Δ ⊢ᶜ plug K M : C.
Proof.
  intros HK HM. remember (Some B) as S eqn:E.
  induction HK; inversion E; subst; cbn; try assumption;
    econstructor; eauto.
Qed.

(* ---------- Renaming type variables preserves typing ---------- *)

Scheme vtyped_mut := Induction for vtyped Sort Prop
  with ctyped_mut := Induction for ctyped Sort Prop.
Combined Scheme typed_mut from vtyped_mut, ctyped_mut.

(* under one or two term binders the term renaming is id lifted, which is id pointwise *)
Lemma ren_comp_up_id ξv ξc M :
  ren_comp (upRen_val_vty ξv) (upRen_val_cty ξc) (upRen_val_val id) M = ren_comp ξv ξc id M.
Proof. apply extRen_comp; intros [|]; reflexivity. Qed.

Lemma ren_comp_up2_id ξv ξc M :
  ren_comp (upRen_val_vty (upRen_val_vty ξv)) (upRen_val_cty (upRen_val_cty ξc))
           (upRen_val_val (upRen_val_val id)) M = ren_comp ξv ξc id M.
Proof. apply extRen_comp; intros [|[|]]; reflexivity. Qed.

(* shifting the context commutes with renaming *)
Lemma shiftV_tren ξv ξc Γ :
  map (ren_vty (up_ren ξv) ξc) (shiftV Γ) = shiftV (map (ren_vty ξv ξc) Γ).
Proof.
  unfold shiftV. rewrite !map_map. apply map_ext; intros A.
  rewrite !renRen_vty. apply extRen_vty; intros; reflexivity.
Qed.

Lemma shiftC_tren ξv ξc Γ :
  map (ren_vty ξv (up_ren ξc)) (shiftC Γ) = shiftC (map (ren_vty ξv ξc) Γ).
Proof.
  unfold shiftC. rewrite !map_map. apply map_ext; intros A.
  rewrite !renRen_vty. apply extRen_vty; intros; reflexivity.
Qed.

(* instantiation commutes with renaming *)
Lemma instV_tren ξv ξc B A :
  ren_cty ξv ξc (instV B A) = instV (ren_cty (up_ren ξv) ξc B) (ren_vty ξv ξc A).
Proof.
  unfold instV. rewrite substRen_cty, renSubst_cty. apply ext_cty; intros [|]; reflexivity.
Qed.

Lemma instC_tren ξv ξc B B' :
  ren_cty ξv ξc (instC B B') = instC (ren_cty ξv (up_ren ξc) B) (ren_cty ξv ξc B').
Proof.
  unfold instC. rewrite substRen_cty, renSubst_cty. apply ext_cty; intros [|]; reflexivity.
Qed.

Lemma ren_FTy ξv ξc A : ren_cty ξv ξc (FTy A) = FTy (ren_vty ξv ξc A).
Proof.
  unfold FTy. cbn. f_equal. f_equal. f_equal. f_equal.
  rewrite !renRen_vty. apply extRen_vty; intros; reflexivity.
Qed.

Lemma typed_tren :
  (forall Γ V A, Γ ⊢ᵛ V : A -> forall ξv ξc,
     map (ren_vty ξv ξc) Γ ⊢ᵛ ren_val ξv ξc id V : ren_vty ξv ξc A) /\
  (forall Γ Δ M B, Γ ∣ Δ ⊢ᶜ M : B -> forall ξv ξc,
     map (ren_vty ξv ξc) Γ ∣ option_map (ren_cty ξv ξc) Δ ⊢ᶜ ren_comp ξv ξc id M : ren_cty ξv ξc B).
Proof.
  apply typed_mut; intros; cbn.
  - (* var *) apply T_Var. cbv [id Datatypes.id]. rewrite nth_error_map, e. reflexivity.
  - (* true *) constructor.
  - (* false *) constructor.
  - (* z *) constructor.
  - (* s *) constructor; apply H.
  - (* pair *) constructor; [ apply H | apply H0 ].
  - (* thunk *) constructor; apply H.
  - (* hole *) constructor.
  - (* absurd *) constructor.
  - (* rec_B *) constructor; [ apply H | apply H0 | apply H1 ].
  - (* rec_N *) constructor; [ apply H | apply H0 | ]. rewrite ren_comp_up_id. apply (H1 ξv ξc).
  - (* rec_× *) econstructor; [ apply H | ]. rewrite ren_comp_up2_id. apply (H0 ξv ξc).
  - (* force *) constructor; apply H.
  - (* hault b *) constructor; apply H.
  - (* hault n *) constructor; apply H.
  - (* err *) constructor.
  - (* λ *) constructor. rewrite ren_comp_up_id. apply (H ξv ξc).
  - (* app *) econstructor; [ apply H | apply H0 ].
  - (* ΛX *) constructor. rewrite <- shiftV_tren. apply (H (up_ren ξv) ξc).
  - (* M[A] *) rewrite instV_tren. constructor. apply H.
  - (* ΛX̲ *) constructor. rewrite <- shiftC_tren. apply (H ξv (up_ren ξc)).
  - (* M[B̲] *) rewrite instC_tren. constructor. apply H.
Qed.

(* ---------- Renaming term variables preserves typing ---------- *)

(* ξ maps each variable of Γ to a variable of Γ' with the same type *)
Definition ren_ok (ξ : nat -> nat) (Γ Γ' : list vty) : Prop :=
  forall x A, nth_error Γ x = Some A -> nth_error Γ' (ξ x) = Some A.

Lemma ren_ok_up ξ Γ Γ' A : ren_ok ξ Γ Γ' -> ren_ok (up_ren ξ) (A :: Γ) (A :: Γ').
Proof. intros H [|x] B E; cbn in *; auto. Qed.

Lemma ren_ok_map f ξ Γ Γ' : ren_ok ξ Γ Γ' -> ren_ok ξ (map f Γ) (map f Γ').
Proof.
  intros H x B E. rewrite nth_error_map in *.
  destruct (nth_error Γ x) eqn:E1; cbn in E; inversion E; subst.
  rewrite (H _ _ E1). reflexivity.
Qed.

(* under a type binder the type renaming is id lifted, which is id pointwise *)
Lemma ren_comp_upV_id ξ M : ren_comp (up_ren id) id ξ M = ren_comp id id ξ M.
Proof. apply extRen_comp; intros [|]; reflexivity. Qed.
Lemma ren_comp_upC_id ξ M : ren_comp id (up_ren id) ξ M = ren_comp id id ξ M.
Proof. apply extRen_comp; intros [|]; reflexivity. Qed.

Lemma typed_ren :
  (forall Γ V A, Γ ⊢ᵛ V : A -> forall Γ' ξ, ren_ok ξ Γ Γ' -> Γ' ⊢ᵛ ren_val id id ξ V : A) /\
  (forall Γ Δ M B, Γ ∣ Δ ⊢ᶜ M : B -> forall Γ' ξ, ren_ok ξ Γ Γ' -> Γ' ∣ Δ ⊢ᶜ ren_comp id id ξ M : B).
Proof.
  apply typed_mut; intros; cbn.
  - (* var *) apply T_Var. apply H, e.
  - (* true *) constructor.
  - (* false *) constructor.
  - (* z *) constructor.
  - (* s *) constructor; apply H, H0.
  - (* pair *) constructor; [ apply H, H1 | apply H0, H1 ].
  - (* thunk *) constructor; apply H, H0.
  - (* hole *) constructor.
  - (* absurd *) rewrite rinstId'_cty. constructor.
  - (* rec_B *) constructor; [ apply H, H2 | apply H0, H2 | apply H1, H2 ].
  - (* rec_N *) constructor; [ apply H, H2 | apply H0, H2 | apply H1, ren_ok_up, H2 ].
  - (* rec_× *) econstructor; [ apply H, H1 | apply H0, ren_ok_up, ren_ok_up, H1 ].
  - (* force *) constructor; apply H, H0.
  - (* hault b *) constructor; apply H, H0.
  - (* hault n *) constructor; apply H, H0.
  - (* err *) rewrite rinstId'_cty. constructor.
  - (* λ *) rewrite rinstId'_vty. constructor. apply H, ren_ok_up, H0.
  - (* app *) econstructor; [ apply H, H1 | apply H0, H1 ].
  - (* ΛX *) constructor. change (upRen_vty_vty id) with (up_ren (@id nat)). rewrite ren_comp_upV_id.
    apply H, ren_ok_map, H0.
  - (* M[A] *) rewrite rinstId'_vty. constructor. apply H, H0.
  - (* ΛX̲ *) constructor. change (upRen_cty_cty id) with (up_ren (@id nat)). rewrite ren_comp_upC_id.
    apply H, ren_ok_map, H0.
  - (* M[B̲] *) rewrite rinstId'_cty. constructor. apply H, H0.
Qed.

(* ---------- Substituting type variables preserves typing ---------- *)

(* under a term binder the type substitutions are unchanged, pointwise *)
Lemma subst_comp_upval_var σv σc M :
  subst_comp (up_val_vty σv) (up_val_cty σc) (up_val_val var_val) M = subst_comp σv σc var_val M.
Proof.
  apply ext_comp; [ intros; apply rinstId'_vty | intros; apply rinstId'_cty | intros [|]; reflexivity ].
Qed.

Lemma subst_comp_upval2_var σv σc M :
  subst_comp (up_val_vty (up_val_vty σv)) (up_val_cty (up_val_cty σc)) (up_val_val (up_val_val var_val)) M
  = subst_comp σv σc var_val M.
Proof.
  apply ext_comp;
    [ intros; unfold up_val_vty, core.funcomp; rewrite !rinstId'_vty; reflexivity
    | intros; unfold up_val_cty, core.funcomp; rewrite !rinstId'_cty; reflexivity
    | intros [|[|]]; reflexivity ].
Qed.

Lemma subst_comp_upvty_var σv σc M :
  subst_comp (up_vty_vty σv) (up_vty_cty σc) (up_vty_val var_val) M
  = subst_comp (up_vty_vty σv) (up_vty_cty σc) var_val M.
Proof. apply ext_comp; intros; reflexivity. Qed.

Lemma subst_comp_upcty_var σv σc M :
  subst_comp (up_cty_vty σv) (up_cty_cty σc) (up_cty_val var_val) M
  = subst_comp (up_cty_vty σv) (up_cty_cty σc) var_val M.
Proof. apply ext_comp; intros; reflexivity. Qed.

Lemma shiftV_tsubst σv σc Γ :
  map (subst_vty (up_vty_vty σv) (up_vty_cty σc)) (shiftV Γ) = shiftV (map (subst_vty σv σc) Γ).
Proof.
  unfold shiftV. rewrite !map_map. apply map_ext; intros A.
  rewrite renSubst_vty, substRen_vty. apply ext_vty; intros; reflexivity.
Qed.

Lemma shiftC_tsubst σv σc Γ :
  map (subst_vty (up_cty_vty σv) (up_cty_cty σc)) (shiftC Γ) = shiftC (map (subst_vty σv σc) Γ).
Proof.
  unfold shiftC. rewrite !map_map. apply map_ext; intros A.
  rewrite renSubst_vty, substRen_vty. apply ext_vty; intros; reflexivity.
Qed.

Lemma instV_tsubst σv σc B A :
  subst_cty σv σc (instV B A) = instV (subst_cty (up_vty_vty σv) (up_vty_cty σc) B) (subst_vty σv σc A).
Proof.
  unfold instV. rewrite !substSubst_cty. apply ext_cty; intros [|];
    unfold up_vty_vty, up_vty_cty, up_cty_vty, up_cty_cty, core.funcomp; cbn; try reflexivity;
    rewrite ?renSubst_vty, ?renSubst_cty; symmetry;
    first [ apply idSubst_vty | apply idSubst_cty ]; intros; reflexivity.
Qed.

Lemma instC_tsubst σv σc B B' :
  subst_cty σv σc (instC B B') = instC (subst_cty (up_cty_vty σv) (up_cty_cty σc) B) (subst_cty σv σc B').
Proof.
  unfold instC. rewrite !substSubst_cty. apply ext_cty; intros [|];
    unfold up_vty_vty, up_vty_cty, up_cty_vty, up_cty_cty, core.funcomp; cbn; try reflexivity;
    rewrite ?renSubst_vty, ?renSubst_cty; symmetry;
    first [ apply idSubst_vty | apply idSubst_cty ]; intros; reflexivity.
Qed.

Lemma typed_tsubst :
  (forall Γ V A, Γ ⊢ᵛ V : A -> forall σv σc,
     map (subst_vty σv σc) Γ ⊢ᵛ subst_val σv σc var_val V : subst_vty σv σc A) /\
  (forall Γ Δ M B, Γ ∣ Δ ⊢ᶜ M : B -> forall σv σc,
     map (subst_vty σv σc) Γ ∣ option_map (subst_cty σv σc) Δ
       ⊢ᶜ subst_comp σv σc var_val M : subst_cty σv σc B).
Proof.
  apply typed_mut; intros; cbn.
  - (* var *) apply T_Var. rewrite nth_error_map, e. reflexivity.
  - constructor.
  - constructor.
  - constructor.
  - constructor; apply H.
  - constructor; [ apply H | apply H0 ].
  - constructor; apply H.
  - constructor.
  - constructor.
  - constructor; [ apply H | apply H0 | apply H1 ].
  - (* rec_N *) constructor; [ apply H | apply H0 | ]. rewrite subst_comp_upval_var. apply H1.
  - (* rec_× *) econstructor; [ apply H | ]. rewrite subst_comp_upval2_var. apply H0.
  - constructor; apply H.
  - constructor; apply H.
  - constructor; apply H.
  - constructor.
  - (* λ *) constructor. rewrite subst_comp_upval_var. apply H.
  - econstructor; [ apply H | apply H0 ].
  - (* ΛX *) constructor. rewrite <- shiftV_tsubst, subst_comp_upvty_var. apply H.
  - (* M[A] *) rewrite instV_tsubst. constructor. apply H.
  - (* ΛX̲ *) constructor. rewrite <- shiftC_tsubst, subst_comp_upcty_var. apply H.
  - (* M[B̲] *) rewrite instC_tsubst. constructor. apply H.
Qed.

(* ---------- Substituting term variables preserves typing ---------- *)

(* σ maps each variable of Γ to a value of its type in Γ' *)
Definition subst_ok (σ : nat -> val) (Γ Γ' : list vty) : Prop :=
  forall x A, nth_error Γ x = Some A -> Γ' ⊢ᵛ σ x : A.

Lemma subst_ok_up σ Γ Γ' A : subst_ok σ Γ Γ' -> subst_ok (up_val_val σ) (A :: Γ) (A :: Γ').
Proof.
  intros H [|x] B E; cbn in E.
  - inversion E; subst. apply T_Var. reflexivity.
  - unfold up_val_val, core.funcomp. cbn.
    apply (proj1 typed_ren) with (Γ := Γ'); [ apply H, E | intros y C E'; exact E' ].
Qed.

Lemma subst_ok_shiftV σ Γ Γ' : subst_ok σ Γ Γ' -> subst_ok (up_vty_val σ) (shiftV Γ) (shiftV Γ').
Proof.
  intros H x B E. unfold shiftV in E. rewrite nth_error_map in E.
  destruct (nth_error Γ x) eqn:E1; cbn in E; inversion E; subst.
  apply (proj1 typed_tren), H, E1.
Qed.

Lemma subst_ok_shiftC σ Γ Γ' : subst_ok σ Γ Γ' -> subst_ok (up_cty_val σ) (shiftC Γ) (shiftC Γ').
Proof.
  intros H x B E. unfold shiftC in E. rewrite nth_error_map in E.
  destruct (nth_error Γ x) eqn:E1; cbn in E; inversion E; subst.
  apply (proj1 typed_tren), H, E1.
Qed.

(* with no type substitution, lifting the identity on types is still the identity *)
Lemma subst_comp_valbinder τ M :
  subst_comp (up_val_vty var_vty) (up_val_cty var_cty) τ M = subst_comp var_vty var_cty τ M.
Proof. apply ext_comp; intros; reflexivity. Qed.
Lemma subst_comp_valbinder2 τ M :
  subst_comp (up_val_vty (up_val_vty var_vty)) (up_val_cty (up_val_cty var_cty)) τ M
  = subst_comp var_vty var_cty τ M.
Proof. apply ext_comp; intros; reflexivity. Qed.
Lemma subst_comp_vtybinder τ M :
  subst_comp (up_vty_vty var_vty) (up_vty_cty var_cty) τ M = subst_comp var_vty var_cty τ M.
Proof. apply ext_comp; intros [|]; reflexivity. Qed.
Lemma subst_comp_ctybinder τ M :
  subst_comp (up_cty_vty var_vty) (up_cty_cty var_cty) τ M = subst_comp var_vty var_cty τ M.
Proof. apply ext_comp; intros [|]; reflexivity. Qed.

Lemma typed_subst :
  (forall Γ V A, Γ ⊢ᵛ V : A -> forall Γ' σ, subst_ok σ Γ Γ' ->
     Γ' ⊢ᵛ subst_val var_vty var_cty σ V : A) /\
  (forall Γ Δ M B, Γ ∣ Δ ⊢ᶜ M : B -> forall Γ' σ, subst_ok σ Γ Γ' ->
     Γ' ∣ Δ ⊢ᶜ subst_comp var_vty var_cty σ M : B).
Proof.
  apply typed_mut; intros; cbn.
  - (* var *) apply H, e.
  - constructor.
  - constructor.
  - constructor.
  - constructor; apply H, H0.
  - constructor; [ apply H, H1 | apply H0, H1 ].
  - constructor; apply H, H0.
  - constructor.
  - (* absurd *) rewrite instId'_cty. constructor.
  - constructor; [ apply H, H2 | apply H0, H2 | apply H1, H2 ].
  - (* rec_N *) constructor; [ apply H, H2 | apply H0, H2 | ].
    rewrite subst_comp_valbinder. apply H1, subst_ok_up, H2.
  - (* rec_× *) econstructor; [ apply H, H1 | ].
    rewrite subst_comp_valbinder2. apply H0, subst_ok_up, subst_ok_up, H1.
  - constructor; apply H, H0.
  - constructor; apply H, H0.
  - constructor; apply H, H0.
  - (* err *) rewrite instId'_cty. constructor.
  - (* λ *) rewrite instId'_vty. constructor. rewrite subst_comp_valbinder. apply H, subst_ok_up, H0.
  - econstructor; [ apply H, H1 | apply H0, H1 ].
  - (* ΛX *) constructor. rewrite subst_comp_vtybinder. apply H, subst_ok_shiftV, H0.
  - (* M[A] *) rewrite instId'_vty. constructor. apply H, H0.
  - (* ΛX̲ *) constructor. rewrite subst_comp_ctybinder. apply H, subst_ok_shiftC, H0.
  - (* M[B̲] *) rewrite instId'_cty. constructor. apply H, H0.
Qed.

(* ---------- Type application at a known result type ---------- *)

Lemma T_TApp' Γ Δ M A B T : Γ ∣ Δ ⊢ᶜ M : TAll B -> instV B A = T -> Γ ∣ Δ ⊢ᶜ TApp M A : T.
Proof. intros H <-. apply T_TApp, H. Qed.
Lemma T_CApp' Γ Δ M B B' T : Γ ∣ Δ ⊢ᶜ M : TCAll B -> instC B B' = T -> Γ ∣ Δ ⊢ᶜ CApp M B' : T.
Proof. intros H <-. apply T_CApp, H. Qed.
