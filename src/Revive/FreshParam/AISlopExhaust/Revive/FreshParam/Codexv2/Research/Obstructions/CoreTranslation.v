(* The logical skeleton of the actual PL derivation, by structural induction
   on D. This control theorem pinpoints which part of the source logic is
   independent of the interpretation of fresh application. The raw equality
   translation handled here provably cannot extend to all program rules;
   RawTranslation.v gives the closed counterexample. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codex.Ground Require Import Translation.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
Import ListNotations.
Open Scope prop_scope.

Fixpoint logical_type τ := match τ with
  | LProp => LProp
  | LArrV A t => LArrV (trV A) (logical_type t)
  | LArrL u t => LArrL (logical_type u) (logical_type t)
  end.
Fixpoint formula e := match e with
  | var_ltm i => var_ltm i
  | LLamV A b => LLamV (trV A) (formula b)
  | LAppV p v => LAppV (formula p) (trv v)
  | LLamL t b => LLamL (logical_type t) (formula b)
  | LAppL p q => LAppL (formula p) (formula q)
  | PEq A u v => PEq (trV A) (trv u) (trv v)
  | PImp p q => PImp (formula p) (formula q)
  | PAllV A p => PAllV (trV A) (formula p)
  | PAllL t p => PAllL (logical_type t) (formula p)
  | PAllTV p => PAllTV (formula p)
  | PAllTC p => PAllTC (formula p)
  | PAdm B C R => PAdm (trC B) (trC C) (formula R)
  end.

Lemma logical_type_ren τ a b :
  logical_type (ren_lty a b τ) = ren_lty a b (logical_type τ).
Proof. induction τ;cbn;rewrite ?(proj1 tr_ren),?IHτ,?IHτ1,?IHτ2;reflexivity. Qed.
Lemma logical_type_sub τ a b :
  logical_type (subst_lty a b τ) =
  subst_lty (funcomp trV a) (funcomp trC b) (logical_type τ).
Proof. induction τ;cbn;rewrite ?(proj1 tr_subst),?IHτ,?IHτ1,?IHτ2;reflexivity. Qed.
Lemma formula_ren e : forall a b r l,
  formula (ren_ltm a b r l e) = ren_ltm a b r l (formula e).
Proof.
  induction e; intros; cbn; rewrite ?(proj1 tr_ren),?(proj2 tr_ren),
   ?(proj1 trt_ren),?logical_type_ren,?IHe,?IHe1,?IHe2; reflexivity.
Qed.

Ltac lift_commutes :=
  intros [|i]; unfold up_vl_vty, up_vl_cty, up_vl_vl, up_vl_ltm, up_ltm_vty, up_ltm_cty, up_ltm_vl, up_ltm_ltm, up_vty_vty, up_vty_cty, up_vty_vl, up_vty_ltm, up_cty_vty, up_cty_cty, up_cty_vl, up_cty_ltm, funcomp; cbn; unfold funcomp;
  rewrite ?formula_ren, ?(proj1 tr_ren),?(proj2 tr_ren),?(proj1 trt_ren); reflexivity.

Lemma formula_sub e : forall a b r l,
  formula (subst_ltm a b r l e) =
  subst_ltm (funcomp trV a) (funcomp trC b) (funcomp trv r) (funcomp formula l) (formula e).
Proof.
  induction e; intros;cbn [subst_ltm formula];
    rewrite ?(proj1 tr_subst),?(proj2 tr_subst),?(proj1 trt_subst),?logical_type_sub,
      ?IHe,?IHe1,?IHe2;try reflexivity;
    f_equal; apply ext_ltm; lift_commutes.
Qed.

Lemma formula_sub_value p v : formula (instP_vl p v) = instP_vl (formula p) (trv v).
Proof. unfold instP_vl;rewrite formula_sub;apply ext_ltm;intros [|i];reflexivity. Qed.
Lemma formula_sub_logical p q : formula (instP_ltm p q) = instP_ltm (formula p) (formula q).
Proof. unfold instP_ltm;rewrite formula_sub;apply ext_ltm;intros [|i];reflexivity. Qed.
Lemma formula_sub_vtype p A : formula (instP_vty p A) = instP_vty (formula p) (trV A).
Proof. unfold instP_vty;rewrite formula_sub;apply ext_ltm;intros [|i];reflexivity. Qed.
Lemma formula_sub_ctype p B : formula (instP_cty p B) = instP_cty (formula p) (trC B).
Proof. unfold instP_cty;rewrite formula_sub;apply ext_ltm;intros [|i];reflexivity. Qed.

Lemma formula_step p q : lstep p q -> lstep (formula p) (formula q).
Proof. induction 1;cbn;try solve[constructor;assumption]. rewrite formula_sub_value;constructor. Qed.
Lemma formula_conversion p q : lconv p q -> lconv (formula p) (formula q).
Proof. induction 1;eauto using lconv,formula_step. Qed.

Lemma translated_value G v A : G ⊢PLv v:A -> map trV G ⊢Fv trv v:trV A.
Proof. apply (proj1 tr_typed). Qed.

Lemma logical_formation G D e τ :
  G ⨾ D ⊢ₗ e : τ -> map trV G ⨾ map logical_type D ⊢ₗF formula e : logical_type τ.
Proof.
  induction 1;cbn; try solve[econstructor; eauto using translated_value].
  - apply FL_Var. now rewrite nth_error_map,H.
  - apply FL_AllTV. unfold shiftV,shiftLV in *. rewrite !map_map in *.
    erewrite map_ext with (g:=fun x=>logical_type (ren_lty shift id x)) by
      (intro x;symmetry;apply logical_type_ren).
    erewrite map_ext with (g:=fun x=>trV (ren_vty shift id x)) by
      (intro x;symmetry;apply (proj1 tr_ren)). exact IHltyped.
  - apply FL_AllTC. unfold shiftC,shiftLC in *. rewrite !map_map in *.
    erewrite map_ext with (g:=fun x=>logical_type (ren_lty id shift x)) by
      (intro x;symmetry;apply logical_type_ren).
    erewrite map_ext with (g:=fun x=>trV (ren_vty id shift x)) by
      (intro x;symmetry;apply (proj1 tr_ren)). exact IHltyped.
Qed.

(* Source fragment uses exactly the 14 core PL constructors and their
   side conditions. The first lemma embeds its proof trees into PL itself. *)
Reserved Notation "Γ ⨾ Δ ⨾ Φ ⊩h φ" (at level 70, Δ at next level, Φ at next level, φ at level 98).
Inductive logical_deduction : list vty -> list lty -> list ltm -> ltm -> Prop :=
| C_Hyp Γ Δ Φ φ :
    In φ Φ ->
    Γ ⨾ Δ ⨾ Φ ⊩h φ
| C_Conv Γ Δ Φ φ ψ :
    Γ ⨾ Δ ⨾ Φ ⊩h φ -> lconv φ ψ ->
    Γ ⨾ Δ ⨾ Φ ⊩h ψ
(* implication *)
| C_ImpI Γ Δ Φ φ ψ :  Γ ⨾ Δ ⨾ φ :: Φ ⊩h ψ -> Γ ⨾ Δ ⨾ Φ ⊩h φ ⇒ ψ
| C_ImpE Γ Δ Φ φ ψ :  Γ ⨾ Δ ⨾ Φ ⊩h φ ⇒ ψ -> Γ ⨾ Δ ⨾ Φ ⊩h φ -> Γ ⨾ Δ ⨾ Φ ⊩h ψ
(* ∀ over values *)
| C_AllVI Γ Δ Φ A φ :
    A :: Γ ⨾ Δ ⨾ map lift_vl Φ ⊩h φ ->
    Γ ⨾ Δ ⨾ Φ ⊩h ∀ᵥ A, φ
| C_AllVE Γ Δ Φ A φ V :
    Γ ⨾ Δ ⨾ Φ ⊩h ∀ᵥ A, φ -> Γ ⊢PLv V : A ->
    Γ ⨾ Δ ⨾ Φ ⊩h instP_vl φ V
(* ∀ over logical terms *)
| C_AllLI Γ Δ Φ τ φ :
    Γ ⨾ τ :: Δ ⨾ map lift_ltm Φ ⊩h φ ->
    Γ ⨾ Δ ⨾ Φ ⊩h ∀ₗ τ, φ
| C_AllLE Γ Δ Φ τ φ e :
    Γ ⨾ Δ ⨾ Φ ⊩h ∀ₗ τ, φ -> Γ ⨾ Δ ⊢ₗ e : τ ->
    Γ ⨾ Δ ⨾ Φ ⊩h instP_ltm φ e
(* ∀ over value types and computation types *)
| C_AllTVI Γ Δ Φ φ :
    shiftV Γ ⨾ shiftLV Δ ⨾ map lift_vty Φ ⊩h φ ->
    Γ ⨾ Δ ⨾ Φ ⊩h PAllTV φ
| C_AllTVE Γ Δ Φ φ A :
    Γ ⨾ Δ ⨾ Φ ⊩h PAllTV φ -> plV A = true ->
    Γ ⨾ Δ ⨾ Φ ⊩h instP_vty φ A
| C_AllTCI Γ Δ Φ φ :
    shiftC Γ ⨾ shiftLC Δ ⨾ map lift_cty Φ ⊩h φ ->
    Γ ⨾ Δ ⨾ Φ ⊩h PAllTC φ
| C_AllTCE Γ Δ Φ φ B :
    Γ ⨾ Δ ⨾ Φ ⊩h PAllTC φ -> plC B = true ->
    Γ ⨾ Δ ⨾ Φ ⊩h instP_cty φ B
(* equality of values: reflexivity and Leibniz substitution *)
| C_Refl Γ Δ Φ A V :
    Γ ⊢PLv V : A ->
    Γ ⨾ Δ ⨾ Φ ⊩h V =[A] V
| C_Subst Γ Δ Φ A V W φ :
    A :: Γ ⨾ Δ ⊢ₗ φ : LProp ->
    Γ ⨾ Δ ⨾ Φ ⊩h V =[A] W -> Γ ⨾ Δ ⨾ Φ ⊩h instP_vl φ V ->
    Γ ⨾ Δ ⨾ Φ ⊩h instP_vl φ W
where "Γ ⨾ Δ ⨾ Φ ⊩h φ" := (logical_deduction Γ Δ Φ φ).

Lemma source_fragment G D F p : G ⨾ D ⨾ F ⊩h p -> G ⨾ D ⨾ F ⊩ p.
Proof. induction 1; eauto using deriv. Qed.

Lemma map_shifts X Y (map_one : X -> Y) (before : X -> X) (after : Y -> Y) xs :
  (forall x, map_one (before x) = after (map_one x)) ->
  map map_one (map before xs) = map after (map map_one xs).
Proof. intro eqs;rewrite !map_map;apply map_ext,eqs. Qed.

Lemma map_log_shiftV D : map logical_type (shiftLV D) = shiftLV (map logical_type D).
Proof. unfold shiftLV;apply map_shifts;intros;apply logical_type_ren. Qed.
Lemma map_log_shiftC D : map logical_type (shiftLC D) = shiftLC (map logical_type D).
Proof. unfold shiftLC;apply map_shifts;intros;apply logical_type_ren. Qed.
Lemma map_form_liftvl F : map formula (map lift_vl F) = map lift_vl (map formula F).
Proof. apply map_shifts;intros;apply formula_ren. Qed.
Lemma map_form_liftl F : map formula (map lift_ltm F) = map lift_ltm (map formula F).
Proof. apply map_shifts;intros;apply formula_ren. Qed.
Lemma map_form_liftv F : map formula (map lift_vty F) = map lift_vty (map formula F).
Proof. apply map_shifts;intros;apply formula_ren. Qed.
Lemma map_form_liftc F : map formula (map lift_cty F) = map lift_cty (map formula F).
Proof. apply map_shifts;intros;apply formula_ren. Qed.

Theorem translate_core G D F p :
  G ⨾ D ⨾ F ⊩h p -> map trV G ⨾ map logical_type D ⨾ map formula F ⊩₀ formula p.
Proof.
  induction 1; cbn; try solve [eauto using F_Hyp,in_map,F_Conv,formula_conversion,F_ImpI,F_ImpE,F_Refl,translated_value].
  - apply F_AllVI. now rewrite <- map_form_liftvl.
  - rewrite formula_sub_value. eapply F_AllVE;[exact IHlogical_deduction|apply translated_value;assumption].
  - apply F_AllLI. now rewrite <- map_form_liftl.
  - rewrite formula_sub_logical. eapply F_AllLE; [exact IHlogical_deduction|apply logical_formation;assumption].
  - apply F_AllTVI. now rewrite <- map_tr_shiftV, <- map_log_shiftV, <- map_form_liftv.
  - rewrite formula_sub_vtype. apply F_AllTVE,IHlogical_deduction.
  - apply F_AllTCI. now rewrite <- map_tr_shiftC, <- map_log_shiftC, <- map_form_liftc.
  - rewrite formula_sub_ctype. apply F_AllTCE,IHlogical_deduction.
  - rewrite formula_sub_value. eapply F_Subst; [exact (logical_formation _ _ _ _ H)|exact IHlogical_deduction1|].
    now rewrite <- formula_sub_value.
Qed.

Print Assumptions translate_core.
