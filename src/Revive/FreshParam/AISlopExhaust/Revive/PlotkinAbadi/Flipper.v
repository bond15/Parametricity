(* Representation independence for the flipper, in the Plotkin–Abadi logic.
   Flipper := ∃X. X × ((X → X) × (X → Bool)), with ∃ and × the encodings from Terms.v.
   flip₁ := pack⟨Bool, (true, (not, id))⟩      flip₂ := pack⟨Bool, (false, (not, not))⟩ *)

From Stdlib Require Import List.
Require Import Revive.gen.unscoped.
From Revive.PlotkinAbadi Require Export Logic.
Import ListNotations.

(* ---------- Step 1: the flipper and typing ---------- *)

Definition BB : ty := TArr TBool TBool.

(* X × ((X → X) × (X → Bool)) *)
Definition FlipperBody : ty :=
  ProdTy (var_ty 0) (ProdTy (TArr (var_ty 0) (var_ty 0)) (TArr (var_ty 0) TBool)).
Definition FlipperTy : ty := ExTy FlipperBody.

Definition notB : tm := Lam TBool (If (var_tm 0) Fls Tru).
Definition idB : tm := Lam TBool (var_tm 0).

Definition flip1 : tm := pack FlipperBody TBool (pair TBool (ProdTy BB BB) Tru (pair BB BB notB idB)).
Definition flip2 : tm := pack FlipperBody TBool (pair TBool (ProdTy BB BB) Fls (pair BB BB notB notB)).

Lemma notB_typed Γ : Γ ⊢ₜ notB : BB.
Proof. tc. Qed.

Lemma idB_typed Γ : Γ ⊢ₜ idB : BB.
Proof. tc. Qed.

(* the body at X := Bool is Bool × (BB × BB), by computation *)
Lemma flip1_typed Γ : Γ ⊢ₜ flip1 : FlipperTy.
Proof. tc. Qed.

Lemma flip2_typed Γ : Γ ⊢ₜ flip2 : FlipperTy.
Proof. tc. Qed.

(* ---------- Step 2: computation facts for not and id ---------- *)

Lemma not_true Γ Δ Φ : Γ ⨾ Δ ∣ Φ ⊢ App notB Tru =[TBool] Fls.
Proof.
  (* (λb. if b then false else true) true = if true then false else true = false *)
  apply (eq_trans _ _ _ _ _ (If Tru Fls Tru)).
  - apply (D_Beta _ _ _ TBool TBool (If (var_tm 0) Fls Tru) Tru); tc.
  - apply D_IfTrue; constructor.
Qed.

Lemma not_false Γ Δ Φ : Γ ⨾ Δ ∣ Φ ⊢ App notB Fls =[TBool] Tru.
Proof.
  apply (eq_trans _ _ _ _ _ (If Fls Fls Tru)).
  - apply (D_Beta _ _ _ TBool TBool (If (var_tm 0) Fls Tru) Fls); tc.
  - apply D_IfFalse; constructor.
Qed.

Lemma id_app Γ Δ Φ t : Γ ⊢ₜ t : TBool -> Γ ⨾ Δ ∣ Φ ⊢ App idB t =[TBool] t.
Proof.
  intros Ht. apply (D_Beta _ _ _ TBool TBool (var_tm 0) t); [tc | exact Ht].
Qed.

(* not (not b) = b for every boolean, by induction on b *)
Lemma not_not Γ Δ Φ :
  Γ ⨾ Δ ∣ Φ ⊢ ∀ᵥ TBool, App notB (App notB (var_tm 0)) =[TBool] var_tm 0.
Proof.
  apply D_IndB; cbn.
  - (* not (not true) = not false = true *)
    apply (eq_trans _ _ _ _ _ (App notB Fls)); [| apply not_false].
    apply (eq_cong _ _ _ TBool TBool (App notB (var_tm 0)) (App notB Tru) Fls);
      [tc | apply not_true].
  - (* not (not false) = not true = false *)
    apply (eq_trans _ _ _ _ _ (App notB Tru)); [| apply not_true].
    apply (eq_cong _ _ _ TBool TBool (App notB (var_tm 0)) (App notB Fls) Tru);
      [tc | apply not_false].
Qed.

(* ---------- The relation S := ⟨not⟩ and the three facts about it ---------- *)

(* S := ⟨not⟩ = λb b'. not b = b', the graph of not *)
Definition notRel : ltm := graph TBool TBool notB.

(* X ↦ (Bool, Bool, ⟨not⟩) *)
Definition ρS : renv := consEnv TBool TBool notRel eqEnv.

(* H₀: S true false, that is  not true = false *)
Lemma H0 Γ Δ Φ : Γ ⨾ Δ ∣ Φ ⊢ app2 (relT (var_ty 0) ρS) Tru Fls.
Proof. apply graph_I. apply not_true. Qed.

(* H₁: (X → X)[S](not, not), since  not ∘ not = not ∘ not *)
Lemma H1 Γ Δ Φ : Γ ⨾ Δ ∣ Φ ⊢ app2 (relT (TArr (var_ty 0) (var_ty 0)) ρS) notB notB.
Proof. apply graph_endo, D_AllVI, D_Refl. tc. Qed.

(* H₂: (X → Bool)[S](id, not), since  id = not ∘ not *)
Lemma H2 Γ Δ Φ : Γ ⨾ Δ ∣ Φ ⊢ app2 (relT (TArr (var_ty 0) TBool) ρS) idB notB.
Proof.
  apply graph_obs, D_AllVI.
  (* id x = x = not (not x) *)
  apply (eq_trans _ _ _ _ _ (var_tm 0)); [apply id_app; tc |].
  apply eq_sym; [tc |].
  exact (D_AllVE _ _ _ _ _ (var_tm 0) (not_not _ _ _) (T_Var (TBool :: Γ) 0 TBool eq_refl)).
Qed.

(* ---------- The theorem ---------- *)

(* the two flippers are equal at ∃X. X × ((X → X) × (X → Bool)) *)
Theorem flipper_rep_indep Γ Δ Φ : Γ ⨾ Δ ∣ Φ ⊢ flip1 =[FlipperTy] flip2.
Proof.
  (* identity extension: it suffices that the flippers are related by Flipper[Eq] *)
  apply D_IdExtE; [tc | tc |].
  (* ∃ introduction at S := ⟨not⟩ *)
  rel_pack_tc notRel.
  (* × introduction twice: the state by H₀, the step and readout by H₁ and H₂ *)
  rel_pair_tc; [apply H0 |].
  rel_pair_tc; [apply H1 | apply H2].
Qed.
