(* Exporting a computation changes the types of its imports as well as its
   result. At an open interface, the contextual congruence for these adapters
   includes closing contexts that bind type variables above the program. *)
From Stdlib Require Import List Lia.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import PLRules Translate CtxEquiv.
From Revive.FreshParam.codexClean.Bridge Require Import Adapters OpenAdapters.
From Revive.FreshParam.codexClean2 Require Import Substitution.
Import ListNotations.

(* Each adapter acts on its continuation or on its computation, according
   to polarity. The only extra operation needed beyond congruence for FPL
   constructors is applying a substitution to both sides of an equation. *)
Local Lemma adapt_value A :
  forall src dst Γ V B K L,
    plV A = true -> [] ∣ Γ ⊢FPLv V : viewV src A ->
    viewV dst A :: Γ ⊢FPL K ≅ L : B ->
    Γ ⊢FPL adaptV src dst A V K ≅ adaptV src dst A V L : B.
Proof.
  induction A as [i| |A IH_A D IH_D|B0|A IH_A|];
    intros src dst Γ V B K L pure typed eq;
    cbn [adaptV plV] in *; try discriminate.
  - destruct src, dst; eapply contextual_head; eassumption.
  - destruct src, dst; eapply contextual_head; eassumption.
  - apply Bool.andb_true_iff in pure as [HA HD].
    rewrite viewV_pair in typed, eq.
    eapply ctx_equiv_cong with (D := CRecProd1 V CHole).
    2: { eapply CT_RecProd1; [exact typed | constructor]. }
    eapply IH_A; [exact HA | apply T_Var; reflexivity |].
    eapply IH_D; [exact HD | apply T_Var; reflexivity |].
    eapply contextual_values; [| exact eq].
    intros [|i] X H; cbn in H.
    + injection H as <-. apply T_Pair; apply T_Var; reflexivity.
    + apply T_Var, H.
  - rewrite viewV_thunk in eq, typed.
    apply contextual_head with (A := TU (viewC dst B0)); [| exact eq].
    apply T_Thunk, (proj2 adapters_typed _ _ _ _ _ _ pure), T_Force, typed.
Qed.

Local Lemma adapt_intro dst Γ B M N :
  inner_env dst Γ ⊢FPL M ≅ N : viewC dst B ->
  Γ ⊢FPL introV dst M ≅ introV dst N : viewC dst (TAllV B).
Proof.
  destruct dst; cbn [inner_env introV viewC trC]; intro eq.
  - eapply ctx_equiv_cong with (D := CTLamV (CLam _ CHole)); [exact eq |].
    apply CT_TLamV, CT_Lam; [exact I | constructor].
  - eapply ctx_equiv_cong with (D := CTLamV CHole); [exact eq |].
    apply CT_TLamV, CT_Hole.
Qed.

Local Lemma open_value_parameter Γ Δ B M N r :
  ren_ok shift id r Γ Δ -> Γ ⊢FPL M ≅ N : TAllV B ->
  Δ ⊢FPL TAppV (ren_cm shift id r M) (var_vty 0) ≅
          TAppV (ren_cm shift id r N) (var_vty 0) : B.
Proof.
  intros Hr eq. rewrite <- (vinst_ren_up B).
  eapply ctx_equiv_cong with (D := CTAppV CHole (var_vty 0)).
  - exact (contextual_ren _ _ _ _ _ _ _ _ Hr eq).
  - apply CT_TAppV; [exact I | constructor].
Qed.

Local Lemma adapt_elim dst src Γ B M N :
  Γ ⊢FPL M ≅ N : viewC src (TAllV B) ->
  inner_env dst Γ ⊢FPL elimV dst src M ≅ elimV dst src N : viewC src B.
Proof.
  intro eq. destruct src.
  - unfold elimV. eapply ctx_equiv_cong with
      (D := CNew (var_vty 0) (CAppL CHole (var_vl 0))).
    2: { apply CT_New; [reflexivity |].
         eapply CT_AppL; [constructor | apply T_Var; reflexivity]. }
    eapply open_value_parameter; [| exact eq].
    destruct dst; intro i; unfold inner_env, shiftV; cbn; now rewrite nth_error_map.
  - unfold elimV. eapply open_value_parameter; [| exact eq].
    destruct dst; intro i; unfold inner_env, shiftV; cbn; now rewrite nth_error_map.
Qed.

Local Lemma adapt_result B :
  forall src dst Γ M N,
    plC B = true -> Γ ⊢FPL M ≅ N : viewC src B ->
    Γ ⊢FPL adaptC src dst B M ≅ adaptC src dst B N : viewC dst B.
Proof.
  induction B as [i| |A B IH|B IH|B IH]; intros src dst Γ M N pure eq;
    cbn [adaptC plC] in *.
  - destruct src, dst; exact eq.
  - destruct src, dst; exact eq.
  - apply Bool.andb_true_iff in pure as [HA HB].
    rewrite viewC_arr in eq |- *.
    eapply ctx_equiv_cong with (D := CLam _ CHole).
    2: { apply CT_Lam; [exact I | constructor]. }
    apply adapt_value; [exact HA | apply T_Var; reflexivity |].
    apply IH; [exact HB |].
    eapply ctx_equiv_cong with (D := CAppL CHole (var_vl 0)).
    2: { eapply CT_AppL; [constructor | apply T_Var; reflexivity]. }
    eapply contextual_variables; [| exact eq]. intros; assumption.
  - apply adapt_intro, IH; [exact pure | apply adapt_elim, eq].
  - rewrite viewC_allC in eq |- *.
    eapply ctx_equiv_cong with (D := CTLamC CHole).
    2: { apply CT_TLamC, CT_Hole. }
    apply IH; [exact pure |]. rewrite <- (cinst_ren_up (viewC src B)).
    eapply ctx_equiv_cong with (D := CTAppC CHole (var_cty 0)).
    + eapply contextual_ren; [| exact eq]. intro i; unfold shiftC.
      rewrite nth_error_map. reflexivity.
    + apply CT_TAppC; [exact I | constructor].
Qed.

(* As Γ is traversed from left to right, pre holds the already converted
   inputs. The next input lies at index length pre. *)
Local Lemma adapt_inputs Γ src dst :
  forall pre M N B,
    Forall (fun A => plV A = true) Γ ->
    pre ++ map (viewV src) Γ ⊢FPL M ≅ N : B ->
    pre ++ map (viewV dst) Γ ⊢FPL
      adapt_vars dst src (length pre) Γ M ≅ adapt_vars dst src (length pre) Γ N : B.
Proof.
  induction Γ as [|A Γ IH]; intros pre M N B pure eq; [exact eq |].
  inversion pure as [| ? ? HA HΓ]; subst. cbn [adapt_vars map] in *.
  change (pre ++ viewV dst A :: map (viewV dst) Γ) with
    (pre ++ [viewV dst A] ++ map (viewV dst) Γ).
  rewrite app_assoc. replace (S (length pre)) with (length (pre ++ [viewV dst A]))
    by (rewrite length_app; cbn; lia).
  apply IH; [exact HΓ |]. rewrite <- app_assoc; cbn [app]. unfold adapt_var.
  apply adapt_value; [exact HA | apply T_Var, lookup_spot |].
  eapply contextual_variables; [| exact eq].
  intros i X Hi. cbn [app] in Hi. unfold swap0.
  destruct (PeanoNat.Nat.eqb_spec i (length pre)) as [->|ne].
  - cbn. rewrite lookup_spot in Hi. now injection Hi as <-.
  - cbn. rewrite <- (lookup_replaced pre _ (viewV src A) (viewV dst A) i ne).
    exact Hi.
Qed.

Theorem boundary_congruence src Γ B M N :
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  map (viewV src) Γ ⊢FPL M ≅ N : viewC src B ->
  map trV Γ ⊢FPL boundary_program src Γ B M ≅ boundary_program src Γ B N : trC B.
Proof.
  intros HΓ HB equal. unfold boundary_program.
  apply (adapt_inputs Γ src true []); [exact HΓ |].
  apply adapt_result; assumption.
Qed.

Theorem publish Γ B M N :
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  Γ ⊢PLc M : B -> Γ ⊢PLc N : B ->
  Γ ⊢FPL M ≅ N : B ->
  map trV Γ ⊢FPL WG Γ B (trc M) ≅ WG Γ B (trc N) : trC B.
Proof.
  intros HΓ HB HM HN equal.
  eapply ctx_equiv_trans.
  - apply ctx_equiv_sym, OpenAdapters.wrapped_is_open_boundary; assumption.
  - eapply ctx_equiv_trans.
    + apply (boundary_congruence false Γ B M N); [exact HΓ | exact HB |].
      now change (map (fun A => A) Γ ⊢FPL M ≅ N : B); rewrite map_id.
    + apply OpenAdapters.wrapped_is_open_boundary; assumption.
Qed.
