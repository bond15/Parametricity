(* A change confined to hypotheses on free variables cannot fix the bare
   equality conclusion in the prelim's Oblivious Proof Translation theorem.
   Reconstruct the frozen Xi example using only current object-language
   typing, native evaluation and PL rules. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules OblTests Translate.
Import ListNotations.

Definition T := TAllV TObs.
Definition B := TArr (TU T) T.
Definition lhs := Lam (TU T) (Force (var_vl 0)).
Definition etaV m := TLamV (TAppV (ren_cm unscoped.shift id id m) (var_vty 0)).
Definition rhs := Lam (TU T) (etaV (Force (var_vl 0))).

Lemma pair_typed : [] ⊢PLc lhs : B /\ [] ⊢PLc rhs : B.
Proof. split; tc. Qed.
Lemma source_derivation : [] ⨾ [] ⨾ [] ⊩ PEqC B lhs rhs.
Proof. apply D_XiLam; [ltc|apply (D_EtaTV [TU T] [] [] (Force (var_vl 0)) TObs); tc]. Qed.

Definition probe := VThunk (TLamV (Lam (TCase (var_vty 0))
    (RecOSum (var_vl 0) (VInj (var_vl 1) VTru) (Halt VTru) (Halt VFls)))).
(* Name 0 after New belongs to the client. The same client tests its hole
   in the right-hand argument of an application, at the empty interface. *)
Definition call_test :=
  New TBool (App (TAppV (App (Force (var_vl 1)) probe) TBool) (var_vl 0)).
Definition client :=
  CAppR (Lam (TU (trC B)) call_test) (VCThunk CHole).
Lemma client_typed : ctx_typed FPL client [] (trC B).
Proof.
  unfold client, ctx_typed. eapply CT_AppR; [|constructor; constructor].
  apply T_Lam; [exact I|]. apply T_New; [reflexivity|].
  eapply (T_App _ _ _ _ _ (TCase TBool)); [|constructor;reflexivity].
  apply (T_TAppV _ _ _ _ (TArr (TCase (var_vty 0)) TObs) TBool); [exact I|].
  eapply (T_App _ _ _ _ _ (TU (trC T))); [constructor;constructor;reflexivity|].
  apply T_Thunk, T_TLamV, T_Lam; [exact I|].
  eapply (T_RecOSum _ _ _ _ _ _ _ (var_vty 0));[reflexivity|constructor;reflexivity| |constructor;constructor|constructor;constructor].
  eapply (T_Inj _ _ _ _ _ TBool);[reflexivity|constructor;reflexivity|constructor].
Qed.
Lemma raw_lhs_true : halts (cplug client (trc lhs)) VTru.
Proof. eexists; run. Qed.
Lemma raw_rhs_false : halts (cplug client (trc rhs)) VFls.
Proof. eexists; run. Qed.
Lemma wrapped_lhs_false : halts (cplug client (WG [] B (trc lhs))) VFls.
Proof. eexists; run. Qed.

Lemma raw_separation : ~ ([] ⊢FPL trc lhs ≅ trc rhs : trC B).
Proof.
  intros [_ [_ E]]. destruct (E _ client_typed) as [H _].
  discriminate (halts_det _ _ _ (proj1 (H _) raw_lhs_true) raw_rhs_false).
Qed.

(* No dependence on the choice of target proof rules. A closed equation in
   any sound native target calculus cannot be obtained in this form. *)
Theorem no_faithful_bare_equation_translation (target_eq : cty -> cm -> cm -> Prop) :
  (forall C m n, target_eq C m n -> [] ⊢FPL m ≅ n : C) ->
  ~ (forall C m n, plC C = true -> [] ⊢PLc m:C -> [] ⊢PLc n:C ->
    [] ⨾ [] ⨾ [] ⊩ PEqC C m n ->
    target_eq (trC C) (trc m) (trc n)).
Proof.
  intros sound translate. destruct pair_typed as [L R].
  exact (raw_separation (sound _ _ _ (translate B lhs rhs eq_refl L R source_derivation))).
Qed.

(* Every source term included + wrapping fixes all included terms is already
   impossible on this single closed source program, without assuming any
   general preservation-of-equalities theorem. *)
Theorem no_unary_wrapper_identity (good : cty -> cm -> Prop) :
  (forall C m, plC C = true -> [] ⊢PLc m:C -> good C (trc m)) ->
  ~ (forall C m, plC C = true -> FPL ∣ [] ∣ [] ⊢c m:trC C -> good C m ->
        [] ⊢FPL m ≅ WG [] C m : trC C).
Proof.
  intros all_source fixed. destruct pair_typed as [L _].
  pose proof (fixed B (trc lhs) eq_refl (proj2 tr_typed _ _ _ _ L) (all_source B lhs eq_refl L)) as E.
  destruct E as [_ [_ E]]. destruct (E _ client_typed) as [H _].
  discriminate (halts_det _ _ _ (proj1 (H _) raw_lhs_true) wrapped_lhs_false).
Qed.

Print Assumptions no_faithful_bare_equation_translation.
Print Assumptions no_unary_wrapper_identity.
