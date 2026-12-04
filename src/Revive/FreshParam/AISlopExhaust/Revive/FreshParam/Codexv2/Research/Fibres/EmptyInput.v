(* A source theorem whose pointwise, empty-store reading is false in
   FPL when the quantified type is instantiated at a fresh case type. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Translate CtxEquiv OblTests.
From Revive.FreshParam.Codexv2.Research.Fibres Require Import Future.
Import ListNotations.
Definition X := var_vty 0.
Definition output := TArr X TObs.
Definition branch b := Lam X (Halt b).
Definition empty := PAllV X PFalse.
Definition claim := PAllTV (PImp empty (PEqC output (branch VTru) (branch VFls))).
Theorem source_proof : [] ⨾ [] ⨾ [] ⊩ claim.
Proof.
 apply D_AllTVI,D_ImpI,D_XiLam.
 - apply L_Eq;apply T_Thunk,T_Halt;constructor.
 - apply D_FalseE;[|apply L_Eq;apply T_Thunk,T_Halt;constructor].
   change (instP_vl PFalse (var_vl 0)) with PFalse.
   exact (D_AllVE [X] [] [empty] X PFalse (var_vl 0)
      (D_Hyp [X] [] [empty] empty (or_introl eq_refl)) (T_Var PL [] [X] 0 X eq_refl)).
Qed.

Definition K := TCase TBool.
Definition specialize t := subst_cm (scons K var_vty) var_cty var_vl t.
Definition result := TArr K TObs.
Definition protected b := specialize (WG [] output (trc (branch b))).
Definition client := CAppR (Lam (TU result) (New TBool (App (Force (var_vl 1)) (var_vl 0)))) (VCThunk CHole).
Lemma client_typed : ctx_typed FPL client [] result.
Proof.
 eapply CT_AppR;[|apply VCT_Thunk,CT_Hole].
 apply T_Lam;[exact I|apply T_New;[reflexivity|]].
 eapply (T_App _ _ _ _ _ K);[apply T_Force,T_Var;reflexivity|apply T_Var;reflexivity].
Qed.
Lemma answers : halts (cplug client (protected VTru)) VTru /\ halts (cplug client (protected VFls)) VFls.
Proof. split;eexists;run. Qed.
Lemma different : ~ctx_equiv FPL [] (protected VTru) (protected VFls) result.
Proof.
 intros [_ [_ E]];destruct (E client client_typed) as [T _];destruct answers as [A B].
 apply (proj1 (T VTru)) in A;discriminate (halts_det _ _ _ A B).
Qed.
(* Explicit clauses for ∀X, implication, ∀x:X.⊥, and the computation
   equality at the selected interface. The reductio needs only one X. *)
Definition at_index A := (forall v,FPL ∣ [] ∣ [] ⊢v v:A -> False) ->
 ctx_equiv FPL [] (subst_cm (scons A var_vty) var_cty var_vl (WG [] output (trc (branch VTru))))
 (subst_cm (scons A var_vty) var_cty var_vl (WG [] output (trc (branch VFls)))) (TArr A TObs).
Theorem pointwise_reading_false : ~(forall A,at_index A).
Proof. intro H;apply different,(H K),no_names. Qed.
Corollary counterexample : ([] ⨾ [] ⨾ [] ⊩ claim) /\ ~(forall A,at_index A).
Proof. split;[apply source_proof|apply pointwise_reading_false]. Qed.
Print Assumptions counterexample.
