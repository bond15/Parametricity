(* Growing the physical store alone still leaves an open type index
   unusable. A closing context may bind that very index and instantiate it
   before applying the function. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Translate CtxEquiv OblTests.
From Revive.FreshParam.Codexv2.Research.Fibres Require Import Future EmptyInput.
Import ListNotations.

Lemma variable_empty w : here w X (fun _ _=>False).
Proof. intros v V;inversion V;subst;match goal with H:nth_error [] ?i=Some _ |- _=>destruct i;discriminate end. Qed.
Lemma stays_empty w : always w X (fun _ _=>False).
Proof. intros u _;apply variable_empty. Qed.
Definition branch_at_open b := WG [] output (trc (branch b)).
Definition close_type := CAppL (CTAppV (CTLamV CHole) TBool) VTru.
Lemma close_typed : ctx_typed FPL close_type [] output.
Proof.
 eapply (CT_AppL _ _ _ _ _ _ TBool);[|constructor].
 change (FPL ∣ [] ⊢ output ⇝c CTAppV (CTLamV CHole) TBool:[] ⊢ vinst output TBool).
 eapply CT_TAppV;[exact I|]. apply CT_TLamV,CT_Hole.
Qed.
Lemma exposed : halts (cplug close_type (branch_at_open VTru)) VTru /\
 halts (cplug close_type (branch_at_open VFls)) VFls.
Proof. split;eexists;run. Qed.
Theorem distinguish : ~ctx_equiv FPL [] (branch_at_open VTru) (branch_at_open VFls) output.
Proof.
 intros [_ [_ E]];destruct (E close_type close_typed) as [F _];destruct exposed as [Y N].
 apply (proj1 (F VTru)) in Y;discriminate (halts_det _ _ _ Y N).
Qed.
Definition future_reading A :=
 always [] A (fun _ _=>False) ->
 ctx_equiv FPL [] (subst_cm (scons A var_vty) var_cty var_vl (branch_at_open VTru))
  (subst_cm (scons A var_vty) var_cty var_vl (branch_at_open VFls)) (TArr A TObs).
Theorem store_only_fails : ([] ⨾ [] ⨾ [] ⊩ claim) /\ ~(forall A,future_reading A).
Proof.
 split;[apply source_proof|]. intros U;specialize (U X (stays_empty []));apply distinguish;exact U.
Qed.
Print Assumptions store_only_fails.
