(* The ordinary target assertion for garbage collection is a theorem for the
   same terminating allocator whose methods refute generated same-key matching. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules OblTests Derived.
From Revive.FreshParam.Codex.Bridge Require Import Stacks.
From Revive.FreshParam.Codexv2.Research.Target Require Import GeneratorLaws.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import GarbageLaw.
Import ListNotations.

Lemma step_equation Σ m Σ' n : step Σ m Σ' n -> forall Γ Δ Φ B, Γ ⊢PLc m:B ->
 Γ ⨾ Δ ⨾ Φ ⊩ PEqC B m n.
Proof.
 induction 1; intros Γ Δ Φ B0 T; inversion T;subst;clear T;try discriminate.
 - inv_typed;apply D_BetaU;assumption.
 - inv_typed;eapply D_BetaLam;eassumption.
 - inv_typed;apply D_BetaTV;assumption.
 - inv_typed;apply D_BetaTC;assumption.
 - apply D_BetaTrue;assumption.
 - apply D_BetaFalse;assumption.
 - inv_typed;eapply D_BetaProd;eassumption.
 - apply D_Fix;assumption.
 - eapply D_CongApp;[eapply IHstep|];eassumption.
 - eapply D_CongTAppV;[eapply IHstep|];eassumption.
 - eapply D_CongTAppC;[eapply IHstep|];eassumption.
 - inv_typed;eapply D_ErrApp;eassumption.
 - inv_typed;apply D_ErrAppV;assumption.
 - inv_typed;apply D_ErrAppC;assumption.
Qed.

Lemma pure_equation m n : pure_steps m n -> forall Γ Δ Φ B, Γ ⊢PLc m:B -> Γ ⨾ Δ ⨾ Φ ⊩ PEqC B m n.
Proof.
 induction 1;intros Γ Δ Φ B T.
 - apply D_Refl,T_Thunk,T.
 - eapply eq_trans;[eapply step_equation;[exact (H [])|exact T]| |apply T_Thunk,T].
   apply IHpure_steps;exact (preservation _ _ _ _ _ (H []) _ _ T).
Qed.

Theorem forged_law : [] ⨾ [] ⨾ [] ⊩ law (var_vty 0) forged_gen.
Proof.
 apply D_AllTVI,D_AllTCI,D_AllVI.
 apply pure_equation.
 - unfold invoke,operation,forged_gen. do 6 (eapply PS_cons;[intro;solve [repeat econstructor]|cbn]).
   apply PS_refl.
 - unfold invoke; eapply T_App.
   + apply typed_operation with (D:=var_vty 1);[|reflexivity|reflexivity].
     apply weakenV. pose proof (typed_shiftV _ _ _ _ _ forged_gen_typed) as U.
     pose proof (typed_shiftC _ _ _ _ _ U) as T;rewrite renRen_vl in T. rewrite renRen_vty in T.
     exact T.
   + apply T_Thunk,T_Lam;[reflexivity|];apply T_Force,T_Var;reflexivity.
Qed.

Theorem object_garbage_does_not_imply_hit :
 ~ (forall g, [] ⊢PLv g : AbstractAlgebra.abstract_generator ->
     [] ⨾ [] ⨾ [] ⊩ law (var_vty 0) g ->
     [] ⨾ [] ⨾ [] ⊩ PEqC TObs (run_generated g) (Halt VTru)).
Proof.
 intro H;apply failure_separates;apply Adequacy.adequacy;[exact checked_instance|repeat constructor|].
 apply H;[exact forged_gen_typed|exact forged_law].
Qed.
Print Assumptions forged_law.
Print Assumptions object_garbage_does_not_imply_hit.

Definition generic_hit := PEqC TObs (AbstractAlgebra.comp AbstractAlgebra.schematic marked_test) (Halt VTru).
Definition guard := law (var_vty 0) (var_vl 0).
Lemma forged_specializes_guard :
 instP_vl guard forged_gen = law (var_vty 0) forged_gen.
Proof. reflexivity. Qed.
Lemma specializes_hit g : instP_vl generic_hit g = PEqC TObs (run_generated g) (Halt VTru).
Proof. reflexivity. Qed.
Theorem guarded_sequent_missing :
 ~ ([AbstractAlgebra.abstract_generator] ⨾ [] ⨾ [guard] ⊩ generic_hit).
Proof.
 intro D.
 assert (U : [] ⨾ [] ⨾ [] ⊩ PAllV AbstractAlgebra.abstract_generator (PImp guard generic_hit)).
 { apply D_AllVI,D_ImpI,D. }
 pose proof (D_AllVE _ _ _ _ _ _ U forged_gen_typed) as S.
 change ([] ⨾ [] ⨾ [] ⊩ PImp (instP_vl guard forged_gen) (instP_vl generic_hit forged_gen)) in S.
 rewrite forged_specializes_guard in S. rewrite specializes_hit in S.
 apply failure_separates,Adequacy.adequacy;[apply checked_instance|repeat constructor|].
 eapply D_ImpE;[exact S|exact forged_law].
Qed.
Print Assumptions guarded_sequent_missing.
