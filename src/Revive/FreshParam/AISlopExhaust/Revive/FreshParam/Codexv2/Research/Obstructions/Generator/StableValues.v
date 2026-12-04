(* A native equality is stable when it is available after every typed
   substitution. The identity substitution recovers the native equation. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL LocalPrograms.
From Revive.FreshParam.Codexv2.Research.Parametric Require Garbage.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Values DeadAllocation.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import TypeInstances TypedDisplay Reindex Presentation.
Import ListNotations.

Definition substitution G K a b σ := Safety.subst_ok FPL a b σ [] G K.
Definition equal : value_relation := fun G A v w=>forall a b σ K,substitution G K a b σ ->
 vequation K (subst_vty a b A) (subst_vl a b σ v) (subst_vl a b σ w).

Lemma identity G : substitution G G var_vty var_cty var_vl.
Proof. intros i A H;rewrite instId'_vty;constructor;exact H. Qed.
Theorem native G A v w : equal G A v w -> vequation G A v w.
Proof. intro E;pose proof (E _ _ _ _ (identity G)) as H;now rewrite instId'_vty,!instId'_vl in H. Qed.
Lemma typed G A v w : equal G A v w -> G ⊢Fv v:A /\ G ⊢Fv w:A.
Proof. intro H;apply veq_typed,native,H. Qed.
Lemma sub_typed G K a b σ v A : substitution G K a b σ -> G ⊢Fv v:A ->
 K ⊢Fv subst_vl a b σ v : subst_vty a b A.
Proof. intros U H;exact (proj1 (Safety.typed_subst FPL) [] G v A H a b σ K I U). Qed.
Lemma reflexive G A v : G ⊢Fv v:A -> equal G A v v.
Proof. intros H a b σ K T;apply value_refl;eapply sub_typed;eassumption. Qed.
Lemma variable G i A : nth_error G i=Some A -> equal G A (var_vl i) (var_vl i).
Proof. intro H;apply reflexive,T_Var,H. Qed.
Lemma renaming_sub G K α β g : ren_ok α β g G K ->
 substitution G K (fun i=>var_vty (α i)) (fun i=>var_cty (β i)) (fun i=>var_vl (g i)).
Proof. intros E i A H;apply T_Var;rewrite E,H;cbn;rewrite rinstInst'_vty;reflexivity. Qed.
Lemma compose G K L a b σ c d τ :
 substitution G K a b σ -> substitution K L c d τ ->
 substitution G L (fun i=>subst_vty c d (a i)) (fun i=>subst_cty c d (b i)) (fun i=>subst_vl c d τ (σ i)).
Proof. intros E F i A H;pose proof (sub_typed _ _ _ _ _ _ _ F (E i A H)) as U;rewrite substSubst_vty in U;exact U. Qed.
Theorem act G A v w : equal G A v w -> forall a b σ K,substitution G K a b σ ->
 equal K (subst_vty a b A) (subst_vl a b σ v) (subst_vl a b σ w).
Proof. intros E a b σ K S c d τ L T;rewrite substSubst_vty,!substSubst_vl;
 eapply E;exact (compose _ _ _ _ _ _ _ _ _ S T). Qed.
Theorem renames_equal : renames equal.
Proof. intros G A v w E α β g K R;rewrite rinstInst'_vty,!rinstInst'_vl;eapply act;[exact E|apply renaming_sub,R]. Qed.
Theorem retypes_equal : retypes equal.
Proof. intros G A v w E a b;rewrite !(proj1 sv_sc);eapply act;[exact E|apply types_ok]. Qed.

Lemma equals_normal_forms G A v w : G ⊢Fv v:A -> G ⊢Fv w:A ->
 Garbage.V v=Garbage.V w -> equal G A v w.
Proof.
 intros V W E a b σ K T.
 eapply value_trans;[apply value_normalization;exact (sub_typed _ _ _ _ _ _ _ T V)|].
 rewrite (proj1 Garbage.substitution),E,<- (proj1 Garbage.substitution).
 apply value_sym,value_normalization;exact (sub_typed _ _ _ _ _ _ _ T W).
Qed.
Lemma source_fixed :
 (forall S G v A,PL ∣ S ∣ G ⊢v v:A -> Garbage.V v=v) /\
 (forall S G m B,PL ∣ S ∣ G ⊢c m:B -> Garbage.C m=m).
Proof. apply (typed_ind PL);intros;try discriminate;cbn [Garbage.C Garbage.V];congruence. Qed.
Theorem source : source_operands equal.
Proof.
 intros G A v V;pose proof (proj1 Literal.use_source _ _ _ _ V) as W.
 apply equals_normal_forms;[apply (proj1 (LocalPrograms.typed true)),W|exact W|].
 rewrite (proj1 Garbage.fresh_is_literal _ _ _ _ V).
 symmetry;exact (proj1 source_fixed _ _ _ _ V).
Qed.

From Revive.FreshParam.Codexv2.Research.Boundary Require ValueSubstitution.
Lemma typed_variables a b G : substitution G (tyG a b G) a b var_vl.
Proof. apply types_ok. Qed.
Lemma two_steps a b (σ τ:nat->vl) v :
 subst_vl a b τ (subst_vl var_vty var_cty σ v)=
 ValueSubstitution.put (fun i=>subst_vl a b τ (σ i)) (subst_vl a b var_vl v).
Proof. unfold ValueSubstitution.put;rewrite !substSubst_vl;apply ext_vl;intro i;unfold funcomp;cbn;
 rewrite ?instId'_vty,?instId'_cty;reflexivity. Qed.
Theorem substitutes_equal : substitutes equal.
Proof.
 intros G A v w E K s t R a b τ L T.
 rewrite !two_steps;eapply ValueSubstitution.substitute_related.
 - apply (E a b var_vl (tyG a b G)),typed_variables.
 - intros i U H;unfold tyG in H;rewrite nth_error_map in H;destruct (nth_error G i) as [X|] eqn:Q;[injection H as <-|discriminate].
   exact (R i X Q a b τ L T).
Qed.
Print Assumptions source.
Print Assumptions substitutes_equal.
