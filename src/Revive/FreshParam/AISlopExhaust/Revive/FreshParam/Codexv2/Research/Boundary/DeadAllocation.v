(* Deleting a binder for an unused fresh case is a native equation, including
   when the binder occurs under a thunk, a fixpoint, or a named-sum branch. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import WrapperSubst Stacks.
From Revive.FreshParam.Codexv2.Research.Parametric Require Garbage.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Congruence
 Patterns Values LocalRules Strengthening NativeCongruence.
Import ListNotations.

Lemma discharge_sound Γ A k B : FPL ∣ [] ∣ TCase A::Γ ⊢c k:B ->
 equation Γ B (New A k) (Garbage.discharge A k).
Proof.
 intros T;destruct (Garbage.discharge_shape A k) as [E|(m & K & E)];rewrite E.
 - apply reflexivity_rule,T_New;[reflexivity|exact T].
 - rewrite K in T|-*;apply equation_rule;[apply T_New;[reflexivity|exact T]|exact (drop_variable Γ (TCase A) m B T)|apply drop].
Qed.
Theorem normalization :
 (forall S Γ v A, FPL ∣ S ∣ Γ ⊢v v:A -> S=[] -> vequation Γ A v (Garbage.V v)) /\
 (forall S Γ m B, FPL ∣ S ∣ Γ ⊢c m:B -> S=[] -> equation Γ B m (Garbage.C m)).
Proof.
 apply (typed_ind FPL);intros;subst;cbn [Garbage.V Garbage.C].
 all:repeat match goal with E : ?s=[] -> _ |- _ => specialize (E eq_refl) end.
 - apply value_refl,T_Var;assumption.
 - apply value_refl,T_True.
 - apply value_refl,T_False.
 - apply value_pair;assumption.
 - apply value_thunk;assumption.
 - eapply inject_congr;eassumption.
 - apply value_refl,T_Name;[reflexivity|assumption].
 - apply force_value;assumption.
 - eapply (context_rule _ _ _ _ (CLam _ CHole));[eassumption|constructor;[exact I|constructor]].
 - eapply eq_apply;eassumption.
 - eapply (context_rule _ _ _ _ (CTLamV CHole));[eassumption|constructor;constructor].
 - eapply (context_rule _ _ _ _ (CTAppV CHole _));[eassumption|constructor;[exact I|constructor]].
 - eapply (context_rule _ _ _ _ (CTLamC CHole));[eassumption|constructor;constructor].
 - eapply (context_rule _ _ _ _ (CTAppC CHole _));[eassumption|constructor;[exact I|constructor]].
 - eapply eq_branch;eassumption.
 - eapply eq_split;eassumption.
 - apply halt_value;assumption.
 - apply reflexivity_rule,T_Err;exact I.
 - eapply (context_rule _ _ _ _ (CFix _ CHole));[eassumption|constructor;[exact I|constructor]].
 - eapply transitivity_rule.
   + eapply (context_rule _ _ _ _ (CNew _ CHole));[eassumption|constructor;[reflexivity|constructor]].
   + apply discharge_sound;match goal with E:equation _ _ _ _ |- _ => exact (proj2 (equation_typed _ _ _ _ E)) end.
 - eapply sum_congr;eassumption.
Qed.
Theorem value_normalization Γ A v : FPL ∣ [] ∣ Γ ⊢v v:A -> vequation Γ A v (Garbage.V v).
Proof. intro T;exact (proj1 normalization _ _ _ _ T eq_refl). Qed.
Theorem computation_normalization Γ B m : FPL ∣ [] ∣ Γ ⊢c m:B -> equation Γ B m (Garbage.C m).
Proof. intro T;exact (proj2 normalization _ _ _ _ T eq_refl). Qed.
Corollary contextually_sound Γ B m : FPL ∣ [] ∣ Γ ⊢c m:B -> Γ ⊢FPL m ≅ Garbage.C m:B.
Proof. intro T;apply sound,computation_normalization,T. Qed.
Print Assumptions computation_normalization.
Print Assumptions contextually_sound.
