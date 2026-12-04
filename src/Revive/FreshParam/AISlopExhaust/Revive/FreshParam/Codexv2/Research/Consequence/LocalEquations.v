(* Introducing a locally scoped case for a pure PL abstraction is an
   equation of native FPL, including under arbitrary higher-order binders. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import
 Kernel Universal Congruence Values LocalRules.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import LocalPrograms.
Import ListNotations.

Lemma local_case Γ B m n : equation Γ B m n ->
 equation Γ B (insert true m) n.
Proof.
 intro E;destruct (equation_typed _ _ _ _ E) as [Tm Tn].
 eapply transitivity_rule;[|exact E].
 apply equation_rule;[apply T_New;[reflexivity|apply typed_cwk,Tm]|exact Tm|apply Kernel.drop].
Qed.

Theorem introduced :
 (forall Γ v A p, localV Γ v A p -> vequation Γ A (elabV true v) v) /\
 (forall Γ m B p, localC Γ m B p -> equation Γ B (elabC true m) m).
Proof.
 apply local_ind;intros;cbn [elabV elabC].
 - apply value_refl,T_Var;assumption.
 - apply value_refl,T_True.
 - apply value_refl,T_False.
 - apply value_pair;assumption.
 - apply value_thunk;assumption.
 - apply force_value;assumption.
 - eapply (context_rule _ _ _ _ (CLam _ CHole));[eassumption|constructor;[exact I|constructor]].
 - eapply eq_apply;eassumption.
 - eapply (context_rule _ _ _ _ (CTLamV CHole));[apply local_case;eassumption|repeat constructor].
 - eapply (context_rule _ _ _ _ (CTAppV CHole _));[eassumption|constructor;[exact I|constructor]].
 - eapply (context_rule _ _ _ _ (CTLamC CHole));[eassumption|repeat constructor].
 - eapply (context_rule _ _ _ _ (CTAppC CHole _));[eassumption|constructor;[exact I|constructor]].
 - eapply eq_branch;eassumption.
 - eapply eq_split;eassumption.
 - apply halt_value;assumption.
 - apply reflexivity_rule,T_Err;exact I.
 - eapply (context_rule _ _ _ _ (CFix _ CHole));[eassumption|constructor;[exact I|constructor]].
Qed.

Theorem local_equation Γ B m : Γ ⊢PLc m : B -> equation Γ B (elabC true m) m.
Proof.
 intros T;destruct (proj2 LocalRules.total _ _ _ _ T) as [p D].
 exact (proj2 introduced _ _ _ _ D).
Qed.
Print Assumptions local_equation.
