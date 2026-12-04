(* Values do not have eliminators at value type. A computation occurring
   in a value occurs under a thunk, where computation substitution applies. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv PLRules.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import
 Kernel Congruence Values Environments Positive Linking NativeCongruence.
Import ListNotations.

Definition put σ := subst_vl var_vty var_cty σ.
Lemma under_fill σ f x : put σ (fill_value f x)=fill_value (put (up_vl_vl σ) f) (put σ x).
Proof.
 unfold put,fill_value;rewrite !substSubst_vl;apply ext_vl;[reflexivity|reflexivity|].
 intros [|i];cbn;[reflexivity|]. unfold funcomp,up_vl_vl,scons;cbn;rewrite renSubst_vl;symmetry;apply idSubst_vl;reflexivity.
Qed.
Lemma typed_put G K σ x A : envtype G K σ -> FPL ∣ [] ∣ G ⊢v x:A -> FPL ∣ [] ∣ K ⊢v put σ x:A.
Proof. apply value_typed_instance. Qed.
Lemma lift_put G K s A : envtype G K s -> envtype (A::G) (A::K) (up_vl_vl s).
Proof. intros H [|i] U E;[cbn in E;injection E as <-;constructor;reflexivity|apply typed_wk,H,E]. Qed.
Lemma put_context G B m n C D A : FPL ∣ G ⊢ B ⇝v C : D ⊢ A -> equation G B m n ->
 forall K σ,envtype D K σ -> vequation K A (put σ (vplug C m)) (put σ (vplug C n)).
Proof.
 intros CT E;induction CT;intros K σ T;cbn [put subst_vl vplug].
 - apply value_pair_l;[apply IHCT,T|eapply typed_put;eassumption].
 - apply value_pair_r;[eapply typed_put;eassumption|apply IHCT,T].
 - apply value_thunk;eapply equation_instance;[eapply context_rule;[exact E|eassumption]|exact T].
 - eapply inject_left;[apply IHCT,T|eapply typed_put;eassumption].
 - eapply inject_right;[apply IHCT,T|eapply typed_put;eassumption].
Qed.
Theorem same_values G A v w : vequation G A v w -> forall K σ,envtype G K σ -> vequation K A (put σ v) (put σ w).
Proof.
 induction 1;intros K' σ Ten.
 - apply value_refl;eapply typed_put;eassumption.
 - apply value_sym;auto.
 - eapply value_trans;[apply IHvequation1|apply IHvequation2];assumption.
 - eapply put_context;eassumption.
 - rewrite !under_fill;eapply value_thunk_eta_under;[eapply typed_put;eassumption|eapply typed_put;[apply lift_put,Ten|eassumption]].
Qed.

Definition related G K (σ τ:nat->vl) := forall i A,nth_error G i=Some A -> vequation K A (σ i) (τ i).
Theorem related_operands G v A : FPL ∣ [] ∣ G ⊢v v:A -> forall K σ τ,related G K σ τ ->
 vequation K A (put σ v) (put τ v).
Proof.
 intro T;remember (@nil vty) as S eqn:U;induction T;intros K σ τ R;subst;cbn [put subst_vl].
 - eapply R;eassumption.
 - apply value_refl,T_True.
 - apply value_refl,T_False.
 - apply value_pair;[apply IHT1|apply IHT2];auto.
 - apply value_thunk;eapply environment_equations;[eassumption|exact R].
 - eapply inject_congr;[apply IHT1|apply IHT2];auto.
 - destruct n;discriminate.
Qed.
Theorem substitute_related G A v w : vequation G A v w -> forall K σ τ, related G K σ τ ->
 vequation K A (put σ v) (put τ w).
Proof.
 intros E K σ τ R;eapply value_trans.
 - eapply same_values;[exact E|intros i B H;exact (proj1 (veq_typed _ _ _ _ (R i B H)))].
 - eapply related_operands;[exact (proj2 (veq_typed _ _ _ _ E))|exact R].
Qed.
Print Assumptions substitute_related.
