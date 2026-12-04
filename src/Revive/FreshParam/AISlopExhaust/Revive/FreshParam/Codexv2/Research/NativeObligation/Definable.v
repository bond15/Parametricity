(* A closed native predicate already expresses the obstruction to
   unconditional discharge of a fresh case. Interpret the actual Church
   encodings from PLLogic over the ordinary increasing typed heaps. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic Safety.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions Require Import LogicalTags.
Import ListNotations.
Definition proposition := list vty -> Prop.
Definition implication (p q:proposition) w := forall u,future w u -> p u -> q u.
Definition propositions (p:proposition -> proposition) w :=
 forall u,future w u -> forall q,growing q -> p q u.
Definition value_types (p:vty -> proposition) w := forall u,future w u -> forall A,p A u.
Definition values A (p:proposition) w :=
 forall u,future w u -> forall x,FPL ∣ u ∣ [] ⊢v x:A -> p u.
(* Spectrum needed here: predicates of sort Prop, implication, and
   quantification of types and values with value-independent bodies. *)
Fixpoint fragment e :=
 match e with
 | var_ltm _ => true
 | PImp p q => andb (fragment p) (fragment q)
 | PAllL LProp p | PAllTV p | PAllV _ p => fragment p
 | _ => false
 end.
Fixpoint truth e (a:nat->vty) (d:nat->proposition) : proposition :=
 match e with
 | var_ltm i => d i
 | PImp p q => implication (truth p a d) (truth q a d)
 | PAllL LProp p => propositions (fun r=>truth p a (scons r d))
 | PAllTV p => value_types (fun A=>truth p (scons A a) d)
 | PAllV A p => values (subst_vty a var_cty A) (truth p a d)
 | _ => fun _=>False
 end.

Lemma future_trans u v w : future u v -> future v w -> future u w.
Proof. intros [a ->] [b ->];exists (a++b);symmetry;apply app_assoc. Qed.
Lemma from_future p w : growing p -> p w -> forall u,future w u -> p u.
Proof. intros H P u U;apply (H w u U P). Qed.
Lemma case_grows A : growing (has_case A).
Proof. intros w u [tail ->] [k T];exists k;apply (proj1 (typed_store FPL)),T. Qed.
Definition key_somewhere w := exists A,has_case A w.
Lemma key_grows : growing key_somewhere.
Proof. intros w u W [A X];exists A;apply (case_grows A w u W X). Qed.

Definition existence A := PExV (TCase A) PTrue.
Definition some_name := PExTV (existence (var_vty 0)).
Definition closed_relation := LLamV TBool (LLamV TBool some_name).
Lemma definable_formed G D : G ⨾ D ⊢ₗF closed_relation:Rel TBool TBool.
Proof. apply FL_LamV,FL_LamV;unfold some_name,existence,PExTV,PExV,PTrue,PFalse,lift_ltm;
 cbn;repeat first [apply FL_AllL|apply FL_AllTV|apply FL_AllV|apply FL_Imp|apply FL_Var;reflexivity]. Qed.
Lemma included : fragment some_name=true.
Proof. reflexivity. Qed.
Lemma truth_top d a w : truth PTrue a d w.
Proof. cbn;unfold implication;auto. Qed.
Lemma truth_existence a d A w :
 truth (existence A) a d w <-> has_case (subst_vty a var_cty A) w.
Proof.
 split.
 - intro H. apply (H w (future_id w) _ (case_grows _) w (future_id w)).
   intros u U x X z Z _. exists x. destruct Z as [tail ->];apply (proj1 (typed_store FPL)),X.
 - intros Q u U r R v V K.
   destruct (case_grows _ w v (future_trans w u v U V) Q) as [k T].
   apply (K v (future_id v) k T v (future_id v)),truth_top.
Qed.
Theorem represented a d w : truth some_name a d w <-> key_somewhere w.
Proof.
 split.
 - intro H. apply (H w (future_id w) _ key_grows w (future_id w)).
   intros u U A v V K. exists A. apply (proj1 (truth_existence (scons A a) (scons key_somewhere d) (var_vty 0) v)).
   exact K.
 - intros Q u U r R v V K. destruct (key_grows w v (future_trans w u v U V) Q) as [A X].
   apply (K v (future_id v) A v (future_id v)).
   apply (proj2 (truth_existence (scons A a) (scons r d) (var_vty 0) v)),X.
Qed.
Lemma empty_false a d : ~truth some_name a d [].
Proof. intro H;destruct (proj1 (represented _ _ _) H) as [A X];exact (no_initial_case A X). Qed.
Theorem definable_separator a d :
 tagged_all (truth some_name a d) [] /\ ~truth some_name a d [].
Proof.
 split;[intros u U A Q k T;apply represented;exists A,k;exact T|apply empty_false].
Qed.
Print Assumptions definable_separator.
