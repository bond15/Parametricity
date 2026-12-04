(* Instantiate the ground fibre with actual target evaluation. The unbounded
   choice compares the standard Boolean and error observations. The bounded
   choice also counts dynamic case inspections; it supports a one-inspection
   guarded rule. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Dynamic Spans.
Import ListNotations.

Definition experiment := list vty -> cm -> list vty -> cm ->Prop.
Definition uniform (O:nat->experiment) (I:Set) : @family cm I := fun n J f w ms=>
 forall i j,O n (heap w i)(ms i)(heap w j)(ms j).
Definition observe (O:nat->experiment) (I:Set) := throughout(uniform O I).
Lemma observe_tracks O (I J:Set) (f:J->I):equivalent (observe O J) (along f (observe O I)).
Proof. intros n K g w xs;reflexivity. Qed.
Definition symmetric (O:nat->experiment) := forall n L m J p,O n L m J p->O n J p L m.
Definition transitive (O:nat->experiment) := forall n L m K p J q,O n L m K p->O n K p J q->O n L m J q.
Theorem observe_span O : symmetric O ->transitive O ->forall I,span(observe O I).
Proof.
 intros Sym Trans I;split;[apply throughout_good|];split.
 - intros n J f w x y E H K g k u F i j;unfold compose;rewrite <- !E;exact (H K g k u F i j).
 - intros n J f w x y H E K g k u F i j.
   pose proof (future_coordinate I cm (observe O I) (throughout_good _ _ _) n J f w x y E K g k u F) as Z.
   assert (P:forall a,O k (heap u a)(x(g a))(heap u a)(y(g a))).
   { intro a;specialize (Z a);unfold at_index,observe in Z;apply now in Z.
     specialize (Z false true);unfold constant,pair in Z;rewrite !heap_pull in Z;exact Z. }
   eapply Trans;[apply Sym,P|]. eapply Trans;[apply (H K g k u F i j)|apply P].
Qed.

Definition exact_cost := CastDepth.compare.
Definition outcomes (_:nat) : experiment := fun L m K p=>Testing.observe L K m p.
Lemma cost_symmetric : symmetric exact_cost.
Proof. intros n L m J p;apply CastDepth.compare_sym. Qed.
Lemma cost_transitive : transitive exact_cost.
Proof. intros n L m K p J q;apply CastDepth.compare_trans. Qed.
Lemma outcomes_symmetric : symmetric outcomes.
Proof. intros n L m J p;apply Testing.obs_sym. Qed.
Lemma outcomes_transitive : transitive outcomes.
Proof. intros n L m K p J q;apply Testing.obs_trans. Qed.

(* The class of answer spans may now be narrowed by a native admissibility
   condition. The following example checks all constructors against actual
   operational observations with the largest span class. *)
Definition all_answers (I:Set)(r:@family cm I):=True.
Definition native_value O := valueT (observe O) dynamic (fun _ r=>span r) (fun I r=>span r /\ all_answers I r).
Definition native_computation O := compT (observe O) dynamic (fun _ r=>span r) (fun I r=>span r /\ all_answers I r).
Corollary native_observational_PER B I(e:env I) :regular e ->
 forall n J f w j,let Eq:=at_index(native_computation outcomes B I e) n J f w j in
 (forall x y,Eq x y->Eq y x) /\ (forall x y z,Eq x y->Eq y z->Eq x z).
Proof.
 apply (native_diagonal_per (observe outcomes) all_answers (observe_span _ outcomes_symmetric outcomes_transitive)
   (observe_tracks outcomes) (fun _ _ _ _ _=>Logic.I) B I e).
Qed.
Print Assumptions native_observational_PER.
