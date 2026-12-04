(* A test compares two chosen executions through independently chosen strict
   stacks. Both executions get the same budget of dynamic case inspections. *)
From Stdlib Require Import List Lia.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Export Physical.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Dynamic Spans.
Import ListNotations.

Definition accepts {I:Set} n (w:world n I) (xs:I->cm) i j s t :=
  CastDepth.compare n (heap w i) (execute s (xs i)) (heap w j) (execute t (xs j)).

Definition tester {I J:Set} (R:@family cm I) n (f:J->I) w i j s t :=
  forall k u, access n w k u -> forall xs, R k J f u xs -> accepts k u xs i j s t.

Definition local_tests {I:Set} (R:@family cm I) : family I := fun n J f w xs =>
  forall i j s t, Forall strict s -> Forall strict t -> tester R n f w i j s t ->
    accepts n w xs i j s t.

Definition closed {I:Set} (R:@family cm I) :=
  forall n J f w xs, throughout (local_tests R) n J f w xs -> R n J f w xs.

Lemma tester_future {I J:Set} (R:@family cm I) n (f:J->I) w i j s t :
  tester R n f w i j s t ->
  forall k u, access n w k u -> tester R k f u i j s t.
Proof. unfold tester. intros H k u F h v G. apply H. eapply access_trans;eassumption. Qed.

Lemma local_intro {I:Set} (R:@family cm I) n J f w xs :
  R n J f w xs -> local_tests R n J f w xs.
Proof. intros H i j s t _ _ T. apply T; [constructor|assumption]. Qed.

Lemma closure_intro {I:Set} (R:@family cm I) : admissible R ->
  forall n J f w xs, R n J f w xs -> throughout (local_tests R) n J f w xs.
Proof.
  intros A n J f w xs H K g k u F. apply local_intro.
  eapply along_access; [exact A|apply (proj1 A),H|exact F].
Qed.

Lemma closure_idempotent {I:Set} (R:@family cm I) :
  closed (throughout (local_tests R)).
Proof.
  intros n J f w xs E K g k u F i j s t S T V. apply (E K g k u F i j s t S T).
  intros l v P ys H. apply now in H. apply H; [exact S|exact T|].
  eapply tester_future; eassumption.
Qed.

Lemma closed_along {I J:Set} (f:J->I) (R:@family cm I) :
  closed R -> closed (along f R).
Proof.
  intros A n K g w xs H. apply A. exact H.
Qed.

Lemma ground_closed I : closed (observe exact_cost I).
Proof.
  intros n J f w xs H K g k u F i j.
  apply (H K g k u F i j [] [] (Forall_nil _) (Forall_nil _)).
  intros l v A ys T. apply now in T. exact (T i j).
Qed.

Definition V := valueT (observe exact_cost) dynamic (fun _ P=>span P) (fun _ R=>span R /\ closed R).
Definition C := compT (observe exact_cost) dynamic (fun _ P=>span P) (fun _ R=>span R /\ closed R).
Arguments V _ {_} _.
Arguments C _ {_} _.

Definition well_formed {I} (e:env I) :=
   (forall x, span (valvar e x)) /\ (forall x, span (compvar e x) /\ closed (compvar e x)).

Lemma well_formed_regular I (e:env I) : well_formed e -> regular e.
Proof. intros [P Q]. split; [exact P|intro x;apply Q]. Qed.
Lemma project_wf (I J:Set) (f:J->I) (e:env I) : well_formed e -> well_formed (project f e).
Proof.
 intros [P Q]. split; intro x.
 - apply span_along,P.
 - split; [apply span_along,Q|apply closed_along,Q].
Qed.
Lemma addV_wf I (e:env I) R : span R -> well_formed e -> well_formed (addV R e).
Proof. intros S [P Q]. split; [intros [|x];[exact S|apply P]|exact Q]. Qed.
Lemma addC_wf I (e:env I) R : span R -> closed R -> well_formed e -> well_formed (addC R e).
Proof. intros S C [P Q]. split; [exact P|intros [|x];[split;assumption|apply Q]]. Qed.

Lemma type_spans :
 (forall A I (e:env I), well_formed e -> span (V A e)) /\
 (forall B I (e:env I), well_formed e -> span (C B e)).
Proof.
  pose proof (native_type_spans (observe exact_cost) (fun _ P=>closed P)
    (observe_span _ cost_symmetric cost_transitive) (observe_tracks exact_cost)
    (fun I J f r C=>closed_along f r C)) as [Vspan Cspan].
  split;intros;[apply Vspan|apply Cspan];now apply well_formed_regular.
Qed.

Lemma access_compose n (J K L:Set) (g:K->J) (h:L->K) w k u l v :
  access n (pull n g w) k u -> access k (pull k h u) l v ->
  access n (pull n (compose g h) w) l v.
Proof. intros F G. eapply access_trans; [rewrite <-pull_compose;apply access_pull,F|exact G]. Qed.

Lemma related_future X (I J K:Set) (R:@family X I) n (f:J->I) w xs (g:K->J) k u :
  admissible R -> R n J f w xs -> access n (pull n g w) k u ->
  R k K (compose f g) u (compose xs g).
Proof.
  intros A H F. eapply along_access;[exact A|apply (proj1 A),H|exact F].
Qed.

Lemma type_project :
  (forall A (I J:Set)(f:J->I)(d:env J)(e:env I), tracks f d e ->
     equivalent (V A d) (along f (V A e))) /\
  (forall B (I J:Set)(f:J->I)(d:env J)(e:env I), tracks f d e ->
     equivalent (C B d) (along f (C B e))).
Proof. apply types_project; [apply observe_tracks|intros;red;reflexivity]. Qed.

Lemma arrow_closed A B I (e:env I) :
  admissible (V A e) -> closed (C B e) -> closed (C (TArr A B) e).
Proof.
  intros VA CB n J f w ms E K g k u F xs Hx. apply CB.
  intros L h l v G i j s t S T P.
  apply (E L (compose g h) l v (access_compose _ _ _ _ _ _ _ _ _ _ _ F G)
    i j (argument (xs (h i))::s) (argument (xs (h j))::t)).
  - constructor;[exact Logic.I|exact S].
  - constructor;[exact Logic.I|exact T].
  - intros a z U ys Hy. apply now in Hy. apply (P a z U (fun q=>App (ys q) (xs (h q)))).
    apply Hy. exact (related_future vl I K L (V A e) k (compose f g) u xs h a z VA Hx (access_trans _ _ _ _ _ _ _ G U)).
Qed.

Lemma allV_closed B I (e:env I) :
  (forall J (d:env J), well_formed d -> closed (C B d)) ->
  well_formed e -> closed (C (TAllV B) e).
Proof.
  intros CB W n J f w ms E K g k u F As r AR SR. apply CB.
  { apply addV_wf; [exact SR|apply project_wf,W]. }
  intros L h l v G i j s t S T P.
  apply (E L (compose g h) l v (access_compose _ _ _ _ _ _ _ _ _ _ _ F G)
    i j (value_instance (As (h i))::s) (value_instance (As (h j))::t)).
  - constructor;[exact Logic.I|exact S].
  - constructor;[exact Logic.I|exact T].
  - intros a z U ys Hy. apply now in Hy.
    specialize (Hy (compose As h) (along h r) (admissible_along _ _ _ _ _ AR)
      (span_along _ _ _ _ _ SR)).
    apply (P a z U (fun q=>TAppV (ys q) (As (h q)))).
    exact (proj1 (proj2 type_project B _ _ h _ _ (variable_project_v I K L e (compose f g) h r)
      a L identifier z _) Hy).
Qed.

Lemma allC_closed B I (e:env I) :
  (forall J (d:env J), well_formed d -> closed (C B d)) ->
  well_formed e -> closed (C (TAllC B) e).
Proof.
  intros CB W n J f w ms E K g k u F As r AR [SR CR]. apply CB.
  { apply addC_wf; [exact SR|exact CR|apply project_wf,W]. }
  intros L h l v G i j s t S T P.
  apply (E L (compose g h) l v (access_compose _ _ _ _ _ _ _ _ _ _ _ F G)
    i j (comp_instance (As (h i))::s) (comp_instance (As (h j))::t)).
  - constructor;[exact Logic.I|exact S].
  - constructor;[exact Logic.I|exact T].
  - intros a z U ys Hy. apply now in Hy.
    specialize (Hy (compose As h) (along h r) (admissible_along _ _ _ _ _ AR)
      (conj (span_along _ _ _ _ _ SR) (closed_along h r CR))).
    apply (P a z U (fun q=>TAppC (ys q) (As (h q)))).
    exact (proj1 (proj2 type_project B _ _ h _ _ (variable_project_c I K L e (compose f g) h r)
      a L identifier z _) Hy).
Qed.

Theorem type_closed B : forall I (e:env I), well_formed e -> closed (C B e).
Proof.
 induction B; intros I e W.
 - apply W.
 - apply ground_closed.
 - apply arrow_closed;[apply (proj1 (proj1 type_spans _ _ _ W))|apply IHB,W].
 - apply allV_closed;assumption.
 - apply allC_closed;assumption.
Qed.
