(* A pair of tests may inspect the same coordinate. The test on each side
   is still a single strict stack. The freedom to reuse a coordinate is
   necessary for the unary domain restrictions in a binary PER semantics. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Operational Require Import Approximants FreshStacks.
Import ListNotations.

Definition configuration (I : Type) := I -> cm.
Definition predicate (I : Type) := list vty -> configuration I -> Prop.
Definition test {I : Type} (i j : I) (k l : list frame) s (x : configuration I) :=
  forall o, reached s (apply_stack k (x i)) o <-> reached s (apply_stack l (x j)) o.
Definition valid {I} (R : predicate I) s i j k l :=
  forall t, future s t -> forall x, R t x -> test i j k l t x.
Definition closure {I} (R : predicate I) s x :=
  forall i j k l, valid R s i j k l -> test i j k l s x.
Definition closed {I} (R : predicate I) := forall s x, closure R s x -> R s x.

Lemma future_refl s : future s s.
Proof. exists []; now rewrite app_nil_r. Qed.
Lemma future_trans s t u : future s t -> future t u -> future s u.
Proof. intros [a ->] [b ->]. exists (a++b); now rewrite app_assoc. Qed.
Lemma unit {I} (R : predicate I) s x : R s x -> closure R s x.
Proof. intros H i j k l V. apply V; [apply future_refl|assumption]. Qed.
Lemma closed_closure {I} (R : predicate I) : closed (closure R).
Proof.
  intros s x E i j k l V. apply E. intros t st y H. apply H.
  intros u tu z Rz. apply V; [eapply future_trans; eassumption|assumption].
Qed.
Lemma closure_mono {I} (R S : predicate I) :
  (forall s x, R s x -> S s x) -> forall s x, closure R s x -> closure S s x.
Proof. intros H s x E i j k l V. apply E. intros t st y Ry. apply V; auto. Qed.

Definition change {I J} (u:J -> I) (R : predicate J) : predicate I :=
  fun s x => R s (fun j => x (u j)).
Lemma closed_change {I J} (u:J -> I) (R : predicate J) : closed R -> closed (change u R).
Proof.
  intros C s x E. apply C. intros i j k l V. apply (E (u i) (u j) k l).
  intros t st y H. apply (V t st (fun h => y (u h)) H).
Qed.
Lemma closed_intersection {I A} (Rs : A -> predicate I) :
  (forall a, closed (Rs a)) -> closed (fun s x => forall a, Rs a s x).
Proof. intros C s x E a. apply C. revert E. apply closure_mono. auto. Qed.
Lemma closed_test {I} (i j:I) k l : closed (test i j k l).
Proof. intros s x E. apply E. intros t st y H; exact H. Qed.
Lemma closed_future_guard {I} (P:list vty -> Prop) (R:predicate I) :
  (forall s t, future s t -> P s -> P t) ->
  closed R -> closed (fun s x => P s -> R s x).
Proof.
  intros HP C s x E Ps. apply C. intros i j k l V. apply E.
  intros t st y Py. apply V; [exact st|apply Py; eauto].
Qed.

Lemma append_frames k l m :
  apply_stack l (apply_stack k m) = apply_stack (k ++ l) m.
Proof. revert m; induction k; simpl; auto. Qed.
Definition precompose {I} (frames:I -> list frame) (R:predicate I) : predicate I :=
  fun s x => R s (fun i => apply_stack (frames i) (x i)).
Lemma closed_precompose {I} (frames:I -> list frame) (R:predicate I) :
  closed R -> closed (precompose frames R).
Proof.
  intros C s x E. apply C. intros i j k l V. unfold test; rewrite !append_frames.
  apply E. intros t st y H. specialize (V t st (fun i=>apply_stack (frames i) (y i)) H).
  unfold test in *. now rewrite !append_frames in V.
Qed.

(* This includes synchronized allocation. The same prefix theorem applies
   to the two ends of a test even when they select the same coordinate. *)
Lemma closed_prefix {I} (R:predicate I) s t (x y:configuration I) :
  closed R -> future s t -> (forall i, steps s (x i) t (y i)) ->
  R t y -> R s x.
Proof.
  intros C st H Ry. apply C. intros i j k l V o.
  rewrite (head_prefix _ _ _ _ (stack_steps k _ _ _ _ (H i)) o),
          (head_prefix _ _ _ _ (stack_steps l _ _ _ _ (H j)) o).
  apply V; assumption.
Qed.

(* Compactness for native FPL fixpoints is inherited coordinatewise. *)
Lemma stack_compatible k : compatible (apply_stack k).
Proof.
  induction k as [|e k IH]; simpl; [intros b m n H; exact H|].
  intros b m n H. apply IH. destruct e; simpl; constructor; auto.
  apply (proj1 (ap_refl _)).
Qed.
Lemma closed_limits {I} (R:predicate I) s (xs:nat -> configuration I) (x:configuration I) :
  closed R -> (forall i, limit s (fun n => xs n i) (x i)) ->
  (forall n, R s (xs n)) -> R s x.
Proof.
  intros C L H. apply C. intros i j k l V o.
  rewrite (L i _ (stack_compatible k) o),(L j _ (stack_compatible l) o).
  split; intros [n E]; exists n; apply (V s (future_refl _) _ (H n) o), E.
Qed.

Print Assumptions closed_prefix.
Print Assumptions closed_change.
Print Assumptions closed_limits.
