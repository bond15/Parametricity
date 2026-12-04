(* Between two interactions the compiler follows the native evaluator.
   Value applications remain evaluation frames. Type applications disappear,
   and each erased reduction removes a type application from the program. *)
From Stdlib Require Import List PeanoNat Lia Arith.Wf_nat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Erase OblTests Unwind.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Machine Traces.
From Revive.FreshParam.codexClean.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Bidirectional.
From Revive.FreshParam.codexClean2.Interaction Require Import Machine.
From Revive.FreshParam.codexClean2.Target Require Export Encoding.
Import ListNotations.

Section compiler.
Variable alloc : uv.
Variable names : nat -> uv.
Local Notation V := (value alloc names).
Local Notation C := (computation alloc names).

Fixpoint spine (k : stack) : list uv :=
  match k with
  | [] => []
  | argument x :: rest => V x :: spine rest
  | _ :: rest => spine rest
  end.

Lemma plug_spine k : Forall strict k -> forall m,
  C (execute k m) = plug (spine k) (C m).
Proof.
  induction 1 as [|a k strict_a _ IH]; intro m; [reflexivity|].
  cbn [execute]. rewrite IH. destruct a; contradiction || reflexivity.
Qed.

Hypothesis closed_alloc : closedV alloc.
Hypothesis closed_names : forall p, closedV (names p).

Lemma silent_step m n : ordinary m n ->
  C m ⤳ C n \/ (C m = C n /\ ntappC n < ntappC m).
Proof.
  intros [step zero]. remember [] as old in step at 1. remember [] as new in step at 1.
  induction step; cbn [computation value indexed_value indexed_computation cast_cost ntappC] in *;
    try discriminate; try solve [left; constructor].
  - left; rewrite (subst_one _ _ closed_alloc closed_names); constructor.
  - right; split; [symmetry; apply types_erase; assumption|].
    unfold tsubstV; rewrite (proj2 ntapp_tsubst); lia.
  - right; split; [symmetry; apply types_erase; assumption|].
    unfold tsubstC; rewrite (proj2 ntapp_tsubst); lia.
  - left; rewrite (subst_two _ _ closed_alloc closed_names); constructor.
  - left; rewrite (subst_one _ _ closed_alloc closed_names); constructor.
  - apply (f_equal (@length vty)) in Heqnew. rewrite length_app in Heqnew; cbn in Heqnew; lia.
  - destruct (IHstep Heqold Heqnew zero) as [E|[E Lt]].
    + left; apply US_App, E.
    + right; split; [now rewrite E|lia].
  - destruct (IHstep Heqold Heqnew zero) as [E|[E Lt]]; [left|right]; auto with arith.
  - destruct (IHstep Heqold Heqnew zero) as [E|[E Lt]]; [left|right]; auto with arith.
  - right; split; [reflexivity|lia].
  - right; split; [reflexivity|lia].
Qed.

Lemma silent_observes m n s o :
  ordinary m n -> (observes s (C m) o <-> observes s (C n) o).
Proof.
  intro E. destruct (silent_step _ _ E) as [P|[-> _]]; [apply pure_step,P|reflexivity].
Qed.
End compiler.

Inductive silent_path : cm -> cm -> Prop :=
| stay m : silent_path m m
| advance m n q : ordinary m n -> silent_path n q -> silent_path m q.

Lemma run_silent m n d h L first :
  silent_path m n -> run first (State d h L m) -> run first (State d h L n).
Proof.
  induction 1; intro R; [exact R|].
  apply IHsilent_path; eapply more; [exact R|apply internal,H].
Qed.

Inductive boundary h L : cm -> Prop :=
| b_observe o : boundary h L (observation o)
| b_create c : created c = h -> old_heap c = L -> Forall strict (before_new c) ->
    boundary h L (create_redex c)
| b_cast t : inspected t = h -> test_heap t = L -> Forall strict (before_cast t) ->
    boundary h L (cast_redex t).

Lemma action_boundary h L m K n : step L m K n ->
  (exists q, ordinary m q) \/ boundary h L m.
Proof.
  intro E; pose proof (action_of_step _ _ _ _ E h) as A.
  inversion A; subst; eauto using boundary.
Qed.

Lemma physical_observation f m o : atomsC f m = observation o -> m = observation o.
Proof.
  destruct m,o; cbn; intros H; try discriminate; try reflexivity; destruct v; cbn in H; congruence.
Qed.

Lemma advance_or_boundary h L m :
  FPL ∣ L ∣ [] ⊢c erase m : TObs -> (exists n, ordinary m n) \/ boundary h L m.
Proof.
  intro T; destruct (progress _ _ _ _ T) as [V|(K & n & E)].
  - right. destruct (terminal_obs _ _ _ T V) as [[v B]|B].
    + rewrite B in T. assert (v=VTru \/ v=VFls) by (inversion T;subst;eapply canon_bool;eassumption).
      destruct H as [-> | ->]; [apply (physical_observation _ _ yes) in B|apply (physical_observation _ _ no) in B];
        subst; constructor.
    + apply (physical_observation _ _ Replay.error) in B; subst; constructor.
  - pose proof (step_ready _ _ _ _ E) as D; unfold erase in D; rewrite renaming_ready in D.
    destruct (ready_step L m D) as (J & q & F); eapply action_boundary,F.
Qed.

Lemma execution_tail d s m o : executes d s m o -> forall n, m ⤳ n ->
  exists e, d = S e /\ executes e s n o.
Proof.
  intros H n E. inversion H; subst.
  - exfalso; eapply uterm_no_step; eassumption.
  - assert (n0=n) by (eapply ustep_det; eassumption). subst; eauto.
  - exfalso; eapply external_not_pure; eassumption.
Qed.

(* Exposure terminates even when the compiler erases consecutive type steps.
   The outer induction counts the observed execution. The inner induction
   counts type applications before the next realizer step. *)
Theorem expose alloc names (A : closedV alloc) (F : forall i, closedV (names i)) h L s o m :
  FPL ∣ L ∣ [] ⊢c erase m : TObs -> observes s (computation alloc names m) o ->
  exists n, silent_path m n /\ boundary h L n /\ observes s (computation alloc names n) o.
Proof.
  intros T [d run]. revert m T run.
  induction d as [d IH] using lt_wf_ind. intro m.
  remember (ntappC m) as count. revert m Heqcount.
  induction count as [count decrease] using lt_wf_ind. intros m size T run.
  destruct (advance_or_boundary h _ _ T) as [[n E]|at_boundary].
  - pose proof (preservation _ _ _ _ _ (ordinary_under logical _ _ E L) _ _ T) as N.
    destruct (silent_step _ _ A F _ _ E) as [P|[same fewer]].
    + destruct (execution_tail _ _ _ _ run _ P) as (e & -> & tail).
      destruct (IH e ltac:(lia) n N tail) as (q & path & stop & O).
      exists q; eauto using advance.
    + rewrite same in run.
      destruct (decrease (ntappC n) ltac:(lia) n eq_refl N run) as (q & path & stop & O).
      exists q; eauto using advance.
  - exists m. split; [constructor|]. split; [exact at_boundary|exists d;exact run].
Qed.
