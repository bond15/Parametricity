From Stdlib Require Import List.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
Import ListNotations.

Section Tests.
  Context {I : Type} (test : I -> cm -> observed -> Prop).

  Definition adequate : Prop :=
    forall P, FPL ∣ [] ∣ [] ⊢c P : TObs -> forall o,
      reaches [] P o <-> exists i, test i P o.

  (* Well-typed ground computations can halt only with Booleans. *)
  Local Lemma halt_is_boolean P b :
    FPL ∣ [] ∣ [] ⊢c P : TObs -> halts P b -> b = VTru \/ b = VFls.
  Proof.
    intros typed (heap & run).
    pose proof (steps_typed _ _ _ _ _ run _ typed) as final_type.
    inversion final_type; subst. eapply canon_bool; eassumption.
  Qed.

  Lemma observations_determine_outcome P Q :
    FPL ∣ [] ∣ [] ⊢c P : TObs -> FPL ∣ [] ∣ [] ⊢c Q : TObs ->
    (forall o, reaches [] P o <-> reaches [] Q o) -> same_outcome P Q.
  Proof.
    intros Ptyped Qtyped agreement. split.
    - intros b. split; intro run.
      + destruct (halt_is_boolean _ _ Ptyped run) as [-> | ->].
        * exact (proj1 (agreement yes) run).
        * exact (proj1 (agreement no) run).
      + destruct (halt_is_boolean _ _ Qtyped run) as [-> | ->].
        * exact (proj2 (agreement yes) run).
        * exact (proj2 (agreement no) run).
    - exact (agreement error).
  Qed.

  Theorem adequacy_implies_agreement P Q :
    adequate -> FPL ∣ [] ∣ [] ⊢c P : TObs -> FPL ∣ [] ∣ [] ⊢c Q : TObs ->
    (forall i o, test i P o <-> test i Q o) -> same_outcome P Q.
  Proof.
    intros recognize Ptyped Qtyped invariant.
    apply (observations_determine_outcome _ _ Ptyped Qtyped). intro o.
    rewrite (recognize _ Ptyped o), (recognize _ Qtyped o).
    split; intros [i accepts]; exists i; apply (invariant i o); exact accepts.
  Qed.
End Tests.

Lemma outcome_observation P Q : same_outcome P Q ->
  forall o, reaches [] P o <-> reaches [] Q o.
Proof. intros [values errors] []; [apply values | apply values | exact errors]. Qed.
