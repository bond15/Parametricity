(* The read and write conditions determine exactly the closure of a
   relation under pairs of term observers. *)
Section tests.
  Context {Value Observer Answer : Type}.
  Variable observe : Observer -> Value -> Answer.
  Variable R : Value -> Value -> Prop.
  Variable agrees : Answer -> Answer -> Prop.
  Hypothesis agrees_refl : forall a, agrees a a.
  Hypothesis agrees_trans : forall a b c, agrees a b -> agrees b c -> agrees a c.

  Definition perpendicular (f g : Observer) :=
    forall x y, R x y -> agrees (observe f x) (observe g y).
  Definition closure (x y : Value) :=
    forall f g, perpendicular f g -> agrees (observe f x) (observe g y).
  Definition observational_equality (x y : Value) :=
    forall f, agrees (observe f x) (observe f y).

  Theorem read_write_iff_observation_closure :
    ((forall f, perpendicular f f) /\ (forall x, closure x x)) <->
    (forall x y, closure x y <-> observational_equality x y).
  Proof.
    split.
    - intros [read write] x y; split.
      + intros C f; exact (C f f (read f)).
      + intros E f g t. eapply agrees_trans; [apply E|apply (write y f g t)].
    - intros H; split.
      + intros f x y r. apply (proj1 (H x y)); intros l q T; exact (T x y r).
      + intro x. apply (proj2 (H x x)); intro f; apply agrees_refl.
  Qed.

  Corollary closed_relation_is_observational_equality :
    (forall x y, closure x y -> R x y) ->
    (forall f, perpendicular f f) -> (forall x, closure x x) ->
    forall x y, R x y <-> observational_equality x y.
  Proof.
    intros closed read write x y; split.
    - intros r f; exact (read f x y r).
    - intro E; apply closed; exact (proj2 (proj1 read_write_iff_observation_closure
                                            (conj read write) x y) E).
  Qed.
End tests.
Print Assumptions read_write_iff_observation_closure.
Print Assumptions closed_relation_is_observational_equality.
