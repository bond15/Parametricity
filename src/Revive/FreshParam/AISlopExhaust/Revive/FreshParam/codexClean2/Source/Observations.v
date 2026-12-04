(* The operational interface of the PL model. A test includes any initial
   state of the observer and the finite answer it seeks. Only source steps
   and finite approximations to recursion enter the laws. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Export Unwind.

Record observations := {
  test : Type;
  accepts : test -> uc -> Prop;
  accepts_step : forall t m n, m ⤳ n -> (accepts t m <-> accepts t n);
  rejects_bottom : forall t stack m, ~ accepts t (plug stack (UFixN 0 m));
  accepts_fix : forall t stack m,
      accepts t (plug stack (UFix m)) <->
      exists n, accepts t (plug stack (UFixN n m))
}.
Arguments accepts {_} _ _.
Arguments accepts_step {_} _ _ _ _.
Arguments rejects_bottom {_} _ _ _.
Arguments accepts_fix {_} _ _ _.

Lemma accepts_steps {O} (t : test O) m n :
  m ⤳* n -> (accepts t m <-> accepts t n).
Proof.
  induction 1 as [|m n p step _ IH]; [reflexivity|].
  rewrite (accepts_step t m n step). exact IH.
Qed.

(* Ordinary terminating observations instantiate the same interface. *)
Definition pure_observations : observations.
Proof.
  refine {| test := { o : uc | obs o };
            accepts := fun t c => c ⇓ proj1_sig t |}.
  - intros [o Ho] m n Hmn. apply ueval_step, Hmn.
  - intros [o Ho] stack m. apply loop_no_eval, plug_step, US_Fix0.
  - intros [o Ho] stack m. split; [apply unwind_fix, Ho|].
    intros [n Hn]. eapply unwind_fixN; eassumption.
Defined.
