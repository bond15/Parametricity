From Stdlib Require Import List.
From Revive.FreshParam Require Import PLRules.
Import ListNotations.

Definition extends {T} (G H:list T) :=
 forall i A, nth_error G i=Some A -> nth_error H i=Some A.
Lemma extends_cons {T} (G H:list T) A : extends G H -> extends (A::G) (A::H).
Proof. intros E [|i] t X;[exact X|exact (E _ _ X)]. Qed.
Lemma extends_map {A B} (f:A->B) G H : extends G H -> extends (map f G) (map f H).
Proof.
 intros E i t;rewrite !nth_error_map;destruct (nth_error G i) eqn:X;[rewrite (E _ _ X);trivial|discriminate].
Qed.
Lemma extends_tail {A} (G H:list A) : extends G (G++H).
Proof. intros i t T;rewrite nth_error_app1;[exact T|apply nth_error_Some;congruence]. Qed.
Lemma extends_program L :
 (forall S G v A,L ∣ S ∣ G ⊢v v:A -> forall H,extends G H -> L ∣ S ∣ H ⊢v v:A) /\
 (forall S G m B,L ∣ S ∣ G ⊢c m:B -> forall H,extends G H -> L ∣ S ∣ H ⊢c m:B).
Proof. apply typed_ind;intros;econstructor;unfold shiftV,shiftC in *;eauto using extends_cons,extends_map. Qed.
Definition extends_val := proj1 (extends_program PL).
Definition extends_comp := proj2 (extends_program PL).
Lemma extends_formula G D p t : G ⨾ D ⊢ₗ p:t -> forall H, extends G H -> H ⨾ D ⊢ₗ p:t.
Proof.
 induction 1;intros;econstructor;unfold shiftV,shiftC in *;
  eauto using extends_cons,extends_map,extends_val.
Qed.
Theorem extends_proof G D K p : G ⨾ D ⨾ K ⊩ p -> forall H, extends G H -> H ⨾ D ⨾ K ⊩ p.
Proof.
 induction 1;intros;try solve [econstructor;unfold shiftV,shiftC in *;
  eauto 6 using extends_cons,extends_map,extends_formula,extends_val,extends_comp].
Qed.
Print Assumptions extends_proof.
