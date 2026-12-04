(* A closed payload is invariant under type substitution. Replacing the
   free value variables with Bool and the free computation variables with
   Obs decides this property, including underneath both kinds of binder. *)
From Stdlib Require Import List Bool PeanoNat.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import Typing.

Fixpoint value_type_eq (A B : vty) {struct A} : {A = B} + {A <> B}
with computation_type_eq (A B : cty) {struct A} : {A = B} + {A <> B}.
Proof.
  - decide equality; first [apply Nat.eq_dec|apply value_type_eq|apply computation_type_eq].
  - decide equality; first [apply Nat.eq_dec|apply value_type_eq|apply computation_type_eq].
Defined.

Definition closed_type A := forall values computations, subst_vty values computations A = A.
Definition closed_PL_type A := plV A = true /\ closed_type A.
Definition grounded A := subst_vty (fun _ => TBool) (fun _ => TObs) A.
Definition closed_typeb A := if value_type_eq (grounded A) A then true else false.
Definition closed_PL_typeb A := plV A && closed_typeb A.

Lemma grounded_closed A : closed_type (grounded A).
Proof. intros values computations;unfold grounded;rewrite substSubst_vty;apply ext_vty;reflexivity. Qed.

Lemma closed_type_decides A : closed_typeb A = true <-> closed_type A.
Proof.
  unfold closed_typeb;destruct (value_type_eq (grounded A) A) as [fixed|changed].
  - split;[intros _;rewrite <-fixed;apply grounded_closed|reflexivity].
  - split;[discriminate|intro closed;exfalso;apply changed,closed].
Qed.
Lemma closed_PL_type_decides A : closed_PL_typeb A = true <-> closed_PL_type A.
Proof. unfold closed_PL_typeb,closed_PL_type;rewrite andb_true_iff,closed_type_decides;reflexivity. Qed.

Lemma classify_sites (test : vty -> bool) (accept : vty -> Prop) :
  (forall A, test A = true <-> accept A) ->
  forall schemas, forallb test schemas = true <-> Forall accept schemas.
Proof.
  intros decides schemas. rewrite forallb_forall,Forall_forall.
  split;intros all A member;apply decides,all,member.
Qed.
