(* Equality at a single execution compares two copies of that execution,
   including its name store and all saved relations. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import Syntax Typing.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Edges.

Definition constant {J:Set}{X:Type} (x:X) := fun _:J=>x.
Definition pointwise {I X} (R:@family X I) := forall n J f w x y,(forall j,x j=y j)->R n J f w x->R n J f w y.
Definition at_index {I X} (R:@family X I) n (J:Set)(f:J->I) w j x y :=
 R n bool (constant(f j)) (pull n (constant j) w) (pair x y).
Definition saturation {I X} (R:@family X I) := forall n J f w x y,
 R n J f w x -> (forall j,at_index R n J f w j (x j) (y j)) -> R n J f w y.
Definition span {I X} (R:@family X I) := admissible R /\ pointwise R /\ saturation R.

Lemma span_along (I J:Set) (f:J->I) X (R:@family X I) : span R ->span (along f R).
Proof.
 intros [A [P S]];split;[apply admissible_along,A|];split.
 - intros n K g w x y E H;exact (P n K (compose f g) w x y E H).
 - intros n K g w x y H E;exact (S n K (compose f g) w x y H E).
Qed.
Lemma index_domain I X (R:@family X I) : natural R ->pointwise R ->
 forall n J f w x j,R n J f w x->at_index R n J f w j (x j)(x j).
Proof.
 intros N E n J f w x j H;apply (E _ _ _ _ (compose x (constant j))).
 - intros [];reflexivity.
 - exact (N n J f w x H bool (constant j)).
Qed.
Lemma index_sym I X (R:@family X I) : natural R ->pointwise R ->
 forall n J f w j x y,at_index R n J f w j x y->at_index R n J f w j y x.
Proof.
 intros N E n J f w j x y H.
 specialize (N n bool (constant(f j)) (pull n (constant j) w) (pair x y) H bool negb).
 rewrite pull_compose in N. unfold at_index;apply (E _ _ _ _ (compose (pair x y) negb));[intros [];reflexivity|exact N].
Qed.
Lemma index_repeat I X (R:@family X I) n (J:Set) f w j (i:bool) x y :
 at_index R n bool (constant(f j)) (pull n (constant(j:J)) w) i x y <-> at_index R n J f w j x y.
Proof. unfold at_index;rewrite pull_compose;reflexivity. Qed.
Theorem index_per I X (R:@family X I) : span R -> forall n J f w j,
 (forall x y,at_index R n J f w j x y ->at_index R n J f w j y x) /\
 (forall x y z,at_index R n J f w j x y->at_index R n J f w j y z->at_index R n J f w j x z).
Proof.
 intros [[N [M D]] [P S]] n J f w j;split;[apply index_sym;assumption|].
 intros x y z E F;apply (S n bool (constant(f j)) (pull n (constant j) w) (pair x y));[exact E|].
 intros [|];[apply index_repeat,F|]. exact (index_domain I X R N P n bool (constant(f j)) (pull n (constant j) w) (pair x y) false E).
Qed.
Lemma index_future I X (R:@family X I) : admissible R -> forall n J f w j x y k u,
 access n w k u->at_index R n J f w j x y->at_index R k J f u j x y.
Proof. intros A n J f w j x y k u E H;eapply (along_access _ _ _ A);[exact H|apply access_pull,E]. Qed.
Lemma index_pull I X (R:@family X I) n (J:Set) f w (K:Set) (g:K->J) i x y :
 at_index R n K (compose f g) (pull n g w) i x y <-> at_index R n J f w (g i) x y.
Proof. unfold at_index;rewrite pull_compose;reflexivity. Qed.
Lemma index_along I X (R:@family X I) n J f K g w j x y :
 at_index (@along _ I J f R) n K g w j x y <-> at_index R n K (compose f g) w j x y.
Proof. reflexivity. Qed.
Print Assumptions index_per.
