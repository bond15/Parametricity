(* An admissible predicate has a canonical span closed under native
   strict observation tests. Equality, error and fixpoint induction
   hold for all such predicates. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Dynamic Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality EndpointLaws RelatedFixpoints PredicateSpans.
Import ListNotations.

Definition computation {I:Set}(P:@family cm I) := span P /\ closed P.
Definition localized {X I}(D:predicate X I) := forall n (J:Set) f w x y,(J->D n J f w x y)->D n J f w x y.
Definition admissible_relation {I:Set}(P Q:@family cm I)(D:predicate cm I) :=
 stable P Q D /\ closed(pasted P Q D) /\ localized D.

Lemma equality_stable {X I}(P:@family X I):span P->stable P P (equality P).
Proof.
 intro S;constructor.
 - intros n J f w x y H K g;exact (equal_future P n f w x y g n (pull n g w) S H (access_here _ _)).
 - intros n J f w x y H k u A;apply (equal_future P n f w x y identifier _ u S H);now rewrite pull_identity.
 - intros n J f w x y x' y' U V L R D.
   assert (Left:equal P n f w x x') by (apply (equal_iff _ _ _ _ _ _ S);auto).
   assert (Right:equal P n f w y y') by (apply (equal_iff _ _ _ _ _ _ S);auto).
   eapply equal_trans;[exact S|apply equal_sym;[exact S|exact Left]|].
   eapply equal_trans;[exact S|exact D|exact Right].
Qed.
Lemma closure_equiv {I:Set}(P Q:@family cm I): equivalent P Q -> closed P -> closed Q.
Proof.
 intros E CP n J f w x H;apply E,CP;intros K g k u F i j s t A B Tests.
 apply (H K g k u F i j s t A B);intros l v G z Z;apply (Tests l v G);apply E,Z.
Qed.
Theorem equality_admissible {I:Set}(P:@family cm I):computation P->admissible_relation P P (equality P).
Proof.
 intros [SP CP];split;[apply equality_stable,SP|].
 split.
 - eapply (closure_equiv (along (@snd bool I) P));[intros n J f w x;symmetry;apply pasted_identity,SP|apply closed_along,CP].
 - intros n J f w x y H;apply CP;intros K g k u F i j s t A B T.
   apply (closure_intro P (proj1 SP) _ _ _ _ _ (H(snd(g i))) K g k u F i j s t A B T).
Qed.
Lemma closed_pasting_typed {I:Set}(P Q:@family cm I)(D:predicate cm I):
 computation P -> computation Q -> admissible_relation P Q D -> computation(pasted P Q D).
Proof. intros [SP _] [SQ _] [SD [H All]];split;[apply pasted_span;assumption|exact H]. Qed.
Theorem relation_points {I J:Set}(P Q:@family cm I)(D:predicate cm I) n (f:J->I) w:
 computation P -> computation Q -> admissible_relation P Q D ->
 D n J f w (constant Err)(constant Err).
Proof.
 intros [SP CP][SQ CQ][SD [C All]]. apply All;intro j;apply (pasted_exact P Q D n J f w _ _ j SP SQ SD).
 apply mixed_pointed;[apply (pasted_span P Q D SP SQ SD)|exact C].
Qed.

Theorem relation_fixpoints {I J:Set}(P Q:@family cm I)(D:predicate cm I) n (f:J->I) w
 (B C:J->cty)(m p:J->cm):computation P ->computation Q ->admissible_relation P Q D ->
 (forall x y,P n J f w x ->Q n J f w y ->D n J f w x y ->
   D n J f w (fun j=>vsubst1(m j)(VThunk(x j)))(fun j=>vsubst1(p j)(VThunk(y j)))) ->
 (* As in the logical rule, each endomorphism is separately typed. *)
 (forall x,P n J f w x ->P n J f w (fun j=>vsubst1(m j)(VThunk(x j)))) ->
 (forall y,Q n J f w y ->Q n J f w (fun j=>vsubst1(p j)(VThunk(y j)))) ->
 D n J f w (fun j=>Fix(B j)(m j))(fun j=>Fix(C j)(p j)).
Proof.
 intros [SP CP][SQ CQ][SD [CD All]] Step L R. apply All;intro j.
 apply (pasted_exact P Q D n J f w _ _ j SP SQ SD). apply mixed_fixpoint;[apply pasted_span;assumption|exact CD|].
 intros x y Left Right M.
 apply (pasted_exact P Q D n J f w x y j SP SQ SD) in M as [X [Y T]].
 apply (pasted_exact P Q D n J f w _ _ j SP SQ SD);split;[apply L,X|]. split;[apply R,Y|apply Step;assumption].
Qed.
Print Assumptions equality_admissible.
Print Assumptions relation_points.
Print Assumptions relation_fixpoints.
