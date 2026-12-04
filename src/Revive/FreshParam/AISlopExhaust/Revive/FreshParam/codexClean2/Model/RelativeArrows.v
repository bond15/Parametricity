(* Each arrow test supplies a typed argument at every run. Pulling that
   entire pair of arguments to later mixed tables preserves its witnesses. *)
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality EndpointLaws RelatedFixpoints PredicateSpans AdmissiblePredicates RelativePredicates.

Definition arrow_pred {I:Set}(A B:@family vl I)(V:predicate vl I)(D:predicate cm I):predicate cm I :=
 fun n J f w m p=>forall (K:Set)(g:K->J) k u,access n (pull n g w) k u->
 forall x y,A k K (compose f g) u x->B k K (compose f g) u y->V k K (compose f g) u x y->
 D k K (compose f g) u (fun j=>App(m(g j))(x j))(fun j=>App(p(g j))(y j)).
Lemma arrow_coordinate {I J:Set}(A:@family vl I)(P:@family cm I) n (f:J->I) w m m' (x:J->vl):
 span A->span P->A n J f w x ->(forall j,at_index(arrow A P) n J f w j (m j)(m' j))->
 forall j,at_index P n J f w j (App(m j)(x j))(App(m' j)(x j)).
Proof.
 intros SA SP X Eq j;specialize(Eq j);unfold at_index in Eq;apply now in Eq.
 specialize(Eq (constant(x j)) (proj1(proj1 SA) _ _ _ _ _ X bool (constant j))).
 eapply(proj1(proj2 SP));[|exact Eq];intros [];reflexivity.
Qed.
Lemma arrow_pred_stable {I:Set}(A B:@family vl I)(V:predicate vl I)(P Q:@family cm I)(D:predicate cm I):
 span A ->span B->span P->span Q->stable P Q D->stable (arrow A P)(arrow B Q)(arrow_pred A B V D).
Proof.
 intros SA SB SP SQ SD;constructor.
 - intros n J f w m p H K g L h k u F x y X Y Vxy;rewrite pull_compose in F;exact(H L (compose g h) k u F x y X Y Vxy).
 - intros n J f w m p H k u F K g l v G x y X Y Vxy;apply(H K g l v);try assumption.
   eapply access_trans;[apply access_pull,F|exact G].
 - intros n J f w m p m' p' M N L R H K g k u F x y X Y Vxy.
   eapply(pred_respects SD _ _ _ _ (fun i=>App(m(g i))(x i))(fun i=>App(p(g i))(y i)));[exact(M K g k u F x X)|exact(N K g k u F y Y)| | |exact(H K g k u F x y X Y Vxy)].
   + apply(arrow_coordinate A P k (compose f g) u (compose m g)(compose m' g) x SA SP X).
     exact(future_coordinate I _ _ (throughout_good _ _ _) _ _ _ _ _ _ L _ _ _ _ F).
   + apply(arrow_coordinate B Q k (compose f g) u (compose p g)(compose p' g) y SB SQ Y).
     exact(future_coordinate I _ _ (throughout_good _ _ _) _ _ _ _ _ _ R _ _ _ _ F).
Qed.
Theorem arrow_for (O:observation_closure){I:Set}(A B:@family vl I)(V:predicate vl I)(P Q:@family cm I)(D:predicate cm I):
 span A -> span B -> stable A B V -> computation P -> computation Q -> relation_for O P Q D ->
 relation_for O (arrow A P)(arrow B Q)(arrow_pred A B V D).
Proof.
 intros SA SB SV [SP CP][SQ CQ] Rel;destruct Rel as [SD [Rep Loc]];split.
 - apply arrow_pred_stable;assumption.
 - split;[|intros n J f w m p H K g k u F x y X Y Vxy;apply Loc;intro i;apply(H(g i) K g k u F x y X Y Vxy)].
   intros n J f w m p M N H K g k u F x y X Y Vxy.
   set (h:=compose f g).
   eapply(observation_for O (arrow A P)(arrow B Q)(arrow_pred A B V D)(along h P)(along h Q)(pred_along h D)
     k h u (compose m g)(compose p g) (fun i=>argument(x i))(fun i=>argument(y i))).
   + apply relation_along_for;split;[exact SD|split;assumption].
   + exact(fun _=>Logic.I).
   + exact(fun _=>Logic.I).
   + exact(M K g k u F x X).
   + exact(N K g k u F y Y).
   + intros L a l v G z Z;set (b:=compose duplicates a).
     pose proof(related_future _ I K L A k h u x b l v (proj1 SA) X G) as X'.
     pose proof(related_future _ I K L B k h u y b l v (proj1 SB) Y G) as Y'.
     pose proof(pred_future A B V k h u x y b l v SV Vxy G) as V'.
     eapply(pasted_frame (arrow A P)(arrow B Q)(arrow_pred A B V D) (along h P)(along h Q)(pred_along h D)
       l (compose(mark h) a) a v z (fun i=>argument(x(b i)))(fun i=>argument(y(b i))));
       [exact(proj1(proj2(span_along _ _ h _ P SP)))|exact(proj1(proj2(span_along _ _ h _ Q SQ)))|reflexivity| | | |exact Z].
     * intros ms T;apply now in T;apply T,X'.
     * intros ps T;apply now in T;apply T,Y'.
     * intros ms ps _ _ T;apply(T L identifier l v);[rewrite pull_identity;constructor|exact X'|exact Y'|exact V'].
   + exact(mixed_future_for O _ _ _ _ _ _ g k u H F).
Qed.
Theorem relative_arrow {I:Set}(A B:@family vl I)(V:predicate vl I)(P Q:@family cm I)(D:predicate cm I):
 span A -> span B -> stable A B V -> computation P -> computation Q -> relative_relation P Q D ->
 relative_relation (arrow A P)(arrow B Q)(arrow_pred A B V D).
Proof. exact(arrow_for strict_observation A B V P Q D). Qed.
Print Assumptions relative_arrow.
