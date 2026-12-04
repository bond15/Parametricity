(* A one-sided projection recovers its native computation domain even after
   closing the pasted predicate under strict tests. This supplies the typed
   endpoints required by the induction hypothesis for a mixed fixpoint. *)
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Families Reindex Endpoint.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality Recursion EndpointLaws RelatedFixpoints PredicateSpans AdmissiblePredicates RelativePredicates.

Lemma hull_endpoint {I:Set}(P Q:@family cm I)(D:predicate cm I)(s:bool):
 computation P ->computation Q->stable P Q D->
 equivalent (along (fun i=>(s,i))(hull(pasted P Q D))) (if s then Q else P).
Proof.
 intros [SP CP][SQ CQ] SD n J f w x;split.
 - intro H;assert(Closed:closed(if s then Q else P)) by (destruct s;assumption).
   apply Closed;intros K g k u F i j a b A B Test;apply(H K g k u F i j a b A B).
   intros l v G z Z;apply(Test l v G z);exact(pasted_side P Q D l K (fun i=>(s,f(g i))) v z i s (proj1(proj2 SP)) (proj1(proj2 SQ)) (fun _=>eq_refl) Z).
 - intro X;apply closure_intro;[apply pasted_admissible;[apply SP|apply SQ|exact SD]|].
   destruct s;[right;left|left];split;[exact X|reflexivity|exact X|reflexivity].
Qed.
Theorem relative_errors {I J:Set}(P Q:@family cm I)(D:predicate cm I) n (f:J->I) w:
 computation P->computation Q->relative_relation P Q D->D n J f w (constant Err)(constant Err).
Proof.
 intros [SP CP][SQ CQ][SD [Rep Loc]];apply Rep;[apply errors_related,CP|apply errors_related,CQ|apply mixed_pointed;[apply hull_pointwise|apply closure_idempotent]].
Qed.
Theorem relative_fixpoints {I J:Set}(P Q:@family cm I)(D:predicate cm I) n (f:J->I) w (B C:J->cty)(m p:J->cm):
 computation P -> computation Q ->relative_relation P Q D ->
 (forall x,P n J f w x -> P n J f w (fun i=>vsubst1(m i)(VThunk(x i)))) ->
 (forall y,Q n J f w y -> Q n J f w (fun i=>vsubst1(p i)(VThunk(y i)))) ->
 (forall x y,P n J f w x ->Q n J f w y ->D n J f w x y ->
   D n J f w (fun i=>vsubst1(m i)(VThunk(x i)))(fun i=>vsubst1(p i)(VThunk(y i)))) ->
 D n J f w (fun i=>Fix(B i)(m i))(fun i=>Fix(C i)(p i)).
Proof.
 intros HP HQ Rel L R Step;destruct HP as [SP CP];destruct HQ as [SQ CQ];destruct Rel as [SD [Rep Loc]].
 apply Rep;[apply fix_related;[apply SP|exact CP|exact L]|apply fix_related;[apply SQ|exact CQ|exact R]|].
 unfold mixed;set (S:=hull(pasted P Q D)).
 apply(hull_pointwise _ _ _ _ _ (fun i=>Fix(choose B C i)(choose m p i)));[intros [[] j];reflexivity|].
 apply fix_related;[apply throughout_good|apply closure_idempotent|].
 intros xs H;set (x:=fun j=>xs(false,j));set (y:=fun j=>xs(true,j)).
 assert (M:mixed S n f w x y) by (unfold mixed,S;eapply hull_pointwise;[|exact H];intros [[] j];reflexivity).
 destruct(mixed_domains S n f w x y (proj1(throughout_good _ _ _)) M) as [Px Qy].
 apply (hull_endpoint P Q D false (conj SP CP)(conj SQ CQ) SD) in Px.
 apply (hull_endpoint P Q D true (conj SP CP)(conj SQ CQ) SD) in Qy.
 assert (M':mixed S n f w (fun j=>vsubst1(m j)(VThunk(x j)))(fun j=>vsubst1(p j)(VThunk(y j)))).
 { apply closure_intro;[apply pasted_admissible;[apply SP|apply SQ|exact SD]|].
   apply paste_pair;[exact SP|exact SQ|exact SD|apply L,Px|apply R,Qy|apply Step;[exact Px|exact Qy|apply Rep;assumption]]. }
 eapply hull_pointwise;[|exact M'];intros [[] j];reflexivity.
Qed.
Print Assumptions relative_fixpoints.
