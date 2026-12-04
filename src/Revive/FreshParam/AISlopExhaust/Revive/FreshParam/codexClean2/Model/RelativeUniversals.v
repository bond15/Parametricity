(* The same elimination argument works for value and computation binders.
   Their sorts differ in the objects and relations that they quantify over. *)
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality EndpointLaws RelatedFixpoints PredicateSpans AdmissiblePredicates RelativePredicates.

Definition pred_equivalent {X I}(D E:predicate X I) := forall n J f w x y,D n J f w x y <-> E n J f w x y.
Section universal.
Context {I:Set}{X:Type}{Annotation:Set}(instance_frame:Annotation->frame).
Context (sort:forall K:Set,@family X K->Prop)(relation:forall K:Set,@family X K->@family X K->predicate X K->Prop).
Definition body_family := forall (K:Set),(K->I)->@family X K->@family cm K.
Definition body_predicate := forall (K:Set),(K->I)->@family X K->@family X K->predicate X K->predicate cm K.
Definition all_type (S:body_family):@family cm I := throughout(fun n J f w m=>
 forall (t:J->Annotation)(p:@family X J),admissible p->sort J p->
 S J f p n J identifier w (fun i=>perform(instance_frame(t i))(m i))).
Definition all_pred (D:body_predicate):predicate cm I := fun n J f w m p=>
 forall (K:Set)(g:K->J) k u,access n (pull n g w) k u ->forall (a b:K->Annotation)(r s:@family X K)(V:predicate X K),
 sort K r->sort K s->relation K r s V->D K (compose f g) r s V k K identifier u
  (fun j=>perform(instance_frame(a j))(m(g j)))(fun j=>perform(instance_frame(b j))(p(g j))).
Definition body_natural (S:body_family) := forall (K L:Set)(f:K->I)(g:L->K) r,
 equivalent (S L (compose f g)(along g r)) (along g (S K f r)).
Definition body_pred_natural (D:body_predicate) := forall (K L:Set)(f:K->I)(g:L->K) r s V,
 pred_equivalent (D L (compose f g)(along g r)(along g s)(pred_along g V)) (pred_along g (D K f r s V)).
Context (sort_span:forall K r,sort K r->span r).
Context (sort_along:forall (K L:Set)(g:L->K) r,sort K r->sort L (along g r)).
Context (relation_along:forall (K L:Set)(g:L->K) r s V,relation K r s V->relation L (along g r)(along g s)(pred_along g V)).

Lemma all_coordinate (S:body_family):body_natural S->
 (forall K f r,sort K r->pointwise(S K f r))->
 forall n (K:Set)(f:K->I) u (m m':K->cm)(a:K->Annotation)(r:@family X K),sort K r->
 (forall j,at_index(all_type S) n K f u j (m j)(m' j))->
 forall j,at_index(S K f r) n K identifier u j (perform(instance_frame(a j))(m j))(perform(instance_frame(a j))(m' j)).
Proof.
 intros Map Pt n K f u m m' a r Sr Eq j;specialize(Eq j);set(h:=@constant bool K j).
 unfold at_index in Eq;apply now in Eq;specialize(Eq (constant(a j))(along h r)(proj1(sort_span _ _ (sort_along _ _ h r Sr)))(sort_along _ _ h r Sr)).
 apply (Map K bool f h r n bool identifier (pull n h u)) in Eq.
 eapply(Pt K f r Sr);[|exact Eq];intros [];reflexivity.
Qed.
Context (S T:body_family)(D:body_predicate).
Context (NS:body_natural S)(NT:body_natural T)(ND:body_pred_natural D).
Context (CS:forall K f r,sort K r->computation(S K f r))(CT:forall K f r,sort K r->computation(T K f r)).
Variable (O:observation_closure).
Context (CD:forall K f r s V,sort K r->sort K s->relation K r s V->relation_for O (S K f r)(T K f s)(D K f r s V)).

Lemma all_pred_stable:stable (all_type S)(all_type T)(all_pred D).
Proof.
 constructor.
 - intros n J f w m p H K g L h k u F a b r s V Sr Ss SV;rewrite pull_compose in F;exact(H L (compose g h) k u F a b r s V Sr Ss SV).
 - intros n J f w m p H k u F K g l v G a b r s V Sr Ss SV;apply(H K g l v);try assumption.
   eapply access_trans;[apply access_pull,F|exact G].
 - intros n J f w m p m' p' M N L R H K g k u F a b r s V Sr Ss SV;set (h:=compose f g).
   eapply(pred_respects (proj1(CD K h r s V Sr Ss SV)) _ _ _ _
     (fun i=>perform(instance_frame(a i))(m(g i)))(fun i=>perform(instance_frame(b i))(p(g i))));
     [exact(M K g k u F a r (proj1(sort_span _ _ Sr)) Sr)|exact(N K g k u F b s (proj1(sort_span _ _ Ss)) Ss)| | |exact(H K g k u F a b r s V Sr Ss SV)].
   + apply(all_coordinate S NS (fun J h p Sp=>proj1(proj2(proj1(CS J h p Sp)))) k K h u (compose m g)(compose m' g) a r Sr).
     exact(future_coordinate I _ _ (throughout_good _ _ _) _ _ _ _ _ _ L _ _ _ _ F).
   + apply(all_coordinate T NT (fun J h p Sp=>proj1(proj2(proj1(CT J h p Sp)))) k K h u (compose p g)(compose p' g) b s Ss).
     exact(future_coordinate I _ _ (throughout_good _ _ _) _ _ _ _ _ _ R _ _ _ _ F).
Qed.

Theorem universal_for (Strict:forall a,strict(instance_frame a)):relation_for O (all_type S)(all_type T)(all_pred D).
Proof.
 split;[apply all_pred_stable|]. split.
 - intros n J f w m p M N H K g k u F a b r s V Sr Ss SV;set (h:=compose f g).
   eapply(observation_for O (all_type S)(all_type T)(all_pred D)(S K h r)(T K h s)(D K h r s V) k h u
    (compose m g)(compose p g)(compose instance_frame a)(compose instance_frame b));
    [apply CD;assumption|intro;apply Strict|intro;apply Strict|exact(M K g k u F a r (proj1(sort_span _ _ Sr)) Sr)|exact(N K g k u F b s (proj1(sort_span _ _ Ss)) Ss)| |exact(mixed_future_for O _ _ _ _ _ _ g k u H F)].
   intros L q l v G z Z;set (d:=compose duplicates q).
   pose proof(sort_along K L d r Sr) as Sr';pose proof(sort_along K L d s Ss) as Ss'.
   pose proof(relation_along K L d r s V SV) as SV'.
   eapply(pasted_frame (all_type S)(all_type T)(all_pred D)(S K h r)(T K h s)(D K h r s V) l (compose(mark h) q) q v z
      (fun i=>instance_frame(a(d i)))(fun i=>instance_frame(b(d i))));
     [exact(proj1(proj2(proj1(CS K h r Sr))))|exact(proj1(proj2(proj1(CT K h s Ss))))|reflexivity| | | |exact Z].
   + intros ms P;apply now in P;apply(NS K L h d r l L identifier v);exact(P (compose a d)(along d r)(proj1(sort_span _ _ Sr')) Sr').
   + intros ps P;apply now in P;apply(NT K L h d s l L identifier v);exact(P (compose b d)(along d s)(proj1(sort_span _ _ Ss')) Ss').
   + intros ms ps _ _ Trel;apply(ND K L h d r s V l L identifier v);apply(Trel L identifier l v);[rewrite pull_identity;constructor|exact Sr'|exact Ss'|exact SV'].
 - intros n J f w m p H K g k u F a b r s V Sr Ss SV;apply(proj2(proj2(CD K (compose f g) r s V Sr Ss SV)));intro i.
   apply(H(g i) K g k u F a b r s V Sr Ss SV).
Qed.
End universal.
Definition relative_universal {I:Set}{X:Type}{A:Set}(fr:A->frame)
 (sort:forall K:Set,@family X K->Prop)(relation:forall K:Set,@family X K->@family X K->predicate X K->Prop)
 sort_span sort_along relation_along (S T:@body_family I X)(D:@body_predicate I X) NS NT ND CS CT :=
 @universal_for I X A fr sort relation sort_span sort_along relation_along S T D NS NT ND CS CT strict_observation.
Print Assumptions relative_universal.
