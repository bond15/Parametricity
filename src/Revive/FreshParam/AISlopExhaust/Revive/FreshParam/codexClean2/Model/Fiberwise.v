(* A predicate on two typed tuples may be tested at each individual
   execution. Each restriction keeps its heap and the labels of its names.
   Equality has this property for every native type. When the two PL
   universal binders range over predicates with the same property, the
   ordinary relational interpretation preserves it at every PL type. *)
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality EndpointLaws RelatedFixpoints PredicateSpans AdmissiblePredicates RelativePredicates RelativeArrows RelativeUniversals LogicalTypes.

Definition at_point {X I} (D:predicate X I) n (J:Set)(f:J->I) w x y (j:J) :=
 D n unit (constant(f j)) (pull n (constant j) w) (constant(x j)) (constant(y j)).
Definition fiberwise {X I} (P Q:@family X I) (D:predicate X I) :=
 forall n (J:Set) f w x y, P n J f w x -> Q n J f w y ->
   (forall j, at_point D n J f w x y j) -> D n J f w x y.
Lemma equality_fiberwise {X I} (P:@family X I) : span P -> fiberwise P P (equality P).
Proof.
 intros S n J f w u v U V D. apply (equal_iff _ _ _ _ _ _ S);split;[exact U|].
 intro j. specialize(D j). apply (proj1(equal_iff _ _ _ _ _ _ S)) in D as [_ D].
 exact (proj1 (index_pull I X P n J f w unit (constant j) tt _ _) (D tt)).
Qed.
(* Restrict the chosen future heap to one execution. This is the future
   the function and universal cases use in their componentwise tests. *)
Lemma point_future n (J K:Set) (w:world n J)(g:K->J) k u (j:K):
 access n (pull n g w) k u ->
 access n (pull n (@identifier unit) (pull n (constant(g j)) w)) k (pull k (constant j) u).
Proof.
 intro H;rewrite pull_identity.
 pose proof (access_pull _ _ (@constant unit K j) _ _ _ _ H) as F.
 rewrite pull_compose in F;exact F.
Qed.
Lemma arrow_fiberwise {I:Set}(A B:@family vl I)(V:predicate vl I)(P Q:@family cm I)(D:predicate cm I):
 span A -> span B -> stable A B V -> fiberwise P Q D ->
 fiberwise (arrow A P)(arrow B Q)(arrow_pred A B V D).
Proof.
 intros SA SB SV Loc n J f w m p M N local K g k u F x y X Y H.
 apply Loc;[exact(M K g k u F x X)|exact(N K g k u F y Y)|].
 intro j. apply(local(g j) unit identifier k _ (point_future _ _ _ _ _ _ _ j F))
   with (x:=constant(x j))(y:=constant(y j)).
 - exact(proj1(proj1 SA) _ _ _ _ _ X unit (constant j)).
 - exact(proj1(proj1 SB) _ _ _ _ _ Y unit (constant j)).
 - exact(pred_pull SV _ _ _ _ _ _ H unit (constant j)).
Qed.

(* The same argument handles a value-type or computation-type binder.
   In either case the chosen instance and its predicate restrict along
   the projection to the particular execution under test. *)
Section universals.
Context {I:Set}{X:Type}{A:Set}(frame:A->frame).
Context (sort:forall K:Set,@family X K->Prop)
        (rel:forall K:Set,@family X K->@family X K->predicate X K->Prop).
Context (sort_adm:forall K r,sort K r->admissible r)
        (sort_along:forall (K L:Set)(g:L->K) r,sort K r->sort L (along g r))
        (rel_along:forall (K L:Set)(g:L->K) r s V,rel K r s V->
                         rel L (along g r)(along g s)(pred_along g V)).
Context (S T:@body_family I X)(D:@body_predicate I X).
Context (ND:body_pred_natural D).
Lemma all_fiberwise :
 (forall K f r s V,sort K r->sort K s->rel K r s V->fiberwise (S K f r)(T K f s)(D K f r s V)) ->
 fiberwise (all_type frame sort S)(all_type frame sort T)(all_pred frame sort rel D).
Proof.
 intros Loc n J f w m p M N local K g k u future a b r s V Sr Ss SV.
 apply (Loc K (compose f g) r s V Sr Ss SV).
 - exact (M K g k u future a r (sort_adm _ _ Sr) Sr).
 - exact (N K g k u future b s (sort_adm _ _ Ss) Ss).
 - intro j. set (h:=@constant unit K j).
   apply (proj1 (ND K unit (compose f g) h r s V k unit identifier _ _ _)).
   apply (local (g j) unit identifier k _ (point_future _ _ _ _ _ _ _ j future)
      (compose a h)(compose b h)(along h r)(along h s)(pred_along h V)
      (sort_along _ _ h r Sr)(sort_along _ _ h s Ss)(rel_along _ _ h r s V SV)).
Qed.
End universals.

Definition local_values I p q (d:predicate vl I) := stable p q d /\ fiberwise p q d.
Definition local_computations I p q (d:predicate cm I) := relative_relation p q d /\ fiberwise p q d.

Lemma fiberwise_along {X}{I J:Set}(g:J->I)(p q:@family X I) d :
 fiberwise p q d -> fiberwise (along g p)(along g q)(pred_along g d).
Proof. intros local n K f w x y X0 Y0 H;exact(local n K (compose g f) w x y X0 Y0 H). Qed.
Lemma local_v_along (I J:Set)(g:J->I) p q d : local_values I p q d ->
 local_values J (along g p)(along g q)(pred_along g d).
Proof. intros [S F];split;[apply stable_along,S|apply fiberwise_along,F]. Qed.
Lemma local_c_along (I J:Set)(g:J->I) p q d : local_computations I p q d ->
 local_computations J (along g p)(along g q)(pred_along g d).
Proof. intros [S F];split;[apply relative_along,S|apply fiberwise_along,F]. Qed.
Definition localV := interpretV local_values local_computations.
Definition localC := interpretC local_values local_computations.
Arguments localV A {I} e.
Arguments localC B {I} e.
Definition local_stability := interpreted_types local_values local_computations
 (fun _ _ _ _ s=>proj1 s)(fun _ _ _ _ s=>proj1 s) local_v_along local_c_along.

Definition local_environment {I}(e:assignment I) :=
 valid e /\ (forall i,fiberwise (valvar(left_env e)i)(valvar(right_env e)i)(value_pred e i))
         /\ (forall i,fiberwise (compvar(left_env e)i)(compvar(right_env e)i)(comp_pred e i)).
Lemma local_project {I J:Set}(g:J->I)(e:assignment I) : local_environment e -> local_environment (project_assignment g e).
Proof. intros [W [V C]];split;[apply valid_project,W|split;intro i;apply fiberwise_along;auto]. Qed.
Lemma local_add_v {I}(e:assignment I) r s d : local_environment e -> span r -> span s ->
 local_values I r s d -> local_environment (add_value r s d e).
Proof. intros [W [V C]] L R [St F];split;[apply valid_value;assumption|split;[intros [|i];[exact F|apply V]|exact C]]. Qed.
Lemma local_add_c {I}(e:assignment I) r s d : local_environment e -> computation r -> computation s ->
 local_computations I r s d -> local_environment (add_comp r s d e).
Proof. intros [W [V C]] L R [St F];split;[apply valid_comp;assumption|split;[exact V|intros [|i];[exact F|apply C]]]. Qed.

Theorem local_types :
 (forall A,plV A=true->forall I (e:assignment I),local_environment e->
   fiberwise (V A (left_env e))(V A (right_env e))(localV A e)) /\
 (forall B,plC B=true->forall I (e:assignment I),local_environment e->
   fiberwise (C B (left_env e))(C B (right_env e))(localC B e)).
Proof.
 apply vty_cty_ind.
 - intros i _ I e [_ [V C]];apply V.
 - intros _ I e [[L _] _];apply equality_fiberwise,(proj1 type_spans),L.
 - intros A HA B HB AB I e W. apply Bool.andb_true_iff in AB as [a b].
   destruct (proj1 W) as [L [R _]].
   intros n J f w x y X Y H.
   apply (proj1(product_parts I _ _ (proj1(proj2(proj1 type_spans A _ _ L)))
       (proj1(proj2(proj1 type_spans B _ _ L))) n J f w x)) in X as [_ [XL XR]].
   apply (proj1(product_parts I _ _ (proj1(proj2(proj1 type_spans A _ _ R)))
       (proj1(proj2(proj1 type_spans B _ _ R))) n J f w y)) in Y as [_ [YL YR]].
   split;[apply(HA a I e W n J f w _ _ XL YL);intro j;apply(proj1(H j))|
          apply(HB b I e W n J f w _ _ XR YR);intro j;apply(proj2(H j))].
 - intros B HB b I e W;intros n J f w x y X Y H.
   destruct (proj1 W) as [L [R _]].
   apply (proj1(thunk_parts I _ (proj1(proj2(proj2 type_spans B _ _ L))) n J f w x)) in X as [_ X].
   apply (proj1(thunk_parts I _ (proj1(proj2(proj2 type_spans B _ _ R))) n J f w y)) in Y as [_ Y].
   exact (HB b I e W n J f w _ _ X Y H).
 - intros;discriminate.
 - intros;discriminate.
 - intros i _ I e [_ [_ C]];apply C.
 - intros _ I e [[L _] _];apply equality_fiberwise,(proj2 type_spans),L.
 - intros A HA B HB AB I e W;apply Bool.andb_true_iff in AB as [a b].
   apply arrow_fiberwise;[apply(proj1 type_spans),W|apply(proj1 type_spans),W|
     apply(proj1 local_stability A a),W|apply(HB b),W].
 - intros B HB b I e W.
   apply(@all_fiberwise I vl vty value_instance value_sort local_values
     (fun K r S=>proj1 S) (fun K J g r=>span_along _ _ g _ r) local_v_along
     (fun K f r=>C B (addV r (project f (left_env e))))(fun K f s=>C B (addV s (project f (right_env e))))
     (fun K f r s D=>localC B (add_value r s D (project_assignment f e)))).
   + intros K J f g r s D;apply(proj2(interpretation_project local_values local_computations)),value_body_tracks.
   + intros K f r s D Sr Ss SD;apply(HB b K (add_value r s D (project_assignment f e))),local_add_v;try assumption;apply local_project,W.
 - intros B HB b I e W.
   apply(@all_fiberwise I cm cty comp_instance comp_sort local_computations
     (fun K r S=>proj1(proj1 S)) (fun K J g r=>computation_along g r) local_c_along
     (fun K f r=>C B (addC r (project f (left_env e))))(fun K f s=>C B (addC s (project f (right_env e))))
     (fun K f r s D=>localC B (add_comp r s D (project_assignment f e)))).
   + intros K J f g r s D;apply(proj2(interpretation_project local_values local_computations)),comp_body_tracks.
   + intros K f r s D Sr Ss SD;apply(HB b K (add_comp r s D (project_assignment f e))),local_add_c;try assumption;apply local_project,W.
Qed.
Print Assumptions local_types.
