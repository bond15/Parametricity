(* The two endpoints interpret type variables independently. A third
   assignment supplies the relations appearing in the PL logical type. *)
From Stdlib Require Import Setoid.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import Syntax Typing.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality EndpointLaws RelatedFixpoints PredicateSpans AdmissiblePredicates RelativePredicates RelativeArrows RelativeUniversals DynamicPredicates.

Record assignment (I:Set) := Assignment {
 left_env:env I; right_env:env I; value_pred:nat->predicate vl I; comp_pred:nat->predicate cm I }.
Arguments Assignment {_}.
Arguments left_env {_}.
Arguments right_env {_}.
Arguments value_pred {_}.
Arguments comp_pred {_}.
Definition project_assignment {I J:Set}(h:J->I)(e:assignment I):assignment J :=
 Assignment (project h (left_env e))(project h (right_env e))
 (fun i=>pred_along h (value_pred e i))(fun i=>pred_along h (comp_pred e i)).
Definition add_value {I:Set}(r s:@family vl I)(D:predicate vl I)(e:assignment I):assignment I :=
 Assignment (addV r (left_env e))(addV s (right_env e))(scons D (value_pred e))(comp_pred e).
Definition add_comp {I:Set}(r s:@family cm I)(D:predicate cm I)(e:assignment I):assignment I :=
 Assignment (addC r (left_env e))(addC s (right_env e))(value_pred e)(scons D (comp_pred e)).
Definition value_sort (I:Set)(r:@family vl I):=span r.
Definition value_relation (I:Set)(r s:@family vl I)(D:predicate vl I):=stable r s D.
Definition comp_sort (I:Set)(r:@family cm I):=computation r.
Definition comp_relation (I:Set)(r s:@family cm I)(D:predicate cm I):=relative_relation r s D.

Definition relation_sort X := forall I:Set, @family X I -> @family X I -> predicate X I -> Prop.

Section interpretation.
Variable packets:dynamic_predicates.
Variable tested_values : relation_sort vl.
Variable tested_computations : relation_sort cm.

Fixpoint generalV (A:vty){I:Set}(e:assignment I){struct A}:predicate vl I :=
 match A with
 | var_vty i=>value_pred e i
 | TBool=>equality(V TBool (left_env e))
 | TProd A B=>fun n J f w x y=>generalV A e n J f w (fun i=>left_field(x i))(fun i=>left_field(y i)) /\
     generalV B e n J f w (fun i=>right_field(x i))(fun i=>right_field(y i))
 | TU B=>fun n J f w x y=>generalC B e n J f w (fun i=>body(x i))(fun i=>body(y i))
 | TCase A=>key_predicate packets I (V A (left_env e))(V A (right_env e))(generalV A e)
 | TOSum=>packet_predicate packets I
 end
with generalC (B:cty){I:Set}(e:assignment I){struct B}:predicate cm I :=
 match B with
 | var_cty i=>comp_pred e i
 | TObs=>equality(C TObs (left_env e))
 | TArr A B=>arrow_pred (V A (left_env e))(V A (right_env e))(generalV A e)(generalC B e)
 | TAllV B=>all_pred value_instance value_sort tested_values (fun K h r s D=>generalC B (add_value r s D (project_assignment h e)))
 | TAllC B=>all_pred comp_instance comp_sort tested_computations (fun K h r s D=>generalC B (add_comp r s D (project_assignment h e)))
 end.

End interpretation.

Definition interpretV := generalV no_dynamic.
Definition interpretC := generalC no_dynamic.
Arguments interpretV _ _ A {I} e.
Arguments interpretC _ _ B {I} e.
Definition logicalV := interpretV value_relation comp_relation.
Definition logicalC := interpretC value_relation comp_relation.
Arguments logicalV A {I} e.
Arguments logicalC B {I} e.

Definition assignment_tracks {I J:Set}(h:J->I)(d:assignment J)(e:assignment I) :=
 tracks h (left_env d)(left_env e) /\ tracks h (right_env d)(right_env e) /\
 (forall i,pred_equivalent (value_pred d i)(pred_along h (value_pred e i))) /\
 (forall i,pred_equivalent (comp_pred d i)(pred_along h (comp_pred e i))).
Lemma project_tracks {I J K:Set}(f:J->I)(g:K->J)(d:assignment J)(e:assignment I):assignment_tracks f d e ->
 assignment_tracks identifier (project_assignment g d)(project_assignment (compose f g) e).
Proof.
 intros [L [R [Vs Cs]]];split;[apply tracks_project,L|];split;[apply tracks_project,R|];split;
 intros i n T h w x y;[apply(Vs i n T (compose g h))|apply(Cs i n T (compose g h))].
Qed.
Lemma add_value_tracks {I:Set}(d e:assignment I) r s D:assignment_tracks identifier d e->
 assignment_tracks identifier (add_value r s D d)(add_value r s D e).
Proof.
 intros [L [R [Vs Cs]]];split;[apply tracks_v,L|];split;[apply tracks_v,R|];split;[intros [|i];[intros n T f w x y;reflexivity|apply Vs]|apply Cs].
Qed.
Lemma add_comp_tracks {I:Set}(d e:assignment I) r s D:assignment_tracks identifier d e->
 assignment_tracks identifier (add_comp r s D d)(add_comp r s D e).
Proof.
 intros [L [R [Vs Cs]]];split;[apply tracks_c,L|];split;[apply tracks_c,R|];split;[apply Vs|intros [|i];[intros n T f w x y;reflexivity|apply Cs]].
Qed.
Theorem general_project (packets:dynamic_predicates) (rv:relation_sort vl) (rc:relation_sort cm) :
 (forall A (I J:Set)(h:J->I)(d:assignment J)(e:assignment I),assignment_tracks h d e->pred_equivalent(generalV packets rv rc A d)(pred_along h (generalV packets rv rc A e))) /\
 (forall B (I J:Set)(h:J->I)(d:assignment J)(e:assignment I),assignment_tracks h d e->pred_equivalent(generalC packets rv rc B d)(pred_along h (generalC packets rv rc B e))).
Proof.
 apply vty_cty_ind.
 - intros i I J h d e [_ [_ [U _]]];apply U.
 - intros I J h d e T n K f w x y;reflexivity.
 - intros A LA B LB I J h d e T n K f w x y;unfold pred_along;cbn [generalV].
   split;intros [U V];split;[apply(LA _ _ _ _ _ T n K f),U|apply(LB _ _ _ _ _ T n K f),V|apply(LA _ _ _ _ _ T n K f),U|apply(LB _ _ _ _ _ T n K f),V].
 - intros B LB I J h d e T n K f w x y;apply(LB _ _ _ _ _ T n K f).
 - intros A LA I J h d e T;apply key_reindex;[apply(proj1 type_project),T|apply(proj1 type_project),T|apply LA,T].
 - intros I J h d e T;apply packet_reindex.
 - intros i I J h d e [_ [_ [_ Q]]];apply Q.
 - intros I J h d e T n K f w x y;reflexivity.
 - intros A LA B LB I J h d e T n K f w m p;pose proof(proj1 T) as L;pose proof(proj1(proj2 T)) as R.
   split;intros H U g k u F x y X Y D.
   all:apply(LB _ _ _ _ _ T k U (compose f g));apply(H U g k u F x y);
     [apply(proj1 type_project A _ _ _ _ _ L k U (compose f g))|apply(proj1 type_project A _ _ _ _ _ R k U (compose f g))|apply(LA _ _ _ _ _ T k U (compose f g))];assumption.
 - intros B LB I J h d e T n K f w m p;split;intros H U g k u F a b r s D Sr Ss SD.
   all:pose proof(add_value_tracks _ _ r s D (project_tracks h (compose f g) d e T)) as T';
     apply(LB _ _ _ _ _ T' k U identifier);apply(H U g k u F a b r s D Sr Ss SD).
 - intros B LB I J h d e T n K f w m p;split;intros H U g k u F a b r s D Sr Ss SD.
   all:pose proof(add_comp_tracks _ _ r s D (project_tracks h (compose f g) d e T)) as T';
     apply(LB _ _ _ _ _ T' k U identifier);apply(H U g k u F a b r s D Sr Ss SD).
Qed.

Definition interpretation_project := general_project no_dynamic.
Definition logical_project := interpretation_project value_relation comp_relation.

Definition valid {I:Set}(e:assignment I):= well_formed(left_env e) /\ well_formed(right_env e) /\
 (forall i,stable (valvar(left_env e)i)(valvar(right_env e)i)(value_pred e i)) /\
 (forall i,relative_relation (compvar(left_env e)i)(compvar(right_env e)i)(comp_pred e i)).
Lemma computation_along {I J:Set}(g:J->I)(P:@family cm I):computation P->computation(along g P).
Proof. intros [S C];split;[apply span_along,S|apply closed_along,C]. Qed.
Lemma valid_project {I J:Set}(g:J->I)(e:assignment I):valid e->valid(project_assignment g e).
Proof. intros [L [R [V C]]];split;[apply project_wf,L|];split;[apply project_wf,R|];split;intro i;[apply stable_along,V|apply relative_along,C]. Qed.
Lemma valid_value {I:Set}(e:assignment I) r s D:valid e->span r->span s->stable r s D->valid(add_value r s D e).
Proof.
 intros [L [R [V C]]] X Y T;split;[apply addV_wf;assumption|];split;[apply addV_wf;assumption|].
 split;[intros [|i];[exact T|apply V]|exact C].
Qed.
Lemma valid_comp {I:Set}(e:assignment I) r s D:valid e->computation r->computation s->relative_relation r s D->valid(add_comp r s D e).
Proof.
 intros [L [R [V C]]] [Sr Cr] [Ss Cs] T;split;[apply addC_wf;assumption|];split;[apply addC_wf;assumption|].
 split;[exact V|intros [|i];[exact T|apply C]].
Qed.
Lemma typed_comp B I (e:env I):well_formed e->computation(C B e).
Proof. intro W;split;[apply(proj2 type_spans)|apply type_closed];assumption. Qed.

Lemma mapped_stable {X Y:Type}{I:Set}(P Q:@family X I)(S T:@family Y I)(D:predicate Y I)(a:X->Y):
 pointwise S->pointwise T->stable S T D->
 (forall n J f w x,P n J f w x->S n J f w (fun i=>a(x i)))->
 (forall n J f w y,Q n J f w y->T n J f w (fun i=>a(y i)))->
 stable P Q (fun n J f w x y=>D n J f w (fun i=>a(x i))(fun i=>a(y i))).
Proof.
 intros PS PT SD L R;constructor.
 - intros n J f w x y E K g;exact(pred_pull SD _ _ _ _ _ _ E K g).
 - intros n J f w x y E k u F;exact(pred_access SD _ _ _ _ _ _ E k u F).
 - intros n J f w x y x' y' X' Y' Ex Ey E;eapply(pred_respects SD _ _ _ _ (fun i=>a(x i))(fun i=>a(y i)));[apply L,X'|apply R,Y'| | |exact E].
   + intro j;eapply PS;[|exact(L n bool _ _ _ (Ex j))];intros [];reflexivity.
   + intro j;eapply PT;[|exact(R n bool _ _ _ (Ey j))];intros [];reflexivity.
Qed.
Lemma intersection_stable {X:Type}{I:Set}(P Q:@family X I)(D E:predicate X I):stable P Q D->stable P Q E->
 stable P Q (fun n J f w x y=>D n J f w x y /\ E n J f w x y).
Proof.
 intros SD SE;constructor.
 - intros n J f w x y [H G] K g;split;[exact(pred_pull SD _ _ _ _ _ _ H K g)|exact(pred_pull SE _ _ _ _ _ _ G K g)].
 - intros n J f w x y [H G] k u F;split;[exact(pred_access SD _ _ _ _ _ _ H k u F)|exact(pred_access SE _ _ _ _ _ _ G k u F)].
 - intros n J f w x y x' y' X' Y' L R [H G];split;[apply(pred_respects SD _ _ _ _ _ _ _ _ X' Y' L R H)|apply(pred_respects SE _ _ _ _ _ _ _ _ X' Y' L R G)].
Qed.
Lemma value_body_tracks {I K L:Set}(e:assignment I)(f:K->I)(g:L->K)(r s:@family vl K) D:
 assignment_tracks g (add_value (along g r)(along g s)(pred_along g D)(project_assignment (compose f g) e))
  (add_value r s D (project_assignment f e)).
Proof.
 split;[apply variable_project_v|];split;[apply variable_project_v|];split;[intros [|i]|intro i];intros n J h w x y;reflexivity.
Qed.
Lemma comp_body_tracks {I K L:Set}(e:assignment I)(f:K->I)(g:L->K)(r s:@family cm K) D:
 assignment_tracks g (add_comp (along g r)(along g s)(pred_along g D)(project_assignment (compose f g) e))
  (add_comp r s D (project_assignment f e)).
Proof.
 split;[apply variable_project_c|];split;[apply variable_project_c|];split;[intro i|intros [|i]];intros n J h w x y;reflexivity.
Qed.

Section stability.
Variable packets:dynamic_predicates.
Context (rv:relation_sort vl) (rc:relation_sort cm).
Hypothesis value_stable : forall I p q d, rv I p q d -> stable p q d.
Hypothesis comp_admissible : forall I p q d, rc I p q d -> relative_relation p q d.
Hypothesis value_reindex : forall (I J:Set) (g:J->I) p q d, rv I p q d ->
  rv J (along g p) (along g q) (pred_along g d).
Hypothesis comp_reindex : forall (I J:Set) (g:J->I) p q d, rc I p q d ->
  rc J (along g p) (along g q) (pred_along g d).

Theorem general_types:
 (forall A,forall I (e:assignment I),valid e->stable (V A (left_env e))(V A (right_env e))(generalV packets rv rc A e)) /\
 (forall B,forall I (e:assignment I),valid e->relative_relation (C B (left_env e))(C B (right_env e))(generalC packets rv rc B e)).
Proof.
 apply vty_cty_ind.
 - intros i I e [_ [_ [Vs _]]];apply Vs.
 - intros I e W;apply equality_stable,(proj1 type_spans),(proj1 W).
 - intros A HA B HB I e W.
   pose proof(proj1 type_spans A I (left_env e)(proj1 W)) as AL;pose proof(proj1 type_spans B I (left_env e)(proj1 W)) as BL.
   pose proof(proj1 type_spans A I (right_env e)(proj1(proj2 W))) as AR;pose proof(proj1 type_spans B I (right_env e)(proj1(proj2 W))) as BR.
   pose proof(product_parts I _ _ (proj1(proj2 AL))(proj1(proj2 BL))) as Left.
   pose proof(product_parts I _ _ (proj1(proj2 AR))(proj1(proj2 BR))) as Right.
   apply intersection_stable.
   + eapply mapped_stable;[apply AL|apply AR|apply HA;assumption| |];intros n J f w z Z;
     [exact(proj1(proj2(proj1(Left n J f w z) Z)))|exact(proj1(proj2(proj1(Right n J f w z) Z)))].
   + eapply mapped_stable;[apply BL|apply BR|apply HB;assumption| |];intros n J f w z Z;
     [exact(proj2(proj2(proj1(Left n J f w z) Z)))|exact(proj2(proj2(proj1(Right n J f w z) Z)))].
 - intros B HB I e W;pose proof(proj2 type_spans B I (left_env e)(proj1 W)) as L;pose proof(proj2 type_spans B I (right_env e)(proj1(proj2 W))) as R.
   eapply mapped_stable;[apply L|apply R|apply(HB I e W)| |];intros n J f w x T;
     [exact(proj2(proj1(thunk_parts I _ (proj1(proj2 L)) n J f w x) T))|exact(proj2(proj1(thunk_parts I _ (proj1(proj2 R)) n J f w x) T))].
 - intros;apply keys_stable.
 - intros;apply packets_stable.
 - intros i I e W;apply W.
 - intros I e W;apply equality_relative,typed_comp,W.
 - intros A HA B HB I e W.
   apply relative_arrow;[apply(proj1 type_spans),W|apply(proj1 type_spans),W|apply HA;assumption|apply typed_comp,W|apply typed_comp,W|apply HB;assumption].
 - intros B HB I e W.
   apply(@relative_universal I vl vty value_instance value_sort rv
    (fun K r H=>H)(fun K L g r=>span_along K L g vl r)value_reindex
    (fun K f r=>C B (addV r (project f (left_env e))))(fun K f s=>C B (addV s (project f (right_env e))))
    (fun K f r s D=>generalC packets rv rc B (add_value r s D (project_assignment f e)))).
   + intros K L f g r;apply(proj2 type_project),variable_project_v.
   + intros K L f g s;apply(proj2 type_project),variable_project_v.
   + intros K L f g r s D;apply(proj2 (general_project packets rv rc)),value_body_tracks.
   + intros K f r Sr;apply typed_comp,addV_wf;[exact Sr|apply project_wf,W].
   + intros K f s Ss;apply typed_comp,addV_wf;[exact Ss|apply project_wf,W].
   + intros K f r s D Sr Ss SD;apply(HB K (add_value r s D (project_assignment f e)));apply valid_value;[apply valid_project,W|exact Sr|exact Ss|eauto].
   + exact(fun _=>Logic.I).
 - intros B HB I e W.
   apply(@relative_universal I cm cty comp_instance comp_sort rc
    (fun K r H=>proj1 H)(fun K L g r=>computation_along g r)comp_reindex
    (fun K f r=>C B (addC r (project f (left_env e))))(fun K f s=>C B (addC s (project f (right_env e))))
    (fun K f r s D=>generalC packets rv rc B (add_comp r s D (project_assignment f e)))).
   + intros K L f g r;apply(proj2 type_project),variable_project_c.
   + intros K L f g s;apply(proj2 type_project),variable_project_c.
   + intros K L f g r s D;apply(proj2 (general_project packets rv rc)),comp_body_tracks.
   + intros K f r [Sr Cr];apply typed_comp,addC_wf;[exact Sr|exact Cr|apply project_wf,W].
   + intros K f s [Ss Cs];apply typed_comp,addC_wf;[exact Ss|exact Cs|apply project_wf,W].
   + intros K f r s D Sr Ss SD;apply(HB K (add_comp r s D (project_assignment f e)));apply valid_comp;[apply valid_project,W|exact Sr|exact Ss|eauto].
   + exact(fun _=>Logic.I).
Qed.
End stability.
Theorem interpreted_types (rv:relation_sort vl) (rc:relation_sort cm)
 (v_ok:forall I p q d,rv I p q d->stable p q d)(c_ok:forall I p q d,rc I p q d->relative_relation p q d)
 (v_reindex:forall (I J:Set)(g:J->I)p q d,rv I p q d->rv J (along g p)(along g q)(pred_along g d))
 (c_reindex:forall (I J:Set)(g:J->I)p q d,rc I p q d->rc J (along g p)(along g q)(pred_along g d)) :
 (forall A,plV A=true->forall I (e:assignment I),valid e->stable (V A (left_env e))(V A (right_env e))(interpretV rv rc A e)) /\
 (forall B,plC B=true->forall I (e:assignment I),valid e->relative_relation (C B (left_env e))(C B (right_env e))(interpretC rv rc B e)).
Proof.
 pose proof (general_types no_dynamic rv rc v_ok c_ok v_reindex c_reindex) as [Vt Ct];split;[intros A _;apply Vt|intros B _;apply Ct].
Qed.

Definition logical_types := interpreted_types value_relation comp_relation
  (fun _ _ _ _ s => s) (fun _ _ _ _ s => s)
  (fun _ _ g r s d => stable_along g r s d)
  (fun _ _ g r s d => relative_along g r s d).
Print Assumptions logical_types.
