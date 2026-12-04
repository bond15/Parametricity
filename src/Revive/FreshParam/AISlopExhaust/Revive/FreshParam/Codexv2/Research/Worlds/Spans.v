(* Products, thunks, function spaces and impredicative quantifiers preserve
   endpoint substitution. A mixed relation can identify different sets of
   values on its two endpoints. *)
From Stdlib Require Import List Bool.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Syntax Typing.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Dynamic.

Definition left_field v := match v with VPair a _=>a|_=>VTru end.
Definition right_field v := match v with VPair _ b=>b|_=>VTru end.
Definition body v := match v with VThunk m=>m|_=>Err end.
Definition product {I}(P Q:@family vl I):@family vl I :=fun n J f w xs=>
 exists ys zs,(forall i,xs i=VPair(ys i)(zs i)) /\ P n J f w ys /\ Q n J f w zs.
Definition thunk {I}(R:@family cm I):@family vl I :=fun n J f w xs=>
 exists ms,(forall i,xs i=VThunk(ms i)) /\ R n J f w ms.
Lemma product_parts I (P Q:@family vl I) : pointwise P ->pointwise Q ->
 forall n J f w xs,product P Q n J f w xs <->
 (forall i,xs i=VPair (left_field(xs i))(right_field(xs i))) /\
 P n J f w (fun i=>left_field(xs i)) /\ Q n J f w (fun i=>right_field(xs i)).
Proof.
 intros LP RQ n J f w xs;split;[|intros [H [L R]];exists (fun i=>left_field(xs i)),(fun i=>right_field(xs i));auto].
 intros (ys & zs & E & L & R);split;[intros i;now rewrite E|];split.
 - eapply LP;[|exact L];intro i;now rewrite E.
 - eapply RQ;[|exact R];intro i;now rewrite E.
Qed.
Lemma product_saturated I (P Q:@family vl I) : span P->span Q->saturation (product P Q).
Proof.
 intros [_ [PP SP]] [_ [PQ SQ]] n J f w x y X E;apply (product_parts _ _ _ PP PQ).
 apply (product_parts _ _ _ PP PQ) in X as [_ [L R]].
 assert (F:forall j, (forall i,pair (x j)(y j) i=VPair (left_field(pair (x j)(y j) i))(right_field(pair (x j)(y j) i))) /\
  at_index P n J f w j (left_field(x j))(left_field(y j)) /\
  at_index Q n J f w j (right_field(x j))(right_field(y j))).
 { intro j;specialize (E j);apply (product_parts _ _ _ PP PQ) in E as [F [L' R']].
   split;[exact F|];split.
   - eapply PP;[|exact L'];intros [];reflexivity.
   - eapply PQ;[|exact R'];intros [];reflexivity. }
 split;[intro i;apply (proj1 (F i) true)|]. split.
 - eapply SP;[exact L|intro i;apply (F i)].
 - eapply SQ;[exact R|intro i;apply (F i)].
Qed.

Lemma thunk_parts I (R:@family cm I) : pointwise R ->
 forall n J f w xs,thunk R n J f w xs <-> (forall i,xs i=VThunk(body(xs i))) /\ R n J f w (fun i=>body(xs i)).
Proof.
 intros PR n J f w xs;split;[|intros [E H];exists (fun i=>body(xs i));auto].
 intros (ms & E & H);split;[intro i;now rewrite E|].
 eapply PR;[|exact H];intro i;now rewrite E.
Qed.
Lemma thunk_saturated I (R:@family cm I) : span R->saturation (thunk R).
Proof.
 intros [_ [PR SR]] n J f w x y X E;apply (thunk_parts _ _ PR).
 apply (thunk_parts _ _ PR) in X as [_ H].
 assert (F:forall j,(forall i,pair (x j)(y j) i=VThunk(body(pair (x j)(y j) i))) /\
   at_index R n J f w j (body(x j))(body(y j))).
 { intro j;specialize (E j);apply (thunk_parts _ _ PR) in E as [L T];split;[exact L|].
   eapply PR;[|exact T];intros [];reflexivity. }
 split;[intro i;apply (proj1(F i) true)|];eapply SR;[exact H|intro i;apply (F i)].
Qed.

Definition regular {I}(e:env I) := (forall i,span (valvar e i)) /\ (forall i,span (compvar e i)).
Lemma regular_lawful I (e:env I) : regular e ->lawful e.
Proof. intros [V C];split;intro i;[apply (V i)|apply (C i)]. Qed.
Lemma regular_project (I J:Set) (f:J->I)(e:env I):regular e->regular(project f e).
Proof. intros [V C];split;intro i;apply span_along;[apply V|apply C]. Qed.
Lemma regular_addV I r (e:env I):span r->regular e->regular(addV r e).
Proof. intros R [V C];split;[intros [|i];[exact R|apply V]|apply C]. Qed.
Lemma regular_addC I r (e:env I):span r->regular e->regular(addC r e).
Proof. intros R [V C];split;[apply V|intros [|i];[exact R|apply C]]. Qed.

Lemma now X I (R:@family X I) n J f w x : throughout R n J f w x->R n J f w x.
Proof. intro H;apply (H J identifier n w);rewrite pull_identity;apply access_here. Qed.

Definition arrow {I} (P:@family vl I)(Q:@family cm I) : @family cm I :=
 throughout(fun n J f w ms=>forall xs,P n J f w xs->Q n J f w (fun i=>App(ms i)(xs i))).
Lemma future_coordinate I X (R:@family X I) : admissible R ->
 forall n J f w x y,(forall j,at_index R n J f w j (x j)(y j)) ->
 forall (K:Set)(g:K->J) k u,access n (pull n g w) k u ->
 forall i,at_index R k K (compose f g) u i (x (g i))(y (g i)).
Proof.
 intros AR n J f w x y E K g k u F i;eapply (index_future _ _ R AR);[exact F|apply index_pull,E].
Qed.
Lemma arrow_span I (P:@family vl I)(Q:@family cm I):span P->span Q->span (arrow P Q).
Proof.
 intros [[NP _] [PP SP]] [AQ [PQ SQ]]. split;[apply throughout_good|];split.
 - intros n J f w x y E H K g k u F ys Y;eapply PQ;[|exact (H K g k u F ys Y)];intro i;unfold compose;now rewrite E.
 - intros n J f w x y H E K g k u F ys Y.
   apply (SQ k K (compose f g) u (fun i=>App(x(g i))(ys i)));[exact (H K g k u F ys Y)|].
   intro i. pose proof (future_coordinate I cm (arrow P Q) (throughout_good _ _ _) n J f w x y E K g k u F i) as EF.
   pose proof (NP k K (compose f g) u ys Y bool (constant i)) as YY.
   unfold at_index,arrow in EF;apply now in EF.
   specialize (EF (constant(ys i)) YY).
   eapply PQ;[|exact EF];intros [];reflexivity.
Qed.

Section interpretation.
Context (ground:forall I:Set,@family cm I) (extra:forall I:Set,@family cm I->Prop).
Context (ground_span:forall I,span (ground I)).
Context (ground_project:forall (I J:Set)(f:J->I),equivalent (ground J) (along f (ground I))).
Context (extra_project:forall (I J:Set)(f:J->I) r,extra I r->extra J (along f r)).
Local Abbreviation val_sort := (fun (I:Set)(r:@family vl I)=>span r).
Local Abbreviation comp_sort := (fun (I:Set)(r:@family cm I)=>span r /\ extra I r).
Local Abbreviation V := (valueT ground dynamic val_sort comp_sort).
Local Abbreviation C := (compT ground dynamic val_sort comp_sort).
Local Abbreviation commute := (types_project ground dynamic val_sort comp_sort ground_project (fun _ _ _ _ _ _ _ _=>iff_refl _)).

Lemma variable_project_v (I J K:Set) (e:env I) (f:J->I)(g:K->J) r :
 tracks g (addV (along g r) (project (compose f g) e)) (addV r (project f e)).
Proof. split;[intros [|i]|intros i];intros n L h w x;reflexivity. Qed.
Lemma variable_project_c (I J K:Set) (e:env I) (f:J->I)(g:K->J) r :
 tracks g (addC (along g r) (project (compose f g) e)) (addC r (project f e)).
Proof. split;[intros i|intros [|i]];intros n L h w x;reflexivity. Qed.

Lemma all_values B : (forall I (e:env I),regular e->span(C B e)) ->
 forall I (e:env I),regular e->span(C (TAllV B) e).
Proof.
 intros HB I e W;split;[apply throughout_good|];split.
 - intros n J f w x y E H K g k u F As r AR SR.
   destruct (HB _ (addV r (project (compose f g) e)) (regular_addV _ _ _ SR (regular_project _ _ _ _ W))) as [_ [PQ _]].
   eapply PQ;[|exact (H K g k u F As r AR SR)];intro i;unfold compose;now rewrite E.
 - intros n J f w x y H E K g k u F As r AR SR.
   set (a:=compose f g).
   destruct (HB _ (addV r (project a e)) (regular_addV _ _ _ SR (regular_project _ _ _ _ W))) as [_ [PB SB]].
   eapply SB;[exact (H K g k u F As r AR SR)|]. intro i.
   pose proof (future_coordinate I cm (C (TAllV B) e) (throughout_good _ _ _) n J f w x y E K g k u F i) as EF.
   set (j:=@constant bool K i).
   unfold at_index in EF;cbn [compT] in EF.
   apply now in EF.
   specialize (EF (constant (As i)) (along j r) (admissible_along _ _ _ _ _ AR) (span_along _ _ _ _ _ SR)).
   pose proof (proj2 commute B _ _ _ _ _ (variable_project_v I K bool e a j r) k bool identifier (pull k j u)) as P.
   apply (P _) in EF.
   eapply PB;[|exact EF];intros [];reflexivity.
Qed.

Lemma all_computations B : (forall I (e:env I),regular e->span(C B e)) ->
 forall I (e:env I),regular e->span(C (TAllC B) e).
Proof.
 intros HB I e W;split;[apply throughout_good|];split.
 - intros n J f w x y E H K g k u F Bs r AR [SR T].
   destruct (HB _ (addC r (project (compose f g) e)) (regular_addC _ _ _ SR (regular_project _ _ _ _ W))) as [_ [PQ _]].
   eapply PQ;[|exact (H K g k u F Bs r AR (conj SR T))];intro i;unfold compose;now rewrite E.
 - intros n J f w x y H E K g k u F Bs r AR [SR T].
   set (a:=compose f g).
   destruct (HB _ (addC r (project a e)) (regular_addC _ _ _ SR (regular_project _ _ _ _ W))) as [_ [PB SB]].
   eapply SB;[exact (H K g k u F Bs r AR (conj SR T))|]. intro i.
   pose proof (future_coordinate I cm (C (TAllC B) e) (throughout_good _ _ _) n J f w x y E K g k u F i) as EF.
   set (j:=@constant bool K i).
   unfold at_index in EF;cbn [compT] in EF.
   apply now in EF.
   specialize (EF (constant (Bs i)) (along j r) (admissible_along _ _ _ _ _ AR)
     (conj (span_along _ _ _ _ _ SR) (extra_project K bool j r T))).
   pose proof (proj2 commute B _ _ _ _ _ (variable_project_c I K bool e a j r) k bool identifier (pull k j u)) as P.
   apply (P _) in EF.
   eapply PB;[|exact EF];intros [];reflexivity.
Qed.

Theorem native_type_spans :
 (forall A I(e:env I),regular e->span (V A e)) /\
 (forall B I(e:env I),regular e->span (C B e)).
Proof.
 apply vty_cty_ind.
 - intros i I e E;apply E.
 - intros I e E;split;[apply value_bool|]. split.
   + intros n J f w x y Eq [b H];exists b;intro j;rewrite <-(Eq j);apply H.
   + intros n J f w x y [b H] Eq;exists b;intro j;destruct (Eq j) as [b' D].
     specialize (D true) as Y;specialize (D false) as X;cbn [pair] in X,Y;rewrite Y,<-X;apply H.
 - intros A HA B HB I e E. specialize (HA I e E);specialize (HB I e E);split;[apply value_prod;[apply HA|apply HB]|].
   split;[|exact (product_saturated _ _ _ HA HB)].
   intros n J f w x y Eq (zs & ts & H & Z & T);exists zs,ts;split;[intro i;rewrite <-(Eq i);apply H|auto].
 - intros B HB I e E;specialize (HB I e E);split;[apply value_thunk,HB|].
   split;[|exact (thunk_saturated _ _ HB)]. intros n J f w x y Eq (ms & H & T);exists ms;split;[intro i;rewrite <-(Eq i);apply H|exact T].
 - intros;apply key_span.
 - intros;apply dynamic_span.
 - intros i I e E;apply E.
 - intros;apply ground_span.
 - intros A HA B HB I e E;apply arrow_span;auto.
 - intros B HB;apply all_values,HB.
 - intros B HB;apply all_computations,HB.
Qed.
Theorem native_diagonal_per B : forall I(e:env I),regular e ->
 forall n J f w j, let Eq:=at_index (C B e) n J f w j in
 (forall x y,Eq x y->Eq y x) /\ (forall x y z,Eq x y->Eq y z->Eq x z).
Proof. intros I e E n J f w j;apply index_per,(proj2 native_type_spans _ _ _ E). Qed.
Corollary pure_type_spans :
 (forall A,plV A=true ->forall I(e:env I),regular e->span(V A e)) /\
 (forall B,plC B=true ->forall I(e:env I),regular e->span(C B e)).
Proof. split;intros;[apply (proj1 native_type_spans)|apply (proj2 native_type_spans)];assumption. Qed.
Corollary pure_diagonal_per B : plC B=true -> forall I(e:env I),regular e ->
 forall n J f w j,let Eq:=at_index(C B e) n J f w j in
 (forall x y,Eq x y->Eq y x) /\ (forall x y z,Eq x y->Eq y z->Eq x z).
Proof. intros _;apply native_diagonal_per. Qed.
End interpretation.
Print Assumptions native_type_spans.
Print Assumptions native_diagonal_per.
