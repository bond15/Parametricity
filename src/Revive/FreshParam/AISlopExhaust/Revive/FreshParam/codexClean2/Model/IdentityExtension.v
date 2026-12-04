(* Diagonal interpretation of free PL types. The two directions of identity
   extension switch at a function argument. At a positive universal, a
   logical test may choose identical instances and the equality relation. *)
From Stdlib Require Import Bool List.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import Syntax Typing CtxEquiv.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality EndpointLaws PredicateSpans AdmissiblePredicates RelativePredicates RelativeArrows RelativeUniversals LogicalTypes Programs Adequacy.
Import ListNotations.

Definition diagonal {I:Set} (e:env I) : assignment I :=
  Assignment e e (fun i=>equality (valvar e i)) (fun i=>equality (compvar e i)).

Lemma diagonal_well_formed {I:Set} (e:env I) : well_formed e -> valid (diagonal e).
Proof.
  intro W;split;[exact W|split;[exact W|split;intro i]].
  - apply equality_stable,W.
  - apply equality_relative,W.
Qed.

Lemma diagonal_value_body {I K:Set} (f:K->I) (e:env I) r :
  assignment_tracks identifier (add_value r r (equality r) (project_assignment f (diagonal e)))
    (diagonal (addV r (project f e))).
Proof.
  split;[split;intros i n J h w x;reflexivity|]. split;[split;intros i n J h w x;reflexivity|].
  split;[intros [|i]|intro i];intros n J h w x y;reflexivity.
Qed.
Lemma diagonal_comp_body {I K:Set} (f:K->I) (e:env I) r :
  assignment_tracks identifier (add_comp r r (equality r) (project_assignment f (diagonal e)))
    (diagonal (addC r (project f e))).
Proof.
  split;[split;intros i n J h w x;reflexivity|]. split;[split;intros i n J h w x;reflexivity|].
  split;[intro i|intros [|i]];intros n J h w x y;reflexivity.
Qed.

Definition implies (positive:bool) (logical native:Prop) : Prop :=
  if positive then logical -> native else native -> logical.

(* True in the polarities for which structural inclusion needs only
   the homogeneous instances of a universal. *)
Fixpoint allowedV (positive:bool) (A:vty) : bool := match A with
  | var_vty _ | TBool => true
  | TProd A B => allowedV positive A && allowedV positive B
  | TU B => allowedC positive B
  | TCase _ | TOSum => false
  end
with allowedC (positive:bool) (B:cty) : bool := match B with
  | var_cty _ | TObs => true
  | TArr A B => allowedV (negb positive) A && allowedC positive B
  | TAllV B | TAllC B => positive && allowedC positive B
  end.

Definition inclusion {X:Type}{I:Set} (p:bool) (P:@family X I) (D:predicate X I) :=
  forall n J f w x y, P n J f w x -> P n J f w y -> implies p (D n J f w x y) (equal P n f w x y).

Lemma equal_domains {X:Type}{I J:Set} (P:@family X I) n (f:J->I) w x y :
  span P -> equal P n f w x y -> P n J f w x /\ P n J f w y.
Proof.
  intros S E;apply (equal_iff _ _ _ _ _ _ S) in E as [X' same].
  split;[exact X'|exact(proj2(proj2 S) n J f w x y X' same)].
Qed.

Lemma equal_ext {X:Type}{I J:Set} (P:@family X I) n (f:J->I) w x y x' y' :
  pointwise P -> (forall j,x j=x' j) -> (forall j,y j=y' j) ->
  (equal P n f w x y <-> equal P n f w x' y').
Proof.
  intros ext left right;split;intro H;eapply ext;[|exact H| |exact H].
  all: intros [[] j];unfold choose;cbn;auto.
Qed.

Lemma product_fields {I J:Set}(e:env I) n (f:J->I) w A B x y :
  well_formed e -> V (TProd A B) e n J f w x -> V (TProd A B) e n J f w y ->
  (equal (V (TProd A B) e) n f w x y <->
   equal (V A e) n f w (fun i=>left_field(x i))(fun i=>left_field(y i)) /\
   equal (V B e) n f w (fun i=>right_field(x i))(fun i=>right_field(y i))).
Proof.
  intros W X Y.
  pose proof (product_parts I _ _ (proj1(proj2(proj1 type_spans A I e W)))
    (proj1(proj2(proj1 type_spans B I e W)))) as parts.
  destruct (proj1 (parts n J f w x) X) as [pairX _].
  destruct (proj1 (parts n J f w y) Y) as [pairY _].
  rewrite (equal_ext _ _ _ _ _ _ _ _ (proj1(proj2(proj1 type_spans _ I e W))) pairX pairY).
  apply product_equality,W.
Qed.

Lemma thunk_bodies {I J:Set}(e:env I) n (f:J->I) w B x y :
  well_formed e -> V (TU B) e n J f w x -> V (TU B) e n J f w y ->
  (equal (V (TU B) e) n f w x y <->equal (C B e) n f w (fun i=>body(x i))(fun i=>body(y i))).
Proof.
  intros W X Y.
  pose proof (thunk_parts I _ (proj1(proj2(proj2 type_spans B I e W)))) as parts.
  destruct (proj1 (parts n J f w x) X) as [thunkX _].
  destruct (proj1 (parts n J f w y) Y) as [thunkY _].
  rewrite (equal_ext _ _ _ _ _ _ _ _ (proj1(proj2(proj1 type_spans _ I e W))) thunkX thunkY).
  apply thunk_equality,W.
Qed.

Lemma arrow_inclusion {I:Set}(e:env I) p A B (D:predicate vl I) (E:predicate cm I) :
  well_formed e -> inclusion (negb p) (V A e) D -> inclusion p (C B e) E ->
  inclusion p (C (TArr A B) e) (arrow_pred (V A e) (V A e) D E).
Proof.
  intros W Arg Cod. pose proof (proj1 type_spans A I e W) as VA. destruct p.
  - intros n J f w m q M N L. apply (arrow_equality _ _ _ _ _ _ _ _ W M).
    intros K g k u F x y EQ. destruct (equal_domains _ _ _ _ _ _ VA EQ) as [X Y].
    exact (Cod _ _ _ _ _ _ (M K g k u F x X) (N K g k u F y Y)
             (L K g k u F x y X Y (Arg k K (compose f g) u x y X Y EQ))).
  - intros n J f w m q M N EQ K g k u F x y X Y L.
    exact (Cod _ _ _ _ _ _ (M K g k u F x X) (N K g k u F y Y)
            (proj1 (arrow_equality _ _ _ _ _ _ _ _ W M) EQ K g k u F x y
             (Arg k K (compose f g) u x y X Y L))).
Qed.

Section relation_classes.
Context (rv:relation_sort vl) (rc:relation_sort cm).
Hypothesis tests_value_equality : forall I (P:@family vl I), span P -> rv I P P (equality P).
Hypothesis tests_comp_equality : forall I (P:@family cm I), computation P -> rc I P P (equality P).

Definition value_inclusion p A := forall I (e:env I),
  well_formed e -> inclusion p (V A e) (interpretV rv rc A (diagonal e)).
Definition computation_inclusion p B := forall I (e:env I),
  well_formed e -> inclusion p (C B e) (interpretC rv rc B (diagonal e)).

(* These are the precise obligations left by structural induction. If a
   universal occurs negatively, its proof may use arbitrary heterogeneous
   instances. All other clauses reduce to smaller types. *)
Fixpoint value_obligations (p:bool) (A:vty) : Prop := match A with
  | var_vty _ | TBool => True
  | TProd A B => value_obligations p A /\ value_obligations p B
  | TU B => computation_obligations p B
  | TCase _ | TOSum => False
  end
with computation_obligations (p:bool) (B:cty) : Prop := match B with
  | var_cty _ | TObs => True
  | TArr A B => value_obligations (negb p) A /\ computation_obligations p B
  | TAllV b | TAllC b => if p then computation_obligations true b else computation_inclusion false B
  end.

Theorem structural_inclusion :
 (forall A p, value_obligations p A -> value_inclusion p A) /\
 (forall B p, computation_obligations p B -> computation_inclusion p B).
Proof.
  apply vty_cty_ind.
  - intros i [] _ I e W n J f w x y X Y H;exact H.
  - intros [] _ I e W n J f w x y X Y H;exact H.
  - intros A HA B HB p [a b] I e W n J f w x y X Y.
    pose proof (product_parts I _ _ (proj1(proj2(proj1 type_spans A I e W)))
      (proj1(proj2(proj1 type_spans B I e W)))) as parts.
    destruct (proj1 (parts n J f w x) X) as [_ [XA XB]].
    destruct (proj1 (parts n J f w y) Y) as [_ [YA YB]].
    pose proof (HA p a I e W n J f w _ _ XA YA) as L.
    pose proof (HB p b I e W n J f w _ _ XB YB) as R.
    pose proof (product_fields _ _ _ _ _ _ _ _ W X Y) as fields.
    destruct p;cbn [implies interpretV generalV] in *.
    + intros [U T];apply fields;auto.
    + intro H;destruct (proj1 fields H) as [U T];auto.
  - intros B HB p allowed I e W n J f w x y X Y.
    pose proof (thunk_parts I _ (proj1(proj2(proj2 type_spans B I e W)))) as parts.
    destruct (proj1 (parts n J f w x) X) as [_ Xbody].
    destruct (proj1 (parts n J f w y) Y) as [_ Ybody].
    pose proof (thunk_bodies _ _ _ _ _ _ _ W X Y) as eq_body.
    destruct p;intro H.
    + apply eq_body;exact (HB _ allowed I e W n J f w _ _ Xbody Ybody H).
    + exact (HB _ allowed I e W n J f w _ _ Xbody Ybody (proj1 eq_body H)).
  - intros A HA p [].
  - intros p [].
  - intros i [] _ I e W n J f w x y X Y H;exact H.
  - intros [] _ I e W n J f w x y X Y H;exact H.
  - intros A HA B HB p [a b] I e W.
    apply arrow_inclusion;[exact W|apply HA;assumption|apply HB;assumption].
  - intros B HB [|] allowed;[|exact allowed];intros I e W n J f w m q M N H.
    apply (all_value_equality _ _ _ _ _ _ _ W M);intros K g k u F As r Sr.
    set (e':=addV r (project (compose f g) e)).
    assert (W':well_formed e') by (apply addV_wf;[exact Sr|apply project_wf,W]).
    apply (HB true allowed K e' W' k K identifier u _ _
      (M K g k u F As r (proj1 Sr) Sr) (N K g k u F As r (proj1 Sr) Sr)).
    apply (proj1 (proj2 (interpretation_project rv rc) B _ _ _ _ _ (diagonal_value_body (compose f g) e r) k K identifier _ _ _)).
    exact (H K g k u F As As r r (equality r) Sr Sr (tests_value_equality K r Sr)).
  - intros B HB [|] allowed;[|exact allowed];intros I e W n J f w m q M N H.
    apply (all_comp_equality _ _ _ _ _ _ _ W M);intros K g k u F As r Sr Cr.
    set (e':=addC r (project (compose f g) e)).
    assert (W':well_formed e') by (apply addC_wf;[exact Sr|exact Cr|apply project_wf,W]).
    apply (HB true allowed K e' W' k K identifier u _ _
      (M K g k u F As r (proj1 Sr) (conj Sr Cr)) (N K g k u F As r (proj1 Sr) (conj Sr Cr))).
    apply (proj1 (proj2 (interpretation_project rv rc) B _ _ _ _ _ (diagonal_comp_body (compose f g) e r) k K identifier _ _ _)).
    exact (H K g k u F As As r r (equality r) (conj Sr Cr) (conj Sr Cr)
      (tests_comp_equality K r (conj Sr Cr))).
Qed.

Lemma positive_obligations :
 (forall A p, allowedV p A=true -> value_obligations p A) /\
 (forall B p, allowedC p B=true -> computation_obligations p B).
Proof.
  apply vty_cty_ind;cbn;intros;try discriminate;try exact I.
  - apply andb_true_iff in H1 as [L R];split;auto.
  - auto.
  - apply andb_true_iff in H1 as [L R];split;auto.
  - destruct p;[auto|discriminate].
  - destruct p;[auto|discriminate].
Qed.

Theorem positive_universals :
 (forall A p, allowedV p A=true -> value_inclusion p A) /\
 (forall B p, allowedC p B=true -> computation_inclusion p B).
Proof.
 split;intros;[apply (proj1 structural_inclusion),(proj1 positive_obligations)|
   apply (proj2 structural_inclusion),(proj2 positive_obligations)];assumption.
Qed.

(* A PL type is quantifier-free exactly when it admits both polarities. *)
Definition quantifier_freeV A := allowedV true A && allowedV false A.
Definition quantifier_freeC B := allowedC true B && allowedC false B.
Theorem quantifier_free_in_classes :
 (forall A, quantifier_freeV A=true -> forall I (e:env I), well_formed e ->
   forall n J f w x y, V A e n J f w x -> V A e n J f w y ->
    (interpretV rv rc A (diagonal e) n J f w x y <-> equal (V A e) n f w x y)) /\
 (forall B, quantifier_freeC B=true -> forall I (e:env I), well_formed e ->
   forall n J f w m q, C B e n J f w m -> C B e n J f w q ->
    (interpretC rv rc B (diagonal e) n J f w m q <-> equal (C B e) n f w m q)).
Proof.
  split;intros T both I e W n J f w x y X Y;apply andb_true_iff in both as [forward backward];split.
  - exact (proj1 positive_universals T true forward I e W n J f w x y X Y).
  - exact (proj1 positive_universals T false backward I e W n J f w x y X Y).
  - exact (proj2 positive_universals T true forward I e W n J f w x y X Y).
  - exact (proj2 positive_universals T false backward I e W n J f w x y X Y).
Qed.

(* Both sides use the same closing substitutions. The context surrounding
   the hole is arbitrary FPL, including contexts that allocate names. *)
Definition logical_equation Γ B m p :=
 forall (I J:Set)(e:env I) n (f:J->I) w α β γ, well_formed e -> bindings e n f w Γ γ ->
 interpretC rv rc B (diagonal e) n J f w (fun j=>subst_cm α β (γ j) m) (fun j=>subst_cm α β (γ j) p).

Theorem logical_equation_contextual Γ B m p :
 FPL ∣ [] ∣ Γ ⊢c m:B -> FPL ∣ [] ∣ Γ ⊢c p:B ->
 computation_obligations true B -> logical_equation Γ B m p -> ctx_equiv FPL Γ m p B.
Proof.
  intros M N body eqn. apply endpoint_adequacy;[exact M|exact N|].
  intros I J e n f w j α β γ W bind.
  pose proof (proj2 (fundamental unit) [] Γ m B M eq_refl I J (constant tt) e n f w
    (constant α) (constant β) γ W bind) as left_typed.
  pose proof (proj2 (fundamental unit) [] Γ p B N eq_refl I J (constant tt) e n f w
    (constant α) (constant β) γ W bind) as right_typed.
  pose proof (proj2 structural_inclusion B true body I e W n J f w _ _
    left_typed right_typed (eqn I J e n f w α β γ W bind)) as eq.
  exact (proj2 (proj1 (equal_iff _ _ _ _ _ _ (proj2 type_spans B I e W)) eq) j).
Qed.

Corollary positive_contextual Γ B m p :
 FPL ∣ [] ∣ Γ ⊢c m:B -> FPL ∣ [] ∣ Γ ⊢c p:B ->
 allowedC true B=true -> logical_equation Γ B m p -> ctx_equiv FPL Γ m p B.
Proof.
  intros M N positive;apply logical_equation_contextual;[exact M|exact N|].
  apply (proj2 positive_obligations),positive.
Qed.
End relation_classes.

Definition quantifier_free_identity := quantifier_free_in_classes value_relation comp_relation
  (fun I P=>equality_stable P) (fun I P=>equality_relative P).

Print Assumptions positive_universals.
Print Assumptions quantifier_free_identity.
Print Assumptions positive_contextual.
