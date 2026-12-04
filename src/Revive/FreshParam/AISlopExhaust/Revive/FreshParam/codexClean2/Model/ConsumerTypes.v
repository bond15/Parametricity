(* Identity extension at interfaces built from ordinary PL variables,
   products, thunks, arrows and the pointed universal
       consumer B = forall X. X -> U (X -> B) -> B.
   The universal may occur on either side of an arrow. The relation below
   is LogicalTypes.interpretC on the actual type syntax. *)
From Stdlib Require Import List.
Import ListNotations.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import PLExamples CtxEquiv.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Dynamic Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Programs Adequacy Orthogonality EndpointLaws PredicateSpans AdmissiblePredicates RelativePredicates RelativeArrows RelativeUniversals DynamicPredicates LogicalTypes LogicalSubstitution IdentityExtension Pointed LogicalPrograms SourceIdentity.

Inductive value_interface : vty->Prop :=
| interface_variable i : value_interface (var_vty i)
| interface_bool : value_interface TBool
| interface_pair A B : value_interface A -> value_interface B -> value_interface (TProd A B)
| interface_thunk B : comp_interface B -> value_interface (TU B)
with comp_interface : cty->Prop :=
| interface_cvariable i : comp_interface (var_cty i)
| interface_observation : comp_interface TObs
| interface_arrow A B : value_interface A -> comp_interface B -> comp_interface (TArr A B)
| interface_consumer B : comp_interface B -> comp_interface (consumer B).
Scheme vinterface_ind := Induction for value_interface Sort Prop
  with cinterface_ind := Induction for comp_interface Sort Prop.
Combined Scheme interfaces_ind from vinterface_ind,cinterface_ind.

Section interpretation.
Context (values : relation_sort vl) (computations : relation_sort cm).
Hypothesis stable_values : forall I P Q D, values I P Q D -> stable P Q D.
Hypothesis singleton_pairs : forall (I:Set) (x y:I->vl),
  values I (point x) (point y) (fun _ _ _ _ _ _=>True).

Local Abbreviation logical := (interpretC values computations).
Definition exact_at B := forall (I:Set) (e:env I), well_formed e -> forall n J f w m p,
  C B e n J f w m -> C B e n J f w p ->
  (logical B (diagonal e) n J f w m p <-> equal (C B e) n f w m p).

(* The quantified relation on X drops out of the result type B. *)
Local Lemma body_relation B {I J:Set} (e:env I) (f:J->I) r s D :
  pred_equivalent (logical (ren_cty shift id B) (add_value r s D (project_assignment f (diagonal e))))
                  (pred_along f (logical B (diagonal e))).
Proof.
  intros n K g w x y.
  rewrite (proj2 (logical_rename values computations) B _ _ _ _ _
    (drop_value_assignment (project_assignment f (diagonal e)) r s D) n K g w x y).
  apply (proj2 (interpretation_project values computations) B _ _ _ _ _
    (actual_projection (diagonal e) f)).
Qed.

Local Lemma result_equality B : exact_at B -> forall (I J:Set) (e:env I) n (f:J->I) w x y,
  well_formed e -> equal (C B e) n f w x y -> logical B (diagonal e) n J f w x y.
Proof.
  intros E I J e n f w x y W H.
  destruct (equal_domains _ _ _ _ _ _ (proj2 type_spans B I e W) H) as [X Y].
  apply (E I e W n J f w x y X Y), H.
Qed.

Local Lemma consider_callback B {I J K:Set} (e:env I) (f:K->I) (r:@family vl K)
    n (g:J->K) w cs xs :
  well_formed e ->
  V (TU (TArr (var_vty 0) (ren_cty shift id B))) (addV r (project f e)) n J g w cs ->
  r n J g w xs -> C B e n J (compose f g) w (fun i=>App (body(cs i)) (xs i)).
Proof.
  intros W (ds & shape & T) X. apply now in T. specialize (T xs X).
  apply (proj1 (result_in_instance B e f r n J g w _)) in T.
  refine (proj1 (proj2 (proj2 type_spans B I e W)) n J _ w _ _ _ T).
  intro i;rewrite shape;reflexivity.
Qed.

(* Use the heterogeneous callback on the two supplied points. Its result
   is related at B, so the pointed consumer gives related final answers. *)
Lemma consumer_to_formula B : exact_at B ->
  computation_inclusion values computations false (consumer B).
Proof.
 intros E I e W n J f w m p M N eq.
 intros K g k u F As Bs r s D Sr Ss SD L h l v G x y X Y R
   H i a z U cs ds Cs Ds callbacks.
 set (idx:=compose g (compose h i)).
 assert (From:access n (pull n idx w) a z).
 { eapply access_compose;[exact F|]. eapply access_compose;eassumption. }
 pose proof (related_future _ _ _ _ r l h v x i a z (proj1 Sr) X U) as X'.
 pose proof (related_future _ _ _ _ s l h v y i a z (proj1 Ss) Y U) as Y'.
 pose proof (stable_values _ _ _ _ SD) as stable_D.
 pose proof (pred_access stable_D _ _ _ _ _ _ (pred_pull stable_D _ _ _ _ _ _ R H i) _ _ U) as R'.
 pose proof (callbacks H identifier a z ltac:(rewrite pull_identity;constructor)
                (compose x i) (compose y i) X' Y' R') as call.
 apply (proj1 (body_relation B e (compose f g) r s D a H (compose h i) z _ _)) in call.
 pose proof (consider_callback B e (compose f g) r a (compose h i) z cs (compose x i) W Cs X') as left_typed.
 pose proof (consider_callback B e (compose f g) s a (compose h i) z ds (compose y i) W Ds Y') as right_typed.
 apply (proj1 (E I e W a H (compose f idx) z _ _ left_typed right_typed)) in call.
 pose proof (vary_point B e n f w m p W eq H idx a z From
              (compose As (compose h i)) (compose Bs (compose h i)) (compose x i) (compose y i)
              (fun j=>body(cs j)) (fun j=>body(ds j)) call) as result.
 destruct Cs as (ss & shape_s & _); destruct Ds as (ts & shape_t & _).
 apply (proj2 (body_relation B e (compose f g) r s D a H (compose h i) z _ _)).
 apply (result_equality B E I H e a (compose f idx) z _ _ W).
 refine (proj1 (equal_ext _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 type_spans B I e W))) _ _) result).
 - intro j; unfold call_at;rewrite (shape_s j);reflexivity.
 - intro j; unfold call_at;rewrite (shape_t j);reflexivity.
Qed.

Local Lemma restrict_callback B {I J:Set} (e:env I) n (f:J->I) w s x :
  well_formed e -> C B e n J f w (fun i=>App(s i)(x i)) ->
  V (TU (TArr (var_vty 0) (ren_cty shift id B))) (addV (point x) (project f e))
    n J identifier w (fun i=>VThunk(s i)).
Proof.
 intros W X. exists s;split;[reflexivity|].
 intros K g k u F xs Args. apply (proj2 (result_in_instance B e f (point x) k K g u _)).
 exact (callback_at_point _ _ _ _ _ _ (proj2 type_spans B I e W) X K g k u F xs Args).
Qed.

(* Instantiate X on its two singleton domains. A callback which agrees
   on this one pair meets every test of the instantiated arrow. *)
Lemma formula_to_consumer B : exact_at B ->
  computation_inclusion values computations true (consumer B).
Proof.
 intros E I e W n J f w m p M N logical_functions.
 apply (proj2 (point_characterization B e n f w m p W)).
 intros K h k u F As Bs x y ss ts result.
 set (base:=compose f h).
 set (rel:=fun (l:nat) (L:Set) (_:L->K) (_:world l L) (_ _:L->vl)=>True).
 pose proof (logical_functions K h k u F As Bs (point x) (point y) rel
           (point_span x) (point_span y) (singleton_pairs K x y)) as poly.
 assert (now_u:access k (pull k identifier u) k u) by (rewrite pull_identity;constructor).
 specialize (poly K identifier k u now_u x y (fun _=>eq_refl) (fun _=>eq_refl) Logic.I).
 destruct (equal_domains _ _ _ _ _ _ (proj2 type_spans B I e W) result) as [L R].
 specialize (poly K identifier k u now_u (fun j=>VThunk(ss j)) (fun j=>VThunk(ts j))
   (restrict_callback B e k base u ss x W L) (restrict_callback B e k base u ts y W R)).
 assert (callbacks:forall (L:Set)(g:L->K) l v, access k (pull k g u) l v -> forall a b,
   point x l L g v a -> point y l L g v b -> rel l L g v a b ->
   logical (ren_cty shift id B) (add_value (point x)(point y) rel (project_assignment base (diagonal e)))
    l L g v (fun i=>App(ss(g i))(a i))(fun i=>App(ts(g i))(b i))).
 { intros L' g l v G a b X Y _. apply (proj2 (body_relation B e base (point x)(point y) rel l L' g v _ _)).
   apply (result_equality B E I L' e l (compose base g) v _ _ W).
   pose proof (equal_future (C B e) _ _ _ _ _ _ _ _ (proj2 type_spans B I e W) result G) as future.
   refine (proj1 (equal_ext _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 type_spans B I e W))) _ _) future).
   - intro j;unfold compose;rewrite X;reflexivity.
   - intro j;unfold compose;rewrite Y;reflexivity. }
 specialize (poly callbacks).
 apply (proj1 (body_relation B e base (point x)(point y) rel k K identifier u _ _)) in poly.
 assert (domains:forall (term:J->cm) (types:K->vty) (xs:K->vl) (cs:K->cm),
   C (consumer B) e n J f w term -> C B e k K base u (fun i=>App(cs i)(xs i)) ->
   C B e k K base u (fun i=>call_at (term(h i)) (types i) (xs i) (cs i))).
 { intros term types xs cs T args. apply (apply_at_point B e k base u _ types xs cs W);[|exact args].
   exact(related_future _ _ _ _ _ _ _ _ _ _ _ _ (proj1(proj2 type_spans (consumer B) I e W)) T F). }
 exact (proj1 (E I e W k K base u _ _ (domains m As x ss M L) (domains p Bs y ts N R)) poly).
Qed.

Theorem consumer_identity B : exact_at B -> exact_at (consumer B).
Proof.
 intros E I e W n J f w m p M N. split.
 - exact (formula_to_consumer B E I e W n J f w m p M N).
 - exact (consumer_to_formula B E I e W n J f w m p M N).
Qed.

Definition value_exact A := forall (I:Set) (e:env I), well_formed e -> forall n J f w x y,
  V A e n J f w x -> V A e n J f w y ->
  (interpretV values computations A (diagonal e) n J f w x y <-> equal (V A e) n f w x y).

Theorem interface_identity :
 (forall A, value_interface A -> value_exact A) /\
 (forall B, comp_interface B -> exact_at B).
Proof.
 apply interfaces_ind.
 - intros;red;intros;reflexivity.
 - red;intros;reflexivity.
 - intros A B _ EA _ EB I e W n J f w x y X Y.
   pose proof (product_parts I _ _ (proj1(proj2(proj1 type_spans A I e W)))
     (proj1(proj2(proj1 type_spans B I e W)))) as parts.
   destruct (proj1 (parts n J f w x) X) as [_ [XA XB]].
   destruct (proj1 (parts n J f w y) Y) as [_ [YA YB]].
   rewrite (product_fields _ _ _ _ _ _ _ _ W X Y).
   rewrite <- (EA I e W n J f w _ _ XA YA), <- (EB I e W n J f w _ _ XB YB).
   reflexivity.
 - intros B _ E I e W n J f w x y X Y.
   pose proof (thunk_parts I _ (proj1(proj2(proj2 type_spans B I e W)))) as parts.
   destruct (proj1 (parts n J f w x) X) as [_ M].
   destruct (proj1 (parts n J f w y) Y) as [_ N].
   rewrite (thunk_bodies _ _ _ _ _ _ _ W X Y), <- (E I e W n J f w _ _ M N);reflexivity.
 - intros;red;intros;reflexivity.
 - red;intros;reflexivity.
 - intros A B _ EA _ EB I e W n J f w m p M N.
   split.
   + apply (arrow_inclusion e true A B _ _ W);[| |exact M|exact N].
     * intros k K g u x y X Y;exact (proj2 (EA I e W k K g u x y X Y)).
     * intros k K g u x y X Y;exact (proj1 (EB I e W k K g u x y X Y)).
   + apply (arrow_inclusion e false A B _ _ W);[| |exact M|exact N].
     * intros k K g u x y X Y;exact (proj1 (EA I e W k K g u x y X Y)).
     * intros k K g u x y X Y;exact (proj2 (EB I e W k K g u x y X Y)).
 - intros B _ E;apply consumer_identity,E.
Qed.

(* These are actual FPL programs. Closing substitutions may supply freshly
   allocated native values even where a source program expects a callback. *)
Theorem native_consumer_parametric Γ m B :
  FPL ∣ [] ∣ Γ ⊢c m:B -> comp_interface B -> forall (I J:Set) (e:env I)
  n (f:J->I) w α β γ, well_formed e -> bindings e n f w Γ γ ->
  let ms := fun j=>subst_cm (α j) (β j) (γ j) m in
  logical B (diagonal e) n J f w ms ms.
Proof.
  intros T interface I J e n f w α β γ W G ms.
  pose proof (proj2 (Programs.fundamental unit) [] Γ m B T eq_refl I J (constant tt)
        e n f w α β γ W G) as typed.
  apply (proj2 (proj2 interface_identity B interface I e W n J f w ms ms typed typed)).
  apply equal_domain;[apply(proj2 type_spans),W|exact typed].
Qed.

Theorem native_contextual Γ m p B :
  FPL ∣ [] ∣ Γ ⊢c m:B -> FPL ∣ [] ∣ Γ ⊢c p:B -> comp_interface B ->
  logical_equation values computations Γ B m p -> ctx_equiv FPL Γ m p B.
Proof.
  intros M N interface eq. apply Adequacy.endpoint_adequacy;[exact M|exact N|].
  intros I J e n f w j α β γ W G.
  pose proof (proj2 (Programs.fundamental unit) [] Γ m B M eq_refl I J (constant tt) e n f w
       (constant α) (constant β) γ W G) as L.
  pose proof (proj2 (Programs.fundamental unit) [] Γ p B N eq_refl I J (constant tt) e n f w
       (constant α) (constant β) γ W G) as R.
  pose proof (proj1 (proj2 interface_identity B interface I e W n J f w _ _ L R)
      (eq I J e n f w α β γ W G)) as E.
  exact (proj2 (proj1 (equal_iff _ _ _ _ _ _ (proj2 type_spans B I e W)) E) j).
Qed.
End interpretation.

Definition standard_identity := interface_identity value_relation comp_relation
  (fun _ _ _ _ valid=>valid)
  (fun K x y=>ltac:(constructor;intros;exact Logic.I)).
Print Assumptions standard_identity.
Print Assumptions native_consumer_parametric.
Print Assumptions native_contextual.

Lemma logical_native_inputs {I J:Set} (e:env I) n (f:J->I) w Γ γ :
  Forall value_interface Γ -> well_formed e -> bindings e n f w Γ γ ->
  substitutions value_relation comp_relation (diagonal e) n f w Γ γ γ.
Proof.
  intros types W G. split;[exact G|]. split;[exact G|].
  intros i A at_i. pose proof (G i A at_i) as X.
  assert (iface:value_interface A).
  { apply (proj1 (Forall_forall _ _) types). eapply nth_error_In,at_i. }
  apply (proj2 (proj1 standard_identity A iface I e W n J f w _ _ X X)).
  apply equal_domain;[apply (proj1 type_spans),W|exact X].
Qed.

(* Only the free inputs have restricted types. The source term can
   quantify over arbitrary value and computation types in its result. *)
Corollary source_with_native_consumers Γ m B :
  PL ∣ [] ∣ Γ ⊢c m:B -> Forall (fun A=>plV A=true) Γ -> Forall value_interface Γ ->
  forall (I J:Set) (e:env I) n (f:J->I) w α β γ, well_formed e -> bindings e n f w Γ γ ->
  reflects_terms (C B e) (logicalC B (diagonal e)) n f w (fun j=>subst_cm (α j) (β j) (γ j) m).
Proof.
  intros M pure types I J e n f w α β γ W G.
  apply (proj2 source_identity_at Γ m B M pure I J e n f w α β γ W).
  apply logical_native_inputs;assumption.
Qed.
Print Assumptions source_with_native_consumers.

Example higher_order_consumer : comp_interface (TArr (TU Tk) (consumer Tk)).
Proof.
  change (comp_interface (TArr (TU (consumer TObs)) (consumer (consumer TObs)))).
  apply interface_arrow; [apply interface_thunk|]; repeat apply interface_consumer; apply interface_observation.
Qed.
