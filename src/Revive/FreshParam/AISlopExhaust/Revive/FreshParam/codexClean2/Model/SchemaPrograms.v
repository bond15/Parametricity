(* Native FPL clients may allocate at any closed FPL payload type. This
   includes several simultaneously live types and polymorphic payloads.
   Every other type annotation and instantiation remains unrestricted. *)
From Stdlib Require Import List.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import Syntax Typing FPLSubst.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Endpoint Dynamic Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality Substitution Programs Adequacy EndpointLaws PredicateSpans AdmissiblePredicates RelativePredicates RelativeUniversals RelativeEffects DynamicPredicates SchemaEffects LogicalTypes LogicalSubstitution LogicalPrograms IdentityExtension.
Import ListNotations.

From Revive.FreshParam.codexClean2.Model Require Export GuardedSchemas.
From Revive.FreshParam.codexClean2.Target Require Export AllocationTypes.
Definition closed_payload := closed_type.
Definition source_registry:=table fixed_codes.
Definition schemas:=registered_predicates source_registry.
Definition schemaV:=generalV schemas value_relation comp_relation.
Definition schemaC:=generalC schemas value_relation comp_relation.
Arguments schemaV A {I} e.
Arguments schemaC B {I} e.

Theorem pure_predicates (ops:dynamic_predicates)(rv:relation_sort vl)(rc:relation_sort cm):
 (forall A,plV A=true->forall I(e:assignment I),pred_equivalent(generalV ops rv rc A e)(interpretV rv rc A e)) /\
 (forall B,plC B=true->forall I(e:assignment I),pred_equivalent(generalC ops rv rc B e)(interpretC rv rc B e)).
Proof.
 apply vty_cty_ind.
 - intros i _ I e n J f w x y;reflexivity.
 - intros _ I e n J f w x y;reflexivity.
 - intros A HA B HB P I e n J f w x y;apply Bool.andb_true_iff in P as [PA PB].
   split;intros [X Y];split;[apply(HA PA I e),X|apply(HB PB I e),Y|apply(HA PA I e),X|apply(HB PB I e),Y].
 - intros B HB P I e n J f w x y;apply(HB P I e).
 - discriminate.
 - discriminate.
 - intros i _ I e n J f w x y;reflexivity.
 - intros _ I e n J f w x y;reflexivity.
 - intros A HA B HB P I e n J f w m p;apply Bool.andb_true_iff in P as [PA PB].
   split;intros H K g k u F x y X Y D;apply(HB PB I e);apply(H K g k u F x y X Y);apply(HA PA I e),D.
 - intros B HB P I e n J f w m p;split;intros H K g k u F a b r s d Sr Ss Sd;apply(HB P K (add_value r s d (project_assignment (compose f g) e))),H;assumption.
 - intros B HB P I e n J f w m p;split;intros H K g k u F a b r s d Sr Ss Sd;apply(HB P K (add_comp r s d (project_assignment (compose f g) e))),H;assumption.
Qed.
Lemma closed_representation A:closed_payload A->forall I(e:env I),equivalent (V A e)(representation (@over I source_registry) A).
Proof.
 intros Closed I e;set(g:=@constant I unit tt);set(d:=project g canonical).
 assert(T:sub_env (fun _=>TBool)(fun _=>TObs)e d) by (split;intro i;intros n J f w x;reflexivity).
 intros n J f w x;pose proof(proj1 subst_types A _ _ _ _ _ T n J f w x) as E;rewrite Closed in E;rewrite E.
 exact(proj1 type_project A unit I g d canonical (tracks_reflexive _ _ _ _) n J f w x).
Qed.
Lemma closed_relation A:closed_payload A->forall I(e:assignment I),pred_equivalent(schemaV A e)(payload_pred (@over I source_registry) A).
Proof.
 intros Closed I e;set(g:=@constant I unit tt);set(d:=project_assignment g (diagonal canonical)).
 assert(T:substitute_assignment schemas value_relation comp_relation (fun _=>TBool)(fun _=>TObs)e d) by
  (split;[split;intro i;intros n J f w x;reflexivity|];split;[split;intro i;intros n J f w x;reflexivity|];split;intro i;intros n J f w x y;reflexivity).
 intros n J f w x y.
 pose proof(proj1(general_substitute schemas value_relation comp_relation) A _ _ _ _ _ T n J f w x y) as E;rewrite Closed in E.
 rewrite E. rewrite(proj1(general_project schemas value_relation comp_relation) A unit I g d (diagonal canonical)(actual_projection _ _) n J f w x y).
 symmetry;apply(fixed_codes_unfold A n J (compose g f)).
Qed.

Local Abbreviation BV := (binary_v schemas value_relation comp_relation (@valid)).
Local Abbreviation BC := (binary_c schemas value_relation comp_relation (@valid)).
Local Abbreviation RV := (relational_v schemas value_relation comp_relation (@valid)).
Local Abbreviation RC := (relational_c schemas value_relation comp_relation (@valid)).
Local Abbreviation Sub := (program_substitutions schemas value_relation comp_relation).
Local Abbreviation Value := (both_v schemas FPL value_relation comp_relation (@valid) (fun _ _ W=>W)).
Local Abbreviation Comp := (both_c schemas FPL value_relation comp_relation (@valid) (fun _ _ W=>W)).
Local Abbreviation cons := (subst_cons schemas value_relation comp_relation).
Lemma native_types Γ:Forall (okV FPL) Γ.
Proof. induction Γ;constructor;auto;exact I. Qed.
Lemma schema_future {I J K:Set}(e:assignment I) n (f:J->I) w Γ γ δ (g:K->J) k u:
 valid e -> Sub e n f w Γ γ δ ->access n (pull n g w) k u->
 Sub e k (compose f g) u Γ (compose γ g)(compose δ g).
Proof.
 intros W G F;exact(subst_future schemas FPL value_relation comp_relation (@valid) (fun _ _ H=>H) value_admissible
 (fun A _ I e=>proj1(all_types schemas) A I e) e n f w Γ γ δ g k u W (native_types Γ) G F).
Qed.
Lemma binder_outputs Γ A m B:(forall z,FPL ∣ [] ∣ A::Γ ⊢c m z:B)->BC (A::Γ) m B->
 forall(I J:Set)(e:assignment I) n (f:J->I) w α β γ α' β' δ x y,
 valid e->Sub e n f w Γ γ δ->values_at (V A(left_env e))(V A(right_env e))(schemaV A e) n f w x y->
 related_outputs (C B(left_env e))(C B(right_env e))(schemaC B e) n f w
 (fun i=>vsubst1(subst_cm (up_vl_vty(α i))(up_vl_cty(β i))(up_vl_vl(γ i))(m false))(x i))
 (fun i=>vsubst1(subst_cm (up_vl_vty(α' i))(up_vl_cty(β' i))(up_vl_vl(δ i))(m true))(y i)).
Proof.
 intros T M I J e n f w α β γ α' β' δ x y W G [X [Y D]].
 set(γ':=fun i=>scons(x i)(γ i));set(δ':=fun i=>scons(y i)(δ i)).
 destruct(Comp _ _ _ T M I J e n f w α β γ' α' β' δ' W (cons e n f w Γ γ δ A x y G X Y D)) as [L [R H]].
 assert(E:forall i,vsubst1(subst_cm (up_vl_vty(α i))(up_vl_cty(β i))(up_vl_vl(γ i))(m false))(x i)=subst_cm(α i)(β i)(γ' i)(m false)) by (intro i;apply sub_vl1).
 assert(E':forall i,vsubst1(subst_cm (up_vl_vty(α' i))(up_vl_cty(β' i))(up_vl_vl(δ i))(m true))(y i)=subst_cm(α' i)(β' i)(δ' i)(m true)) by (intro i;apply sub_vl1).
 split;[eapply(proj1(proj2(proj2 type_spans B _ _ (proj1 W))));[intro i;symmetry;apply E|exact L]|].
 split;[eapply(proj1(proj2(proj2 type_spans B _ _ (proj1(proj2 W)))));[intro i;symmetry;apply E'|exact R]|].
 eapply (predicate_expansion (C B(left_env e))(C B(right_env e))(schemaC B e));[apply typed_comp,(proj1 W)|apply typed_comp,(proj1(proj2 W))|apply(proj1(proj2(all_types schemas) B I e W))|exact L|exact R| | |exact H].
 - intro i;rewrite E;intros k h s S;apply compare_refl.
 - intro i;rewrite E';intros k h s S;apply compare_refl.
Qed.
Lemma schema_inject Γ a v A:(forall z,FPL ∣ [] ∣ Γ ⊢v a z:TCase A)->(forall z,FPL ∣ [] ∣ Γ ⊢v v z:A)->
 BV Γ a (TCase A)->BV Γ v A->BV Γ (fun z=>VInj(a z)(v z)) TOSum.
Proof.
 intros Ta Tv K Vh I J e n f w α β γ α' β' δ W G.
 apply(pack (@over I source_registry)(V A(left_env e))(V A(right_env e))(schemaV A e) n f w _ _ _ _ (proj1 type_spans A I _ (proj1 W))(proj1 type_spans A I _ (proj1(proj2 W)))(proj1(all_types schemas) A I e W)(K _ _ _ _ _ _ _ _ _ _ _ _ W G)).
 exact(Value _ _ _ Tv Vh I J e n f w α β γ α' β' δ W G).
Qed.

Lemma registered_at A:closed_payload A->forall I(e:assignment I) n (J:Set) (f:J->I) w a,
 key(representation (@over I source_registry) A) n J f w a->
 shared_key (@over I source_registry) (representation (@over I source_registry) A)(representation (@over I source_registry) A)
 (payload_pred (@over I source_registry) A) n J f w a a->
 values_at (V (TCase A)(left_env e))(V (TCase A)(right_env e))(schemaV (TCase A) e) n f w a a.
Proof.
 intros Pure I e n J f w a Key Binary;pose proof(closed_representation A Pure I (left_env e)) as L.
 pose proof(closed_representation A Pure I (right_env e)) as R;pose proof(closed_relation A Pure I e) as V.
 split;[apply(key_iff _ _ L),Key|split;[apply(key_iff _ _ R),Key|]].
 exact(proj2(key_transport (@over I source_registry) identifier _ _ _ _ _ _ L R V n J f w a a) Binary).
Qed.
Lemma schema_new Γ A m B:closed_payload A->(forall z,FPL ∣ [] ∣ TCase A::Γ ⊢c m z:B)->
 BC (TCase A::Γ) m B->BC Γ (fun z=>New A(m z)) B.
Proof.
 intros Closed T M I J e n f w α β γ α' β' δ W G.
 cbn [subst_cm].
 eapply(register (@over I source_registry) A (C B(left_env e))(C B(right_env e))(schemaC B e) n f w).
 - apply typed_comp,(proj1 W).
 - apply typed_comp,(proj1(proj2 W)).
 - apply(proj2(all_types schemas) B I e W).
 - intro i;split;apply Closed.
 - intros K g k u F a X H;apply (binder_outputs _ _ _ _ T M I K e k (compose f g) u (compose α g)(compose β g)(compose γ g)
    (compose α' g)(compose β' g)(compose δ g) a a W).
   + exact(schema_future e n f w Γ γ δ g k u W G F).
   + apply(registered_at A Closed I e);assumption.
Qed.
Lemma schema_inspect Γ a v m p A B:(forall z,FPL ∣ [] ∣ Γ ⊢v a z:TCase A)->(forall z,FPL ∣ [] ∣ Γ ⊢v v z:TOSum)->
 (forall z,FPL ∣ [] ∣ A::Γ ⊢c m z:B)->(forall z,FPL ∣ [] ∣ Γ ⊢c p z:B)->BV Γ a (TCase A)->BV Γ v TOSum->
 BC (A::Γ) m B->BC Γ p B->BC Γ (fun z=>RecOSum(a z)(v z)(m z)(p z)) B.
Proof.
 intros Ta Tv Tm Tp Krel Vrel M N I J e n f w α β γ α' β' δ W G.
 cbn [subst_cm].
 eapply(inspect (@over I source_registry)(V A(left_env e))(V A(right_env e))(schemaV A e)(C B(left_env e))(C B(right_env e))(schemaC B e) n f w).
 - apply typed_comp,(proj1 W).
 - apply typed_comp,(proj1(proj2 W)).
 - apply(proj2(all_types schemas) B I e W).
 - exact(Krel I J e n f w α β γ α' β' δ W G).
 - exact(Vrel I J e n f w α β γ α' β' δ W G).
 - intros K g k u F x y XY;exact(binder_outputs _ _ _ _ Tm M I K e k (compose f g) u (compose α g)(compose β g)(compose γ g)
   (compose α' g)(compose β' g)(compose δ g) x y W (schema_future e n f w Γ γ δ g k u W G F) XY).
 - exact(Comp _ _ _ Tp N I J e n f w α β γ α' β' δ W G).
Qed.

Theorem schema_fundamental:
 (forall Γ v A,FPL ∣ [] ∣ Γ ⊢v v:A->safe_value closed_payload v->RV Γ v A) /\
 (forall Γ m B,FPL ∣ [] ∣ Γ ⊢c m:B->safe_comp closed_payload m->RC Γ m B).
Proof.
 pose proof(fundamental_with_effects schemas FPL value_relation comp_relation (@valid)
 (fun _ _ W=>W)(fun _ _ g e=>valid_project g e)(fun _ e r s D=>valid_value e r s D)(fun _ e r s D=>valid_comp e r s D)
 value_admissible computation_admissible (fun _ _ g r s D=>stable_along g r s D)(fun _ _ g r s D=>relative_along g r s D)
 (fun A _ I e=>proj1(all_types schemas) A I e)(fun B _ I e=>proj2(all_types schemas) B I e)
 closed_payload
 (fun _ Γ a v A Ta Tv=>schema_inject Γ (constant a)(constant v) A (fun _=>Ta)(fun _=>Tv))
 (fun _ Γ A m B can T=>schema_new Γ A (constant m) B can (fun _=>T))
 (fun _ Γ a v m p A B Ta Tv Tm Tp=>schema_inspect Γ (constant a)(constant v)(constant m)(constant p) A B
    (fun _=>Ta)(fun _=>Tv)(fun _=>Tm)(fun _=>Tp))) as [VR CR].
 split;intros Γ x A T S;[apply(VR [] Γ x A T eq_refl (native_types Γ) S)|apply(CR [] Γ x A T eq_refl (native_types Γ) S)].
Qed.

(* At a PL interface, both the free environment and the conclusion have
   their original binary PL interpretation. *)
Lemma pure_substitutions {I J:Set}(e:assignment I) n (f:J->I) w Γ γ δ:
 Forall(fun A=>plV A=true) Γ->
 substitutions value_relation comp_relation e n f w Γ γ δ->Sub e n f w Γ γ δ.
Proof.
 intros Pure [L [R H]];split;[exact L|split;[exact R|]]. intros x A Look.
 assert(C:plV A=true) by (apply(proj1(Forall_forall _ _) Pure);eapply nth_error_In;eassumption).
 apply(proj1(pure_predicates schemas value_relation comp_relation) A C I e),H,Look.
Qed.
Theorem native_client_parametric :
  (forall Γ value A,
    FPL ∣ [] ∣ Γ ⊢v value : A -> Forall (fun t => plV t = true) Γ -> plV A = true ->
    safe_value closed_payload value ->
    relational_v no_dynamic value_relation comp_relation (@valid) Γ value A) /\
  (forall Γ program B,
    FPL ∣ [] ∣ Γ ⊢c program : B -> Forall (fun t => plV t = true) Γ -> plC B = true ->
    safe_comp closed_payload program ->
    relational_c no_dynamic value_relation comp_relation (@valid) Γ program B).
Proof.
 split;intros Γ x A T Pure Ty Safe I J e n f w α β γ α' β' δ W G.
 - apply(proj1(pure_predicates schemas value_relation comp_relation) A Ty I e).
   exact(proj1 schema_fundamental _ _ _ T Safe I J e n f w α β γ α' β' δ W (pure_substitutions e n f w Γ γ δ Pure G)).
 - apply(proj2(pure_predicates schemas value_relation comp_relation) A Ty I e).
   exact(proj2 schema_fundamental _ _ _ T Safe I J e n f w α β γ α' β' δ W (pure_substitutions e n f w Γ γ δ Pure G)).
Qed.
Print Assumptions native_client_parametric.
