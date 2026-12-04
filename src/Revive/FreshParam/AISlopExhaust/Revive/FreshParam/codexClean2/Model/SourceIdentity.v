(* Identity extension from native equality to a PL logical relation for
   source syntax. Only the free variables have a polarity condition. The
   result type may contain value and computation universals in either polarity. *)
From Stdlib Require Import List.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import Typing.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Families Reindex Endpoint.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality Programs EndpointLaws PredicateSpans AdmissiblePredicates RelativePredicates LogicalTypes Fiberwise IdentityExtension LogicalPrograms.
Import ListNotations.

Definition local_PL_fundamental := relational_fundamental local_values local_computations (@local_environment)
 (fun _ _ W=>proj1 W)(fun _ _ g e=>local_project g e)(fun _ e r s D=>local_add_v e r s D)(fun _ e r s D=>local_add_c e r s D)
 (fun _ _ _ _ S=>proj1 S)(fun _ _ _ _ S=>proj1 S)local_v_along local_c_along
 (fun A Pure I e W=>conj(proj1 local_stability A Pure I e (proj1 W))(proj1 local_types A Pure I e W))
 (fun B Pure I e W=>conj(proj2 local_stability B Pure I e (proj1 W))(proj2 local_types B Pure I e W)).
Lemma local_diagonal {I:Set}(e:env I):well_formed e->local_environment(diagonal e).
Proof. intro W;split;[apply diagonal_well_formed,W|];split;intro i;apply equality_fiberwise,W. Qed.

Section source_identity.
Context (rv:relation_sort vl)(rc:relation_sort cm).
Context (test_v:forall I (P:@family vl I),span P->rv I P P (equality P))
 (test_c:forall I (P:@family cm I),computation P->rc I P P (equality P)).
Lemma logical_bindings {I J:Set}(e:env I) n (f:J->I) w Γ γ:well_formed e->
 Forall(fun A=>allowedV false A=true) Γ->bindings e n f w Γ γ->substitutions rv rc (diagonal e) n f w Γ γ γ.
Proof.
 intros W Types G;split;[exact G|];split;[exact G|];intros i A H;pose proof(G i A H) as X.
 eapply(proj1(positive_universals rv rc test_v test_c) A false);[apply(proj1(Forall_forall _ _) Types);eapply nth_error_In,H|exact W|exact X|exact X|].
 apply equal_domain;[apply(proj1 type_spans),W|exact X].
Qed.
End source_identity.

Definition reflects_terms {X:Type}{I J:Set}(P:@family X I)(D:predicate X I) n (f:J->I) w x :=
 forall y,equal P n f w x y ->D n J f w x y.
Lemma reflect_self {X:Type}{I J:Set}(P:@family X I)(D:predicate X I) n (f:J->I) w x:span P->stable P P D->
 D n J f w x x->reflects_terms P D n f w x.
Proof.
 intros SP SD T y H;apply(equal_iff _ _ _ _ _ _ SP) in H as [Dom Eq].
 eapply(pred_respects SD _ _ _ _ x x x y);[exact Dom|exact Dom| |exact Eq|exact T].
 intro j;exact(index_domain _ _ _ (proj1(proj1 SP))(proj1(proj2 SP)) _ _ _ _ _ j Dom).
Qed.
(* Relational inputs suffice at every source result type. The polarity
   criterion below is one way of obtaining them from native bindings. *)
Theorem source_identity_at:
 (forall Γ v A, PL ∣ [] ∣ Γ ⊢v v:A->Forall(fun A=>plV A=true) Γ->
  forall (I J:Set)(e:env I) n (f:J->I) w α β γ,well_formed e->substitutions value_relation comp_relation (diagonal e) n f w Γ γ γ->
  reflects_terms (V A e)(logicalV A (diagonal e)) n f w (fun j=>subst_vl(α j)(β j)(γ j)v)) /\
 (forall Γ m B, PL ∣ [] ∣ Γ ⊢c m:B->Forall(fun A=>plV A=true) Γ->
  forall (I J:Set)(e:env I) n (f:J->I) w α β γ,well_formed e->substitutions value_relation comp_relation (diagonal e) n f w Γ γ γ->
  reflects_terms (C B e)(logicalC B (diagonal e)) n f w (fun j=>subst_cm(α j)(β j)(γ j)m)).
Proof.
 split;intros Γ m B T Pure I J e n f w α β γ W Sub.
 - apply reflect_self;[apply(proj1 type_spans),W|apply(proj1 logical_types B (proj1 pure_types_of_PL _ _ _ _ T Pure) I (diagonal e)(diagonal_well_formed e W))|].
   exact(proj1 PL_fundamental [] Γ m B T eq_refl Pure I J (diagonal e) n f w α β γ α β γ (diagonal_well_formed e W) Sub).
 - apply reflect_self;[apply(proj2 type_spans),W|apply(proj2 logical_types B (proj2 pure_types_of_PL _ _ _ _ T Pure) I (diagonal e)(diagonal_well_formed e W))|].
   exact(proj2 PL_fundamental [] Γ m B T eq_refl Pure I J (diagonal e) n f w α β γ α β γ (diagonal_well_formed e W) Sub).
Qed.
Theorem source_identity:
 (forall Γ v A, PL ∣ [] ∣ Γ ⊢v v:A->Forall(fun A=>plV A=true) Γ->Forall(fun A=>allowedV false A=true) Γ->
  forall (I J:Set)(e:env I) n (f:J->I) w α β γ,well_formed e->bindings e n f w Γ γ->
  reflects_terms (V A e)(logicalV A (diagonal e)) n f w (fun j=>subst_vl(α j)(β j)(γ j)v)) /\
 (forall Γ m B, PL ∣ [] ∣ Γ ⊢c m:B->Forall(fun A=>plV A=true) Γ->Forall(fun A=>allowedV false A=true) Γ->
  forall (I J:Set)(e:env I) n (f:J->I) w α β γ,well_formed e->bindings e n f w Γ γ->
  reflects_terms (C B e)(logicalC B (diagonal e)) n f w (fun j=>subst_cm(α j)(β j)(γ j)m)).
Proof.
 split;intros Γ t T typed pure allowed I J e n f w α β γ W G;
 [eapply (proj1 source_identity_at)|eapply (proj2 source_identity_at)];
 try eassumption;
 exact (logical_bindings value_relation comp_relation (fun I=>@equality_stable vl I)
          (fun I=>@equality_relative I) e n f w Γ γ W allowed G).
Qed.
Theorem local_source_identity:
 (forall Γ v A, PL ∣ [] ∣ Γ ⊢v v:A->Forall(fun A=>plV A=true) Γ->Forall(fun A=>allowedV false A=true) Γ->
  forall (I J:Set)(e:env I) n (f:J->I) w α β γ,well_formed e->bindings e n f w Γ γ->
  reflects_terms (V A e)(localV A (diagonal e)) n f w (fun j=>subst_vl(α j)(β j)(γ j)v)) /\
 (forall Γ m B, PL ∣ [] ∣ Γ ⊢c m:B->Forall(fun A=>plV A=true) Γ->Forall(fun A=>allowedV false A=true) Γ->
  forall (I J:Set)(e:env I) n (f:J->I) w α β γ,well_formed e->bindings e n f w Γ γ->
  reflects_terms (C B e)(localC B (diagonal e)) n f w (fun j=>subst_cm(α j)(β j)(γ j)m)).
Proof.
 split;intros Γ m B T Pure Types I J e n f w α β γ W G;
 pose proof(logical_bindings local_values local_computations
 (fun I P S=>conj(equality_stable P S)(equality_fiberwise P S))
 (fun I P S=>conj(equality_relative P S)(equality_fiberwise P (proj1 S))) e n f w Γ γ W Types G) as Sub.
 - apply reflect_self;[apply(proj1 type_spans),W|apply(proj1 local_stability B (proj1 pure_types_of_PL _ _ _ _ T Pure) I (diagonal e)(diagonal_well_formed e W))|].
   exact(proj1 local_PL_fundamental [] Γ m B T eq_refl Pure I J (diagonal e) n f w α β γ α β γ (local_diagonal e W) Sub).
 - apply reflect_self;[apply(proj2 type_spans),W|apply(proj2 local_stability B (proj2 pure_types_of_PL _ _ _ _ T Pure) I (diagonal e)(diagonal_well_formed e W))|].
   exact(proj2 local_PL_fundamental [] Γ m B T eq_refl Pure I J (diagonal e) n f w α β γ α β γ (local_diagonal e W) Sub).
Qed.
Print Assumptions source_identity.
Print Assumptions local_source_identity.
