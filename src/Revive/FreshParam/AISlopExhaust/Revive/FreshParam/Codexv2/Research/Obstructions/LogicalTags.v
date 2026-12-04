(* Logical quantification over fresh cases and the source type-elimination rule. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic Safety.
Import ListNotations.
Open Scope prop_scope.

Definition bool_atom := app2 (var_ltm 0) VTru VTru.

Lemma source_eliminates_vacuous_type :
  [] ⨾ [] ⨾ [] ⊩
  (PAllL (Rel TBool TBool) (PImp (PAllTV bool_atom) bool_atom)).
Proof.
  apply D_AllLI, D_ImpI.
  apply (D_AllTVE _ _ _ bool_atom TBool); [apply D_Hyp; left; reflexivity|reflexivity].
Qed.

Lemma no_initial_case A :
  ~ exists v, FPL ∣ [] ∣ [] ⊢v v : TCase A.
Proof.
  intros (v & typed).
  destruct (canon_case _ _ _ _ typed) as (i & ->).
  inversion typed; subst. destruct i; discriminate.
Qed.

(* A world is a native heap of allocated name types. Kripke predicates
   grow along heap extensions. No source term can observe the length of
   a heap. Logical relation variables may range over all such predicates
   in the model under consideration. *)
Definition future (S T : list vty) := exists suffix, T = S ++ suffix.
Definition growing (Q : list vty -> Prop) :=
  forall S T, future S T -> Q S -> Q T.
Definition has_name (S : list vty) := S <> [].

Lemma future_id S : future S S.
Proof. exists []; now rewrite app_nil_r. Qed.

Lemma has_name_grows : growing has_name.
Proof.
  intros S T [suffix ->] HS. destruct S; [contradiction|discriminate].
Qed.

(* Atoms ignore their two Boolean arguments. The universally bound unary
   predicate in the paper's translated type quantifier may also be ignored
   by the body. Cases at a world range over native closed values. *)
Definition tagged_all (Q : list vty -> Prop) S :=
  forall T, future S T ->
  forall (A : vty) (P : vl -> Prop) k,
  FPL ∣ T ∣ [] ⊢v k : TCase A -> Q T.

Lemma tagged_inhabitation S : tagged_all has_name S.
Proof.
  intros T _ A _ k typed ->. exact (no_initial_case A (ex_intro _ k typed)).
Qed.

Theorem tagged_elimination_fails :
  exists Q, growing Q /\ tagged_all Q [] /\ ~ Q [].
Proof. exists has_name. repeat split; [apply has_name_grows|apply tagged_inhabitation|intros H; apply H; reflexivity]. Qed.

Definition ordinary_all (Q : list vty -> Prop) S :=
  forall T, future S T -> forall (A : vty) (P : vl -> Prop), Q T.

Lemma untagged_elimination Q S : ordinary_all Q S -> Q S.
Proof. intros H; exact (H S (future_id S) TBool (fun _ => True)). Qed.

Print Assumptions source_eliminates_vacuous_type.
Print Assumptions tagged_elimination_fails.

(* For a logical body Q(A,P,T) independent of the *identity* of the
   extra key, the hidden guard has an exact characterization. *)
Definition has_case A T := exists k, FPL ∣ T ∣ [] ⊢v k : TCase A.
Definition qfamily := vty -> (vl -> Prop) -> list vty -> Prop.

Definition tagged (Q : qfamily) S :=
  forall T, future S T -> forall A P k,
  FPL ∣ T ∣ [] ⊢v k : TCase A -> Q A P T.
Definition untagged (Q : qfamily) S :=
  forall T, future S T -> forall A P, Q A P T.

Lemma tagged_means_guarded (Q : qfamily) S :
  tagged Q S <->
  forall T, future S T -> forall A P, has_case A T -> Q A P T.
Proof.
  split.
  - intros H T ST A P [k Hk]. exact (H T ST A P k Hk).
  - intros H T ST A P k Hk. exact (H T ST A P (ex_intro _ k Hk)).
Qed.

Definition reflects_fresh (Q : qfamily) :=
  forall A P T, Q A P (T ++ [A]) -> Q A P T.

Lemma allocated_case T A : has_case A (T ++ [A]).
Proof.
  exists (VName (length T)). apply T_Name; [reflexivity|].
  rewrite nth_error_app2 by lia. replace (length T - length T) with 0 by lia.
  reflexivity.
Qed.

Theorem translated_binder_descent (Q : qfamily) :
  reflects_fresh Q -> forall S, tagged Q S <-> untagged Q S.
Proof.
  intros H S. split.
  - intros Hq T [suffix ->] A P. apply H.
    apply (proj1 (tagged_means_guarded Q S) Hq ((S ++ suffix) ++ [A])).
    + exists (suffix ++ [A]). now rewrite app_assoc.
    + apply allocated_case.
  - intros Hq T ST A P k _. exact (Hq T ST A P).
Qed.

