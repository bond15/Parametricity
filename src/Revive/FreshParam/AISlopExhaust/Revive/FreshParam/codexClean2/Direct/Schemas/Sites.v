(* Runtime substitution may change a payload annotation. The wrapper chosen
   at that site must still be the one stored in the live physical key.
   A closed PL payload is one sufficient instance of this condition. *)
From Stdlib Require Import List Bool.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.codexClean2.Target Require Export Encoding AllocationTypes.
Import ListNotations.
Scheme shape_v_ind := Induction for vl Sort Prop with shape_c_ind := Induction for cm Sort Prop.
Combined Scheme shape_ind from shape_v_ind,shape_c_ind.

Definition closed := closed_PL_type.
Lemma closed_ren A : closed A -> forall a b, ren_vty a b A = A.
Proof. intros [_ immutable] a b;rewrite rinstInst'_vty;apply immutable. Qed.

Section policy.
Context {X : Type} (select : vty -> X).
Definition invariant A := forall a b, select (subst_vty a b A) = select A.
Definition safeV v := Forall invariant (sitesV v).
Definition safeC m := Forall invariant (sitesC m).

Lemma closed_invariant A : closed A -> invariant A.
Proof. intros [_ immutable] a b;rewrite immutable;reflexivity. Qed.
Lemma invariant_ren A : invariant A -> forall a b, select (ren_vty a b A) = select A.
Proof. intros H a b;rewrite rinstInst'_vty;apply H. Qed.
Lemma invariant_sub A : invariant A -> forall a b, invariant (subst_vty a b A).
Proof. intros H a b σ τ;rewrite substSubst_vty,!H;reflexivity. Qed.
Lemma ren_invariant A : invariant A -> forall a b, invariant (ren_vty a b A).
Proof. intros H a b;rewrite rinstInst'_vty;apply invariant_sub,H. Qed.
Local Ltac split_sites :=
  unfold safeV,safeC in *;cbn [sitesV sitesC] in *;
  repeat rewrite Forall_app in *;repeat match goal with H:_ /\ _ |- _ =>destruct H end;
  repeat match goal with H:Forall _ (_ :: _) |- _=>inversion H;subst;clear H end.
Lemma rename_safe :
 (forall v a b g,safeV v -> safeV (ren_vl a b g v)) /\
 (forall m a b g,safeC m -> safeC (ren_cm a b g m)).
Proof.
 apply shape_ind;intros;cbn [ren_vl ren_cm];split_sites.
 all:repeat first [assumption|split|constructor|apply ren_invariant|solve[eauto]].
Qed.
Lemma under_value g : (forall i,safeV (g i)) -> forall i,safeV (up_vl_vl g i).
Proof. intros H [|i];[constructor|apply(proj1 rename_safe),H]. Qed.
Lemma under_V g : (forall i,safeV(g i)) -> forall i,safeV(up_vty_vl g i).
Proof. intros H i;apply(proj1 rename_safe),H. Qed.
Lemma under_C g : (forall i,safeV(g i)) -> forall i,safeV(up_cty_vl g i).
Proof. intros H i;apply(proj1 rename_safe),H. Qed.
Lemma substitute_safe :
 (forall v,safeV v->forall a b g,(forall i,safeV(g i))->safeV(subst_vl a b g v)) /\
 (forall m,safeC m->forall a b g,(forall i,safeV(g i))->safeC(subst_cm a b g m)).
Proof.
 apply shape_ind;intros;cbn [subst_vl subst_cm];split_sites.
 all:repeat first [assumption|split|constructor|apply invariant_sub|apply under_value|apply under_V|apply under_C|
   match goal with H:_ -> forall _ _ _,_ -> Forall invariant(sitesC(subst_cm _ _ _ ?m))
     |-Forall invariant(sitesC(subst_cm _ _ _ ?m))=>apply H end|
   match goal with H:_ -> forall _ _ _,_ -> Forall invariant(sitesV(subst_vl _ _ _ ?v))
     |-Forall invariant(sitesV(subst_vl _ _ _ ?v))=>apply H end|solve[eauto]].
Qed.
Lemma substitute_one v m : safeV v -> safeC m -> safeC(vsubst1 m v).
Proof. intros V C;apply(proj2 substitute_safe);[exact C|intros [|i];[exact V|constructor]]. Qed.
Lemma substitute_two v w m : safeV v -> safeV w -> safeC m -> safeC(vsubst2 m v w).
Proof. intros V W C;apply(proj2 substitute_safe);[exact C|intros [|[|i]];[exact W|exact V|constructor]]. Qed.
Lemma step_safe L m J p : step L m J p -> safeC m -> safeC p.
Proof.
 induction 1;unfold safeV,safeC,vsubst1 in *;cbn in *;repeat rewrite Forall_app in *;intros;
 repeat match goal with H:_ /\ _ |- _=>destruct H end;
 try solve [firstorder|apply substitute_one;auto|apply substitute_two;auto|apply H;auto].
 all:try solve [apply(proj2 substitute_safe);[assumption|intros [|i];constructor]].
 all:try solve [inversion H;subst;apply(proj2 substitute_safe);[assumption|intros [|i];constructor]].
 all:try solve [apply(proj2 substitute_safe);[assumption|intros [|i];[assumption|constructor]]].
Qed.
End policy.
