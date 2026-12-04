From Stdlib Require Import List PeanoNat Lia Bool.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Logic.Worlds Require Import Testing Staging.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codexv2.Research.Target Require Import Admissible Eliminator.
Import ListNotations.

Definition away i (g h:nat -> vl) := forall j, j<>i -> g j=h j.
Lemma away_vl i g h : away i g h -> away (S i) (up_vl_vl g) (up_vl_vl h).
Proof. intros H [|j] D; [reflexivity|]. cbn. unfold funcomp; rewrite H;[reflexivity|lia]. Qed.
Lemma away_vty i g h : away i g h -> away i (up_vty_vl g) (up_vty_vl h).
Proof. intros H j D. unfold up_vty_vl,funcomp;now rewrite H. Qed.
Lemma away_cty i g h : away i g h -> away i (up_cty_vl g) (up_cty_vl h).
Proof. intros H j D. unfold up_cty_vl,funcomp;now rewrite H. Qed.
Lemma skip_input :
 (forall v i, mentions i v=false -> forall a b g h, away i g h ->
     subst_vl a b g v=subst_vl a b h v) /\
 (forall m i, mentions_in i m=false -> forall a b g h, away i g h ->
     subst_cm a b g m=subst_cm a b h m).
Proof.
 apply atom_ind;cbn;intros; repeat match goal with
 | H: (_ || _)%bool = false |- _ => apply orb_false_iff in H as [? ?]
 end; try solve [f_equal;eauto 8 using away_vl,away_vty,away_cty].
 apply H0. apply Nat.eqb_neq in H;lia.
Qed.
(* Substituting the tested computation changes only the subject of a stack;
   all argument values and type arguments can be fixed first. *)
Lemma represents m : forall i a b g,
 probe true i m=true -> exists k, forall h, away i h g ->
 subst_cm a b h m=execute k (Force (h i)).
Proof.
 induction m; intros i a b g Test; cbn [probe] in Test; try discriminate.
 - destruct v;try discriminate. apply Nat.eqb_eq in Test as ->. exists []; reflexivity.
 - apply andb_true_iff in Test as [H M]. apply negb_true_iff in M; cbn in M.
   destruct (IHm i a b g H) as (k&K). exists (k++[argument (subst_vl a b g v)]).
   intros h E. cbn. rewrite <- execute_concat. cbn. f_equal;[apply K,E|eapply (proj1 skip_input);eauto].
 - destruct (IHm i a b g Test) as (k&K). exists (k++[value_instance (subst_vty a b v)]). intros h E.
   rewrite <-execute_concat;cbn;f_equal;auto.
 - destruct (IHm i a b g Test) as (k&K). exists (k++[comp_instance (subst_cty a b c)]). intros h E.
   rewrite <-execute_concat;cbn;f_equal;auto.
 - destruct m;try discriminate. destruct m;try discriminate. destruct m;try discriminate.
   repeat match type of Test with context [match ?V with var_vl _ => _ | _ => _ end] => destruct V;try discriminate end.
   match type of Test with context [same_type ?A ?B] => destruct (same_type A B) as [<-|];try discriminate end. apply andb_true_iff in Test as [A B].
   apply Nat.eqb_eq in A as ->. apply Nat.eqb_eq in B as ->.
   exists [fresh_instance (subst_vty a b v)]. intros h E. simpl. asimpl. reflexivity.
Qed.
Print Assumptions represents.
