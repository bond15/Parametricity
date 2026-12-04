From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Typing.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Spans.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality.

(* Renaming and substitution use the same induction on types. Under a
   universal the assignments first follow the chosen executions, then
   acquire the new relation. *)
Definition ren_env {I} a b (e d:env I) :=
  (forall i,equivalent (valvar e (a i)) (valvar d i)) /\
  (forall i,equivalent (compvar e (b i)) (compvar d i)).

Lemma ren_env_project {I J:Set} a b (e d:env I) (g:J->I) :
  ren_env a b e d -> ren_env a b (project g e) (project g d).
Proof. intros [P Q];split;intros i n K h w x;[apply P|apply Q]. Qed.
Lemma ren_env_v {I} a b (e d:env I) r :
  ren_env a b e d -> ren_env (up_ren a) b (addV r e) (addV r d).
Proof. intros [P Q];split;[intros [|i];[red;reflexivity|apply P]|exact Q]. Qed.
Lemma ren_env_c {I} a b (e d:env I) r :
  ren_env a b e d -> ren_env a (up_ren b) (addC r e) (addC r d).
Proof. intros [P Q];split;[exact P|intros [|i];[red;reflexivity|apply Q]]. Qed.

Lemma key_iff {I} (P Q:@family vl I): equivalent P Q -> equivalent (key P) (key Q).
Proof.
 intros H n J f w ks;assert (D:equivalent (along f P) (along f Q)) by (intros k T g v ys;apply H).
 split;intros (a & d & A & X & B);exists a,d;split;[exact A|split|exact A|split];try exact X;
 apply (describes_ext _ _ _ _ _ D);exact B.
Qed.

Ltac type_congruence liftV liftC :=
 apply vty_cty_ind; intros until d;intros M;
 try solve [apply M | red;reflexivity];
 lazymatch goal with
 | H : forall _ _ _ _ _, _ -> equivalent (V (_ _ _ ?a) _) _, H0 : forall _ _ _ _ _, _ -> equivalent (V (_ _ _ ?b) _) _ |- equivalent (V (_ _ _ (TProd ?a ?b)) _) _ =>
   intros n J f w xs;split;intros (lefts & rights & E & Hu & Hv);
   exists lefts,rights;split;[exact E|split|exact E|split];[apply (H _ _ _ _ _ M)|apply (H0 _ _ _ _ _ M)|
     apply (H _ _ _ _ _ M)|apply (H0 _ _ _ _ _ M)];assumption
 | H : forall _ _ _ _ _, _ -> equivalent _ _ |- equivalent (V (?op _ _ (TU _)) _) _ =>
   intros n J f w xs;split;intros (ms & X & B);exists ms;split;try exact X;apply (H _ _ _ _ _ M);assumption
 | H : forall _ _ _ _ _, _ -> equivalent _ _ |- equivalent (V (?op _ _ (TCase _)) _) _ =>
   apply key_iff,(H _ _ _ _ _ M)
 | H : forall _ _ _ _ _, _ -> equivalent (V (_ _ _ ?a) _) _, H0 : forall _ _ _ _ _, _ -> equivalent (C (_ _ _ ?b) _) _ |- equivalent (C (_ _ _ (TArr ?a ?b)) _) _ =>
   intros n J f w ms;split;intros F K g k u A xs X;
   apply (H0 _ _ _ _ _ M),F;[exact A|apply (H _ _ _ _ _ M);exact X|exact A|apply (H _ _ _ _ _ M);exact X]
 | H : forall _ _ _ _ _, _ -> equivalent _ _ |- equivalent (C (?op _ _ (TAllV _)) _) _ =>
   intros n J f w ms;split;intros F K g k u A As r R S;
   apply (H _ _ _ _ _ (liftV _ _ _ _ _ _ (compose f g) r M));
   exact (F K g k u A As r R S)
 | H : forall _ _ _ _ _, _ -> equivalent _ _ |- equivalent (C (?op _ _ (TAllC _)) _) _ =>
   intros n J f w ms;split;intros F K g k u A As r R S;
   apply (H _ _ _ _ _ (liftC _ _ _ _ _ _ (compose f g) r M));
   exact (F K g k u A As r R S)
 end.

Lemma rename_under_v {I J:Set} a b (e d:env I) (g:J->I) r :
 ren_env a b e d -> ren_env (up_ren a) b (addV r (project g e)) (addV r (project g d)).
Proof. intros H;apply ren_env_v,ren_env_project,H. Qed.
Lemma rename_under_c {I J:Set} a b (e d:env I) (g:J->I) r :
 ren_env a b e d -> ren_env a (up_ren b) (addC r (project g e)) (addC r (project g d)).
Proof. intros H;apply ren_env_c,ren_env_project,H. Qed.
Theorem ren_types :
 (forall A a b I (e d:env I), ren_env a b e d -> equivalent (V (ren_vty a b A) e) (V A d)) /\
 (forall B a b I (e d:env I), ren_env a b e d -> equivalent (C (ren_cty a b B) e) (C B d)).
Proof. type_congruence constr:(@rename_under_v) constr:(@rename_under_c). Qed.

Definition sub_env {I} a b (e d:env I) :=
  (forall i,equivalent (V (a i) e) (valvar d i)) /\
  (forall i,equivalent (C (b i) e) (compvar d i)).
Lemma tracks_reflexive (I J:Set) (e:env I) (g:J->I) : tracks g (project g e) e.
Proof. split;intros i n K h w x;reflexivity. Qed.
Lemma sub_env_project {I J:Set} a b (e d:env I) (g:J->I) :
 sub_env a b e d -> sub_env a b (project g e) (project g d).
Proof.
 intros [P Q];split;intros i n K h w x.
 - rewrite (proj1 type_project (a i) I J g _ e (tracks_reflexive _ _ _ _) n K h w x). apply P.
 - rewrite (proj2 type_project (b i) I J g _ e (tracks_reflexive _ _ _ _) n K h w x). apply Q.
Qed.
Lemma drop_v I (e:env I) r : ren_env shift id (addV r e) e.
Proof. split;intros i;red;reflexivity. Qed.
Lemma drop_c I (e:env I) r : ren_env id shift (addC r e) e.
Proof. split;intros i;red;reflexivity. Qed.
Lemma sub_env_v {I} a b (e d:env I) r :
 sub_env a b e d -> sub_env (up_vty_vty a) (up_vty_cty b) (addV r e) (addV r d).
Proof.
 intros [P Q];split;[intros [|i] n J f w x;[reflexivity|]|intros i n J f w x].
 - change (V (ren_vty shift id (a i)) (addV r e) n J f w x <-> valvar d i n J f w x).
   rewrite (proj1 ren_types _ _ _ _ _ _ (drop_v _ e r) n J f w x). apply P.
 - unfold up_vty_cty,funcomp. rewrite (proj2 ren_types _ _ _ _ _ _ (drop_v _ e r) n J f w x). apply Q.
Qed.
Lemma sub_env_c {I} a b (e d:env I) r :
 sub_env a b e d -> sub_env (up_cty_vty a) (up_cty_cty b) (addC r e) (addC r d).
Proof.
 intros [P Q];split;[intros i n J f w x|intros [|i] n J f w x;[reflexivity|]].
 - unfold up_cty_vty,funcomp. rewrite (proj1 ren_types _ _ _ _ _ _ (drop_c _ e r) n J f w x). apply P.
 - change (C (ren_cty id shift (b i)) (addC r e) n J f w x <-> compvar d i n J f w x).
   rewrite (proj2 ren_types _ _ _ _ _ _ (drop_c _ e r) n J f w x). apply Q.
Qed.
Lemma substitute_under_v {I J:Set} a b (e d:env I) (g:J->I) r :
 sub_env a b e d -> sub_env (up_vty_vty a) (up_vty_cty b) (addV r (project g e)) (addV r (project g d)).
Proof. intros H;apply sub_env_v,sub_env_project,H. Qed.
Lemma substitute_under_c {I J:Set} a b (e d:env I) (g:J->I) r :
 sub_env a b e d -> sub_env (up_cty_vty a) (up_cty_cty b) (addC r (project g e)) (addC r (project g d)).
Proof. intros H;apply sub_env_c,sub_env_project,H. Qed.
Theorem subst_types :
 (forall A a b I (e d:env I), sub_env a b e d -> equivalent (V (subst_vty a b A) e) (V A d)) /\
 (forall B a b I (e d:env I), sub_env a b e d -> equivalent (C (subst_cty a b B) e) (C B d)).
Proof. type_congruence constr:(@substitute_under_v) constr:(@substitute_under_c). Qed.
Lemma value_inst B A I (e:env I) : equivalent (C (vinst B A) e) (C B (addV (V A e) e)).
Proof. apply (proj2 subst_types). split;[intros [|i]|intros i];red;reflexivity. Qed.
Lemma comp_inst B A I (e:env I) : equivalent (C (cinst B A) e) (C B (addC (C A e) e)).
Proof. apply (proj2 subst_types). split;[intros i|intros [|i]];red;reflexivity. Qed.
