(* Interpretation commutes with substitutions on both types of variables.
   This property is independent of the relation sorts used by polymorphism. *)
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import Syntax Typing.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Families Reindex Endpoint.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality Substitution PredicateSpans RelativePredicates RelativeUniversals DynamicPredicates LogicalTypes.

Definition rename_assignment {I:Set} a b (e d:assignment I) :=
 ren_env a b (left_env e)(left_env d) /\ ren_env a b (right_env e)(right_env d) /\
 (forall i,pred_equivalent (value_pred e (a i))(value_pred d i)) /\
 (forall i,pred_equivalent (comp_pred e (b i))(comp_pred d i)).
Lemma rename_value_body {I J:Set} a b (e d:assignment I)(g:J->I) r s V:
 rename_assignment a b e d -> rename_assignment (up_ren a) b
 (add_value r s V (project_assignment g e))(add_value r s V (project_assignment g d)).
Proof.
 intros [L [R [Xs Ys]]];split;[apply rename_under_v,L|];split;[apply rename_under_v,R|];split;
 [intros [|i];[intros k K h w x y;reflexivity|intros k K h w x y;apply Xs]|intros i k K h w x y;apply Ys].
Qed.
Lemma rename_comp_body {I J:Set} a b (e d:assignment I)(g:J->I) r s V:
 rename_assignment a b e d -> rename_assignment a (up_ren b)
 (add_comp r s V (project_assignment g e))(add_comp r s V (project_assignment g d)).
Proof.
 intros [L [R [Xs Ys]]];split;[apply rename_under_c,L|];split;[apply rename_under_c,R|];split;
 [intros i k K h w x y;apply Xs|intros [|i];[intros k K h w x y;reflexivity|intros k K h w x y;apply Ys]].
Qed.
Lemma drop_value_assignment {I:Set}(e:assignment I) r s V:rename_assignment shift id (add_value r s V e) e.
Proof. split;[apply drop_v|];split;[apply drop_v|];split;intros i n J f w x y;reflexivity. Qed.
Lemma drop_comp_assignment {I:Set}(e:assignment I) r s V:rename_assignment id shift (add_comp r s V e) e.
Proof. split;[apply drop_c|];split;[apply drop_c|];split;intros i n J f w x y;reflexivity. Qed.
Section substitution.
Variable packets:dynamic_predicates.
Context (rv:relation_sort vl)(rc:relation_sort cm).
Local Abbreviation LV:=(generalV packets rv rc).
Local Abbreviation LC:=(generalC packets rv rc).
Ltac logical_congruence native underV underC :=
 apply vty_cty_ind;
 [ intros i a b I e d [_ [_ [X _]]];apply X
 | intros a b I e d T n J f w x y;reflexivity
 | intros A HA B HB a b I e d T n J f w x y;split;intros [L R];split;
    [apply(HA _ _ _ _ _ T),L|apply(HB _ _ _ _ _ T),R|apply(HA _ _ _ _ _ T),L|apply(HB _ _ _ _ _ T),R]
 | intros B HB a b I e d T n J f w x y;apply(HB _ _ _ _ _ T)
 | intros A HA a b I e d T;apply(key_reindex packets I I identifier);[apply(proj1 native A _ _ _ _ _ (proj1 T))|apply(proj1 native A _ _ _ _ _ (proj1(proj2 T)))|apply(HA _ _ _ _ _ T)]
 | intros a b I e d T n J f w x y;reflexivity
 | intros i a b I e d [_ [_ [_ T]]];apply T
 | intros a b I e d T n J f w x y;reflexivity
 | intros A HA B HB a b I e d T n J f w m p;
   pose proof(proj1 native A _ _ _ _ _ (proj1 T)) as L;pose proof(proj1 native A _ _ _ _ _ (proj1(proj2 T))) as R;
   split;intros H K g k u F x y X Y U;
   apply(HB _ _ _ _ _ T);apply(H K g k u F x y);[apply L,X|apply R,Y|apply(HA _ _ _ _ _ T),U|apply L,X|apply R,Y|apply(HA _ _ _ _ _ T),U]
 | intros B HB a b I e d T n J f w m p;split;intros H K g k u F A A' r s D Sr Ss SD;
   apply(HB _ _ _ _ _ (underV _ _ _ _ _ _ (compose f g) r s D T));apply(H K g k u F A A' r s D Sr Ss SD)
 | intros B HB a b I e d T n J f w m p;split;intros H K g k u F A A' r s D Sr Ss SD;
   apply(HB _ _ _ _ _ (underC _ _ _ _ _ _ (compose f g) r s D T));apply(H K g k u F A A' r s D Sr Ss SD) ].
Theorem general_rename:
 (forall A a b I (e d:assignment I),rename_assignment a b e d->pred_equivalent(LV(ren_vty a b A)e)(LV A d)) /\
 (forall B a b I (e d:assignment I),rename_assignment a b e d->pred_equivalent(LC(ren_cty a b B)e)(LC B d)).
Proof. logical_congruence ren_types constr:(@rename_value_body) constr:(@rename_comp_body). Qed.

Definition substitute_assignment {I:Set} a b (e d:assignment I) :=
 sub_env a b (left_env e)(left_env d) /\ sub_env a b (right_env e)(right_env d) /\
 (forall i,pred_equivalent (LV(a i)e)(value_pred d i)) /\
 (forall i,pred_equivalent (LC(b i)e)(comp_pred d i)).
Lemma actual_projection {I J:Set}(e:assignment I)(g:J->I):assignment_tracks g (project_assignment g e) e.
Proof. split;[apply tracks_reflexive|];split;[apply tracks_reflexive|];split;intros i n K f w x y;reflexivity. Qed.
Lemma project_substitution {I J:Set} a b (e d:assignment I)(g:J->I):substitute_assignment a b e d->
 substitute_assignment a b (project_assignment g e)(project_assignment g d).
Proof.
 intros [L [R [Xs Ys]]];split;[apply sub_env_project,L|];split;[apply sub_env_project,R|];split;intros i n K f w x y.
 - rewrite(proj1(general_project packets rv rc)(a i) I J g _ e (actual_projection e g) n K f w x y);apply(Xs i).
 - rewrite(proj2(general_project packets rv rc)(b i) I J g _ e (actual_projection e g) n K f w x y);apply(Ys i).
Qed.
Lemma subst_value_body {I J:Set} a b (e d:assignment I)(g:J->I) r s V:
 substitute_assignment a b e d -> substitute_assignment (up_vty_vty a)(up_vty_cty b)
 (add_value r s V (project_assignment g e))(add_value r s V (project_assignment g d)).
Proof.
 intro T;pose proof(project_substitution a b e d g T) as [L [R [Xs Ys]]];split;[apply sub_env_v,L|];split;[apply sub_env_v,R|];split.
 - intros [|i] n K f w x y;[reflexivity|change (LV(ren_vty shift id (a i)) (add_value r s V (project_assignment g e)) n K f w x y <-> value_pred (project_assignment g d) i n K f w x y)];
   rewrite(proj1 general_rename _ _ _ _ _ _ (drop_value_assignment (project_assignment g e) r s V) n K f w x y);apply Xs.
 - intros i n K f w x y;unfold up_vty_cty,funcomp;rewrite(proj2 general_rename _ _ _ _ _ _ (drop_value_assignment (project_assignment g e) r s V) n K f w x y);apply Ys.
Qed.
Lemma subst_comp_body {I J:Set} a b (e d:assignment I)(g:J->I) r s V:
 substitute_assignment a b e d -> substitute_assignment (up_cty_vty a)(up_cty_cty b)
 (add_comp r s V (project_assignment g e))(add_comp r s V (project_assignment g d)).
Proof.
 intro T;pose proof(project_substitution a b e d g T) as [L [R [Xs Ys]]];split;[apply sub_env_c,L|];split;[apply sub_env_c,R|];split.
 - intros i n K f w x y;unfold up_cty_vty,funcomp;rewrite(proj1 general_rename _ _ _ _ _ _ (drop_comp_assignment (project_assignment g e) r s V) n K f w x y);apply Xs.
 - intros [|i] n K f w x y;[reflexivity|change (LC(ren_cty id shift (b i)) (add_comp r s V (project_assignment g e)) n K f w x y <-> comp_pred (project_assignment g d) i n K f w x y)];
   rewrite(proj2 general_rename _ _ _ _ _ _ (drop_comp_assignment (project_assignment g e) r s V) n K f w x y);apply Ys.
Qed.
Theorem general_substitute:
 (forall A a b I (e d:assignment I),substitute_assignment a b e d->pred_equivalent(LV(subst_vty a b A)e)(LV A d)) /\
 (forall B a b I (e d:assignment I),substitute_assignment a b e d->pred_equivalent(LC(subst_cty a b B)e)(LC B d)).
Proof. logical_congruence subst_types constr:(@subst_value_body) constr:(@subst_comp_body). Qed.
Theorem general_value_instance B A I (e:assignment I):pred_equivalent(LC(vinst B A)e)
 (LC B (add_value (V A (left_env e))(V A (right_env e))(LV A e)e)).
Proof. apply(proj2 general_substitute);split;[split;[intros [|i]|intro i];red;reflexivity|];split;[split;[intros [|i]|intro i];red;reflexivity|];split;[intros [|i]|intro i];red;reflexivity. Qed.
Theorem general_comp_instance B A I (e:assignment I):pred_equivalent(LC(cinst B A)e)
 (LC B (add_comp (C A (left_env e))(C A (right_env e))(LC A e)e)).
Proof. apply(proj2 general_substitute);split;[split;[intro i|intros [|i]];red;reflexivity|];split;[split;[intro i|intros [|i]];red;reflexivity|];split;[intro i|intros [|i]];red;reflexivity. Qed.
End substitution.
Definition logical_rename :=general_rename no_dynamic.
Definition logical_substitute :=general_substitute no_dynamic.
Definition logical_value_instance :=general_value_instance no_dynamic.
Definition logical_comp_instance :=general_comp_instance no_dynamic.
Print Assumptions general_substitute.
