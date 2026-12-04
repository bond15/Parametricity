(* Two operations of the test model: typed control and a binary choice
   determined by the remaining input bits. The source calculus supplies
   neither operation as a program constant. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam.codexClean.ScriptReplay Require Import ControlTyped Soundness.
From Revive.FreshParam Require Import Derived PLRules.
Import ListNotations.

Definition chooseTy := TU (TAllC (TArr (TU (var_cty 0)) (TArr (TU (var_cty 0)) (var_cty 0)))).
Definition chooser := ULam (ULam (UChoose (UForce (var_uv 1)) (UForce (var_uv 0)))).
Definition choice := UThunk chooser.

Lemma observed_choice k l r s o :
  outcome (plug k (UApp (UApp chooser (UThunk l)) (UThunk r))) (s,o) <->
  outcome (plug k (select s l r)) (advance s,o).
Proof.
  unfold chooser. rewrite (pure_prefix _ _ (plug_step k _ _ (US_App _ _ _ (US_Beta _ _)))).
  cbn [usubst1 subst_uc subst_uv up_uv_uv]. rewrite (pure_prefix _ _ (plug_step k _ _ (US_Beta _ _))).
  cbn [usubst1 subst_uc subst_uv up_uv_uv]. unfold usubst1. cbn.
  rewrite renSubst_uc, (idSubst_uc _ (fun n => eq_refl)). change (observes s (plug k (UChoose (UForce (UThunk l)) (UForce (UThunk r)))) o <-> observes (advance s) (plug k (select s l r)) o).
  rewrite (choose_prefix _ _ _ (choice_at s k _ _ (choose_head _ _ _ _))).
  unfold select. destruct (hd false s); apply (pure_prefix _ _ (plug_step k _ _ (US_Force _)) (advance s,o)).
Qed.

Lemma choose_in_domain (P : CPER) l r : P l l -> P r r ->
  P (UApp (UApp chooser (UThunk l)) (UThunk r)) (UApp (UApp chooser (UThunk l)) (UThunk r)).
Proof.
  intros L R. apply cper_closed. intros k k' K [s o] O.
  rewrite !observed_choice. apply (K (select s l r) (select s l r) ltac:(unfold select; destruct (hd false s); assumption) (advance s,o) O).
Qed.

Lemma choice_typed η : vdom (Model.tPV (semV chooseTy) η) choice.
Proof.
  exists chooser,chooser. split; [reflexivity|]. split; [reflexivity|].
  intros P Q R HR HC l l' L L' (m & m' & -> & -> & M) r r' D D' (n & n' & -> & -> & N).
  destruct L as (x & x' & E & F & L). injection E as <-. injection F as <-.
  destruct L' as (x & x' & E & F & L'). injection E as <-. injection F as <-.
  destruct D as (x & x' & E & F & D). injection E as <-. injection F as <-.
  destruct D' as (x & x' & E & F & D'). injection E as <-. injection F as <-.
  apply HC; [apply choose_in_domain; assumption|apply choose_in_domain; assumption|].
  intros k k' [_ [_ K]] [s o] O. rewrite !observed_choice.
  apply (K (select s m n) (select s m' n') ltac:(unfold select; destruct (hd false s); assumption) (advance s,o) O).
Qed.

Definition pick i A l r := App (App (TAppC (Force (var_vl i)) A) (VThunk l)) (VThunk r).

Definition blank : nat -> uv := fun _ => UTru.
Definition effects := scons control (scons choice blank).
Lemma effects_typed η : GrelP η [controlTy; chooseTy] effects effects.
Proof.
  apply GrelP_cons; [apply GrelP_cons; [intros [|i] A E; discriminate|apply choice_typed]|apply control_typed].
Qed.
Lemma subst_escape σ k : subst_uv σ (escape k) = escape (map (subst_uv σ) k).
Proof.
  unfold escape. cbn. f_equal; f_equal; f_equal. rewrite subst_plug, !map_map.
  f_equal. apply map_ext. intros v. unfold funcomp. rewrite renSubst_uv, substRen_uv. apply ext_uv. intros i. reflexivity.
Qed.
Definition call f x := UApp (UForce f) x.
Definition call2 f x k := UApp (call f x) k.
