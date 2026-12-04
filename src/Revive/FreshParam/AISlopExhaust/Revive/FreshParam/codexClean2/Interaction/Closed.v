(* Saved computations only mention values from their creator. Closing that
   environment once suffices for every later substitution under a binder. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam.codexClean2.Interaction Require Export Methods.
From Revive.FreshParam.codexClean2.Target Require Import Encoding.
Import ListNotations.

Definition closed_env (ρ : nat -> uv) := forall i, closedV (ρ i).

Lemma closed_value_at ρ v : closed_env ρ -> closedV (value_at ρ v).
Proof. intros H σ. unfold value_at. rewrite substSubst_uv. apply ext_uv; intro i; apply H. Qed.
Lemma closed_code ρ m : closed_env ρ -> closedC (code ρ m).
Proof. intros H σ. unfold code. rewrite substSubst_uc. apply ext_uc; intro i; apply H. Qed.
Lemma cons_closed v ρ : closedV v -> closed_env ρ -> closed_env (scons v ρ).
Proof. intros V R [|i]; [exact V|apply R]. Qed.

Lemma close_label n : closedV (label n).
Proof. intro σ. unfold label, emit, Machine.request. cbn [subst_uv subst_uc]. rewrite !numeral_subst. reflexivity. Qed.
Lemma close_methods : closed_env Model.methods.
Proof. intros [|[|[|[|[|[|i]]]]]] σ; reflexivity. Qed.
Lemma close_actual : closedV actual.
Proof. apply (closed_value_at _ _ close_methods). Qed.

Lemma close_escape k : Forall closedV k -> closedV (escape k).
Proof.
  intros K σ. unfold escape, abandon, Machine.request. cbn [subst_uv subst_uc].
  rewrite subst_plug. f_equal; f_equal; f_equal; f_equal; f_equal; f_equal.
  rewrite map_map. induction K; cbn; [reflexivity|]. f_equal; [|exact IHK].
  unfold funcomp. rewrite (closed_ren _ H), H; reflexivity.
Qed.

Lemma close_frame birth k caller : Forall closedV k -> closedV caller ->
  closed_env (frame birth k caller).
Proof.
  intros K C. unfold frame. apply cons_closed; [apply close_label|]. apply cons_closed; [apply close_escape, K|]. apply cons_closed; assumption || apply close_methods.
Qed.

Lemma close_dict birth k caller p out saved : Forall closedV k -> closedV caller ->
  closedV out -> closedV saved -> closedV (dict (frame birth k caller) p out saved).
Proof.
  intros K C O S σ. pose proof (close_frame birth k caller K C) as F.
  assert (A : closed_env (installed (frame birth k caller) p out saved)).
  { unfold installed. apply cons_closed; [exact S|]. apply cons_closed; [exact O|]. apply cons_closed; [apply close_label|]. apply cons_closed; [|exact F].
    intro r. unfold loop; cbn [subst_uv]. f_equal; apply closed_code, F. }
  unfold dict, sender, receiver. cbn [subst_uv]. f_equal; apply closed_value_at, A.
Qed.

Lemma close_blank_out : closedV blank_out. Proof. intro; reflexivity. Qed.
Lemma close_blank_in : closedV blank_in. Proof. intro; reflexivity. Qed.
Lemma close_represent x : closedV x -> closedV (represent x).
Proof.
  intros X σ. unfold represent, Machine.call; cbn [subst_uv subst_uc].
  rewrite (closed_ren _ X), X; reflexivity.
Qed.
Lemma close_take_after k yes : Forall closedV k -> closedV yes -> closedV (take_after k yes).
Proof.
  intros K Y σ. pose proof (close_escape k K) as E.
  unfold take_after, Machine.call; cbn [subst_uv subst_uc].
  rewrite (closed_ren _ E), (closed_ren _ Y), E, Y; reflexivity.
Qed.
