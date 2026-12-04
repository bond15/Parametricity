(* A derivation is used once, at its original PL interface. Once the source
   terms are related, a single induction on the native client carries the
   relation to an experiment at Obs. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic CtxEquiv Erase.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean Require Import ObservationTests Inclusion.
From Revive.FreshParam.codexClean2.Interaction Require Import Model Protocol.
From Revive.FreshParam.codexClean2.Target Require Export Compatibility.
Import ListNotations PL NativeClients.

Local Lemma common_reduct m n p : m ⤳* p -> n ⤳* p -> obsEq m n.
Proof.
  intros left right. eapply obsEq_trans; [exact (obsEq_steps [] _ _ left)|].
  apply obsEq_sym; exact (obsEq_steps [] _ _ right).
Qed.

Lemma empty_test : perp (Lift obs_rel) [] [].
Proof.
  intros m n [divergent | [errors | values]].
  - destruct divergent as [left right]. apply obsEq_traces; intros tape answer _.
    split; intro run; exfalso.
    + exact (diverges_silently tape m answer left run).
    + exact (diverges_silently tape n answer right run).
  - destruct errors as [[left _] [right _]]. eapply common_reduct; eassumption.
  - destruct values as (t & u & [left _] & [right _] & _ & _ & b & -> & -> & _).
    eapply common_reduct; eassumption.
Qed.

Definition answer_code o :=
  match o with yes => UHalt UTru | no => UHalt UFls | error => UErr end.
Lemma code_observable o : obs (answer_code o).
Proof. destruct o; unfold obs, answer_code; auto. Qed.

Lemma ground_observation p q : rawC [] p q TObs -> obsEq p q.
Proof.
  intro R;specialize (R (diag fixed_env) var_uv var_uv
    (wf_diag _) ltac:(intros [|i] T H; discriminate)).
  rewrite !instId'_uc in R. exact (R [] [] empty_test).
Qed.

(* The semantic interface for a dictionary implementation. A native
   program chooses an allocator from its payload annotation. The client
   proof only needs its type at the allocation sites the context uses. *)
Record interpretation (allowed : vty -> Prop) := Interpretation {
  carrier : vty;
  allocation : vty -> uv;
  runtime_names : nat -> uv;
  carrier_under_value : upV carrier = carrier;
  carrier_under_computation : upC carrier = carrier;
  supplies : forall G A, allowed A ->
    rawC G (UForce (allocation A)) (UForce (allocation A)) (FTy (dictionary carrier (hV carrier A)))
}.
Arguments Interpretation {_}.
Arguments allocation {_}.
Arguments runtime_names {_}.
Definition compiled {allowed} (I : interpretation allowed) :=
  indexed_computation (allocation I) (runtime_names I).

Section transfer.
Context {allowed} (I : interpretation allowed).
Context {S : Type} (P : protocol S) (initial : S).

Theorem source_eq_respects_protocol Γ B m n :
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  Γ ⊢PLc m : B -> Γ ⊢PLc n : B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B m n ->
  forall K, ctx_typed FPL K Γ B -> Forall allowed (context_sites K) -> forall o,
    Protocol.runs P initial (compiled I (cplug K m)) (answer_code o) <->
    Protocol.runs P initial (compiled I (cplug K n)) (answer_code o).
Proof.
  intros G T M N D K typed sites o. destruct I as [W allocator names WV WC gen].
  pose proof (clients_respect_equations allocator allowed names W WV WC gen
    _ _ _ _ G T M N D K typed sites) as related.
  exact (ground_observation _ _ related (Experiment S P initial (exist _ _ (code_observable o)))).
Qed.

(* Adequacy is about individual closed programs. The equation and the
   context are used only after an implementation has established it. *)
Definition adequate := forall m o, [] ∣ [] ⊢FPLc m : TObs -> Forall allowed (sitesC m) ->
  (Replay.reaches [] m o <-> Protocol.runs P initial (compiled I m) (answer_code o)).

Theorem transfer_context : adequate -> forall Γ B m n,
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  Γ ⊢PLc m : B -> Γ ⊢PLc n : B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B m n ->
  forall K, ctx_typed FPL K Γ B -> Forall allowed (context_sites K) ->
    same_outcome (cplug K m) (cplug K n).
Proof.
  intros observes Γ B m n G T M N D K typed sites.
  pose proof (proj1 (plug_typed _ _ _ _ (proj2 embed_typed _ _ _ _ M)) K [] TObs typed) as KM.
  pose proof (proj1 (plug_typed _ _ _ _ (proj2 embed_typed _ _ _ _ N)) K [] TObs typed) as KN.
  apply (observations_determine_outcome _ _ KM KN); intro o.
  rewrite (observes _ o KM), (observes _ o KN).
  - exact (source_eq_respects_protocol _ _ _ _ G T M N D K typed sites o).
  - now rewrite (source_filling_sites _ _ _ _ N).
  - now rewrite (source_filling_sites _ _ _ _ M).
Qed.
End transfer.
