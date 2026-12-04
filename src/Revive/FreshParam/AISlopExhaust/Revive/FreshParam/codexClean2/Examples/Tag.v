(* A client injects true at its fresh key and opens the sum at the same
   key. A public script may carry the payload back to the receiver or carry
   the receiver back to the payload. Both routes return true. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLRules Erase OblTests.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Machine Bidirectional.
From Revive.FreshParam.codexClean2.Rendezvous Require Import Adequacy Journal.
From Revive.FreshParam.codexClean2.Interaction Require Import Packets.
From Revive.FreshParam.codexClean2.Target Require Import Operational.
From Revive.FreshParam.codexClean2.Rendezvous Require Observer.
Import ListNotations.

Definition original := physical 0 0.
Definition replayed := physical 0 1.
Definition opened := RecOSum (var_vl 0) (VInj (var_vl 0) VTru) (Halt (var_vl 0)) (Halt VFls).
Definition site := Creation 0 [] [] TBool opened.
Definition test p := Inspection 0 [TBool] [] p p VTru (Halt (var_vl 0)) (Halt VFls).
Definition client := create_redex site.
Lemma client_typed : [] ∣ [] ⊢FPLc client : TObs.
Proof.
  apply T_New; [reflexivity|]. eapply T_RecOSum with (A:=TBool).
  - reflexivity.
  - apply T_Var; reflexivity.
  - eapply T_Inj with (A:=TBool); [reflexivity|apply T_Var;reflexivity|constructor].
  - apply T_Halt,T_Var; reflexivity.
  - apply T_Halt,T_False.
Qed.

Definition saved_value := [Label.create original;Label.push original replayed;Label.deliver replayed replayed].
Definition saved_reply := [Label.create original;Label.pull original original replayed;Label.take replayed].
(* The decoder can follow a false miss, so the certificate must check it. *)
Definition wrong_answer := [Label.create original;Label.miss original original].

Definition value_tree := Tree.allocate original
  (Tree.save_value original replayed Tree.finish replayed Tree.finish).
Definition reply_tree := Tree.allocate original
  (Tree.save_receiver original original replayed Tree.finish Tree.finish).
Definition wrong_tree := Tree.allocate original (Tree.mismatch original original Tree.finish).

Example named_payload : Observer.accepts value_tree=true.
Proof. reflexivity. Qed.
Example named_receiver : Observer.accepts reply_tree=true.
Proof. reflexivity. Qed.
Example rejected_miss : Observer.accepts wrong_tree=false.
Proof. reflexivity. Qed.

Lemma direct_value : exists z, Path.path (Bidirectional.start client) (Tree.flatten value_tree) z /\ program z=observation yes.
Proof.
  eexists;split.
  eapply (Path.advance _ (Some _));[eexists;split;[apply (i_create [] site original);constructor|reflexivity]|].
  eapply (Path.advance _ (Some _));[eexists;split;[apply (i_push _ (test original) site idle replayed);[constructor|left;reflexivity]|reflexivity]|].
  eapply (Path.advance _ (Some _));[eexists;split;[apply (i_deliver _ (test replayed) site (test original));[constructor|left;reflexivity]|reflexivity]|].
  constructor. reflexivity.
Qed.

Lemma direct_reply : exists z, Path.path (Bidirectional.start client) (Tree.flatten reply_tree) z /\ program z=observation yes.
Proof.
  eexists;split.
  eapply (Path.advance _ (Some _));[eexists;split;[apply (i_create [] site original);constructor|reflexivity]|].
  eapply (Path.advance _ (Some _));[eexists;split;[apply (i_pull _ (test original) site idle replayed);[constructor|left;reflexivity]|reflexivity]|].
  eapply (Path.advance _ (Some _));[eexists;split;[apply (i_take _ (test replayed) site (test original));[constructor|left;reflexivity]|reflexivity]|].
  constructor. reflexivity.
Qed.

Definition direct_route side := Observer.allocate (Observer.rendezvous side Observer.stop Observer.stop).
Example either_route side : Observer.passes (direct_route side) (NameTable.code initial_names client) (UHalt UTru).
Proof.
  destruct side.
  - destruct direct_value as (z & path & final);exact (target_observes_schedule client yes client_typed value_tree z path final).
  - destruct direct_reply as (z & path & final);exact (target_observes_schedule client yes client_typed reply_tree z path final).
Qed.

Definition allocated := State [(original,Cell site idle)] 0 [TBool] (cast_redex (test original)).

Local Lemma first_step : Bidirectional.run (Bidirectional.start client) allocated.
Proof. exact (more _ _ _ (done _) (generate [] site (Forall_nil _))). Qed.

Local Lemma first_observation : interprets allocated /\ forall tape o,
 observes (events (Some (Label.create original)) tape) (NameTable.code initial_names client) o <->
 observes tape (NameTable.encode allocated) o.
Proof.
  pose proof (done (Bidirectional.start client)) as R.
  destruct (reached_support _ _ client_typed R) as [A U].
  exact (issued _ _ _ _ (i_create [] site original (Forall_nil _)) eq_refl
    (initial_interpretation _) A U (reached_scope _ _ client_typed R) (reached_keys _ _ R)).
Qed.

Lemma captured_wrong_answer : observes (tape_of wrong_answer)
  (NameTable.code initial_names client) (UHalt UFls).
Proof.
  destruct first_observation as [R step].
  apply (proj2 (step (tape_of [Label.miss original original]) (UHalt UFls))).
  destruct (active_cast _ _ _ (test original) (proj1 (reached_support _ _ client_typed first_step))
    (reached_scope _ _ client_typed first_step) (Forall_nil _)) as (_ & sc & dc & src & dst).
  apply (proj2 (observe_cast (compiled(registry allocated)) (test original) sc dc (Label.miss original original) [] (UHalt UFls)
     (Forall_nil _) (proj2 R _ _ src) (proj2 R _ _ dst))).
  cbn [action command id key_for]. repeat split.
  change (observes [] (UHalt UFls) (UHalt UFls)).
  apply terminal_accepts;[constructor|auto].
Qed.

(* Every successful address-free test chooses a rewind immediately after the
   allocation. The two empty slots rule out a direct same-key miss. *)
Theorem every_test_replays p o :
 Observer.passes p (NameTable.code initial_names client) o ->
 exists h inside afterwards, p=Observer.allocate (Observer.rendezvous h inside afterwards).
Proof.
  intro pass. apply Observer.passing_transcript in pass as (log & z & test_run & seen).
  assert (create_only: forall op tail, log=Exchange.wire op tail -> exists x,op=Label.create x).
  { intros op tail ->;exact (creation_accepts_command initial_names site op _ _ (Forall_nil _) seen). }
  destruct p as [|next|next|h inside next];cbn [Observer.run] in test_run.
  - apply Exchange.pure_spec in test_run;destruct test_run as [_ ->].
    change (observes [] (NameTable.code initial_names (create_redex site)) o) in seen.
    rewrite native_create_code in seen by constructor;exfalso;eapply new_empty,seen.
  - apply Exchange.bind_spec in test_run;destruct test_run as ([] & suffix & first & later).
    apply Exchange.make_spec in first;subst log.
    destruct first_observation as [name step].
    apply (proj1 (step suffix o)) in seen.
    pose proof (proj1 (reached_support _ _ client_typed first_step)) as active.
    pose proof (reached_scope _ _ client_typed first_step) as scoped.
    destruct next as [|rest|rest|h inside afterwards];cbn [Observer.run] in later.
    + apply Exchange.pure_spec in later;destruct later as [_ ->].
      exfalso;exact (cast_needs_command _ _ _ (test original) o name active scoped (Forall_nil _) seen).
    + apply Exchange.bind_spec in later;destruct later as ([] & tail & received & _).
      apply Exchange.make_spec in received;subst suffix.
      exact (False_ind _ (cast_accepts_command _ _ _ (test original) (Label.create _) tail o name active scoped (Forall_nil _) seen)).
    + apply Exchange.bind_spec in later;destruct later as ([] & tail & received & _).
      apply Exchange.decline_spec in received;destruct received as (s & r & different & ->).
      destruct (cast_accepts_command _ _ _ (test original) (Label.miss s r) tail o name active scoped (Forall_nil _) seen) as [-> ->].
      contradiction.
    + eauto.
  - apply Exchange.bind_spec in test_run;destruct test_run as ([] & tail & received & _).
    apply Exchange.decline_spec in received;destruct received as (s & r & _ & wire).
    destruct (create_only _ _ wire) as [x E];discriminate.
  - apply Exchange.bind_spec in test_run;destruct test_run as ([q v] & tail & received & _).
    apply Exchange.enter_spec in received;destruct received as (s & r & b & _ & _ & _ & wire).
    destruct (create_only _ _ wire) as [x E];destruct h;discriminate.
Qed.

Lemma native_result : Replay.reaches [] client yes /\ ~ Replay.reaches [] client no.
Proof.
  assert (R:Replay.reaches [] client yes).
  { apply (proj2 (native_iff_test client yes client_typed));exists (direct_route value_side);apply either_route. }
  split;[exact R|]. intro bad;discriminate (halts_det _ _ _ R bad).
Qed.

Print Assumptions native_result.
Print Assumptions captured_wrong_answer.
