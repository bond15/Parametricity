(* One visible interaction advances a reachable compiled computation and its
   native program together. A successful observation on empty input exposes
   a native answer after ordinary reductions. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import Erase OblTests.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Machine Bidirectional.
From Revive.FreshParam.codexClean2.Interaction Require Import Packets.
From Revive.FreshParam.codexClean2.Target Require Export Commands.
From Revive.FreshParam.codexClean2.Rendezvous Require Import Journal.
From Revive.FreshParam.codexClean2.Rendezvous Require Exchange.
Import ListNotations.
Local Abbreviation data := Exchange.wire.

Lemma terminal_code f a o s : observes s (code f (observation a)) (erc (observation o)) <->
  s=[] /\ a=o.
Proof.
  destruct a,o; cbn [code computation indexed_computation observation erc erv value indexed_value];
    rewrite terminal_accepts by constructor; intuition congruence.
Qed.

Lemma word_nonempty op s : word (command op) s <> [].
Proof. destruct op;discriminate. Qed.

Lemma from_cast d t op : let st:=State d (inspected t) (test_heap t) (cast_redex t) in
  active st -> scopedC 0 (cast_redex t) -> Forall strict (before_cast t) ->
  matches_cast t op -> permitted st op -> exists q, Path.edge st (Some op) q.
Proof.
  cbn zeta;intros active scoped strict matches allowed.
  destruct (active_cast _ _ _ _ active scoped strict) as (_ & sc & rc & known_s & known_r).
  destruct op;cbn [matches_cast] in matches;try contradiction;
    repeat match goal with M:_ /\ _ |- _ => destruct M end;subst.
  - eexists; eexists;split;[apply i_miss,strict|exact allowed].
  - destruct rc as [c k];eexists;eexists;split;[apply (i_pull d t c k);assumption|exact allowed].
  - destruct sc as [c k];eexists;eexists;split;[apply (i_push d t c k);assumption|exact allowed].
  - destruct allowed as (c & u & entry & time). eexists;eexists;split;[apply (i_take d t c u);assumption|exact time].
  - destruct allowed as (c & u & entry & time). eexists;eexists;split;[apply (i_deliver d t c u);assumption|exact time].
Qed.

Lemma native_silent_path d h L m n : silent_path m n -> Path.path (State d h L m) [] (State d h L n).
Proof.
  induction 1;[constructor|eapply (Path.advance _ None);[exists True;split;[apply i_internal,H|exact I]|exact IHsilent_path]].
Qed.

Definition accessible m := Bidirectional.run (Bidirectional.start m).

Section origin.
Variable main:cm.
Hypothesis typed : [] ∣ [] ⊢FPLc main:TObs.
Local Abbreviation reached := (accessible main).

Lemma reached_interpretation st : reached st -> interprets st.
Proof.
 induction 1 as [|st q path prior [op [G [e allowed]]]];[apply initial_interpretation|].
 destruct(reached_support _ _ typed path) as [active prior_entries].
 exact(proj1(issued _ _ _ _ e allowed prior active prior_entries
    (reached_scope _ _ typed path)(reached_keys _ _ path))).
Qed.

Lemma edge_observations st op q : reached st -> Path.edge st op q -> forall tail o,
 observes (events op tail) (encode st) o <-> observes tail (encode q) o.
Proof.
 intros R (G&e&can);destruct(reached_support _ _ typed R) as [active prior_entries].
 exact(proj2(issued _ _ _ _ e can (reached_interpretation _ R) active prior_entries
    (reached_scope _ _ typed R)(reached_keys _ _ R))).
Qed.

Lemma read_at_boundary d h L n op tail o : let st:=State d h L n in
  reached st -> boundary h L n -> permitted st op ->
  observes (data op tail) (encode st) (erc (observation o)) ->
  exists q, Path.edge st (Some op) q.
Proof.
  cbn zeta;intros reach B allowed. inversion B as [a|c clock heap S|t clock heap S];subst.
  - intro run;apply terminal_code in run;exfalso;apply (word_nonempty op tail),(proj1 run).
  - intro run;destruct (creation_accepts_command _ _ _ _ _ S run) as [p ->].
    eexists;eexists;split;[apply i_create,S|exact allowed].
  - intro run. pose proof(proj1(reached_support _ _ typed reach)) as live.
    pose proof(reached_scope _ _ typed reach) as scope.
    apply (from_cast _ _ _ live scope S);[|exact allowed].
    exact (cast_accepts_command _ _ _ _ _ _ _ (reached_interpretation _ reach) live scope S run).
Qed.

Lemma read_one st op tail o : reached st -> permitted st op ->
 observes (data op tail) (encode st) (erc (observation o)) ->
 exists q, performs st op q /\ reached q /\ observes tail (encode q) (erc (observation o)).
Proof.
 intros reach allowed run;destruct st as [d h L m].
 destruct(expose _ _ close_actual (proj1(reached_interpretation _ reach)) h L _ _ m
      (erased_typing _ _ _ typed reach) run) as (n & silent & stopped & seen).
 pose proof(run_silent _ _ _ _ _ _ silent reach) as at_head.
 destruct(read_at_boundary _ _ _ _ op _ _ at_head stopped allowed seen) as (q&edge).
 exists q;split;[eexists;split;[apply native_silent_path,silent|exact edge]|].
 split;[destruct edge as (G&e&can);exact(more _ _ _ at_head (authorize e can))|].
 apply(proj1(edge_observations _ _ _ at_head edge tail _)),seen.
Qed.

Lemma end_at_boundary d h L n o : let st:=State d h L n in
  reached st -> boundary h L n -> observes [] (encode st) (erc(observation o)) -> n=observation o.
Proof.
  cbn zeta;intros reach B. inversion B as [a|c clock heap S|t clock heap S];subst.
  - intro H;apply terminal_code in H;now rewrite (proj2 H).
  - unfold encode;cbn [registry program];rewrite native_create_code by exact S.
    intro H;exfalso;eapply new_empty,H.
  - intro H;exfalso;eapply cast_needs_command;
      [apply reached_interpretation,reach|exact(proj1(reached_support _ _ typed reach))|
        exact(reached_scope _ _ typed reach)|exact S|exact H].
Qed.
Lemma final_path st o : reached st -> observes [] (encode st) (erc (observation o)) ->
 exists last, Path.path st [] last /\ program last=observation o.
Proof.
 destruct st as [d h L n];intros reach seen.
 destruct(expose _ _ close_actual (proj1(reached_interpretation _ reach)) h L _ _ n (erased_typing _ _ _ typed reach) seen)
   as (a & silent & stop & terminal).
 pose proof(run_silent _ _ _ _ _ _ silent reach) as at_boundary.
 exists(State d h L a);split;[apply native_silent_path,silent|].
 exact(end_at_boundary _ _ _ _ _ at_boundary stop terminal).
Qed.
Lemma observed_path st w last : Path.path st w last -> reached st -> forall o,program last=observation o ->
 observes (Exchange.feed w []) (encode st) (erc (observation o)).
Proof.
 induction 1 as [st|st op q w last edge walk IH];intros reach o final.
 - unfold encode;rewrite final;apply terminal_code;auto.
 - pose proof(edge_observations _ _ _ reach edge (Exchange.feed w []) (erc(observation o))) as round.
   destruct edge as (G&e&can);pose proof(IH (more _ _ _ reach (authorize e can)) o final) as tail.
   destruct op;apply round,tail.
Qed.
End origin.
