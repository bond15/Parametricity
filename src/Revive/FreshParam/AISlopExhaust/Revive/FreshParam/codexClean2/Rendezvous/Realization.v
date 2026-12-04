(* Soundness follows the observer's calls and returns. Completeness reads
   the same test off a finite, well-bracketed native schedule. *)
From Stdlib Require Import List PeanoNat.
From Revive.FreshParam Require Import OblTests Erase.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Addresses Machine Bidirectional.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.codexClean2.Interaction Require Import Packets.
From Revive.FreshParam.codexClean2.Target Require Import Operational.
From Revive.FreshParam.codexClean2.Rendezvous Require Import Journal Tree Strategy Simulation.
From Revive.FreshParam.codexClean2.Rendezvous Require Observer.
Import ListNotations.
Local Abbreviation data := Exchange.wire.

Lemma feed_injective a b : Exchange.feed a []=Exchange.feed b [] -> a=b.
Proof.
 revert b;induction a as [|p a IH];intros [|q b];try reflexivity.
 - destruct q;discriminate.
 - destruct p;discriminate.
 - change (data p (Exchange.feed a [])=data q (Exchange.feed b []) -> p::a=q::b).
   intro E;apply Exchange.unframe in E as [-> E];f_equal;auto.
Qed.

Theorem test_path m o : [] ∣ [] ⊢FPLc m:TObs -> forall p,
 Observer.passes p (NameTable.code initial_names m) (erc (observation o)) ->
 exists t last, Observer.erase t=p /\ Path.path (Bidirectional.start m) (Tree.flatten t) last /\ program last=observation o.
Proof.
 intros typed p pass. apply Observer.passing_transcript in pass as (log & z & heard & seen).
 destruct(describes _ _ _ _ _ [] heard) as (t & new & shape & -> & _ & rounds).
 pose proof(rounds [] (Protocol.resting _ _ _ I)) as conversation.
 destruct(conversation_path m typed o _ _ conversation (Bidirectional.start m) eq_refl (done _) seen)
   as (w & last & word & path & final).
 apply feed_injective in word;subst w;exists t,last;auto.
Qed.

Definition follows t := forall st q, good_keys (registry st) -> Path.path st (Tree.flatten t) q -> forall tail,
  Handler.read (Observer.run (Observer.erase t) (view st)) (Exchange.feed (Tree.flatten t) tail)=Some(view q,tail).
Lemma follow_exchange h s r p nested again rest : follows nested -> follows rest ->
 follows (Observer.new_tree h s r p nested again rest).
Proof.
  intros IN IR st q G;rewrite Observer.flatten_new,Observer.erase_new;intro path.
  apply (fun path => path_uncons _ _ _ path _ _ eq_refl) in path;destruct path as (entered & open_step & remaining).
  apply path_split in remaining;destruct remaining as (mid & replay & remaining).
  apply (fun path => path_uncons _ _ _ path _ _ eq_refl) in remaining;destruct remaining as (ret & close_step & tail_run).
  destruct (performs_open _ _ _ _ _ _ G open_step) as (b & lookup & fresh & view_entered & waiting).
  pose proof (perform_good _ _ _ open_step G) as G1.
  pose proof (path_good _ _ _ replay G1) as G2.
  pose proof (pending_grows _ _ _ _ _ (path_grows _ _ _ replay) waiting) as still_waiting.
  destruct (performs_close _ _ _ _ _ _ G2 still_waiting close_step) as [clock resumed].
  intro tail;cbn [Observer.run].
  change (Exchange.feed (_::_) tail) with (data (open_side h s r p)
    (Exchange.feed (Tree.flatten nested++close_side h p again::Tree.flatten rest) tail)).
  rewrite Exchange.feed_append.
  set (closing:=Exchange.feed (close_side h p again::Tree.flatten rest) tail).
  apply Exchange.bind_spec;exists (p,view entered),(Exchange.feed (Tree.flatten nested) closing);split.
  - apply Exchange.enter_spec;exists s,r,b;auto.
  - apply Exchange.bind_spec;exists (view mid),closing;split;[apply IN;assumption|].
    rewrite clock,Nat.eqb_refl. apply Exchange.bind_spec;exists tt,(Exchange.feed (Tree.flatten rest) tail);split.
    + apply Exchange.return_spec;exists again;reflexivity.
    + rewrite <-resumed;apply IR;[apply (perform_good _ _ _ close_step),G2|exact tail_run].
Qed.
Theorem follows_schedule t : follows t.
Proof.
  induction t as [|p t IH|s r t IH|s p nested IN again rest IR|s r p nested IN rest IR].
  - intros st q G path tail;rewrite (same_view _ _ (empty_unchanged _ _ _ path eq_refl));reflexivity.
  - intros st q G path tail;apply (fun path => path_uncons _ _ _ path _ _ eq_refl) in path;destruct path as (r & step & R).
    destruct (performs_new _ _ _ step) as [fresh view_r].
    cbn [Observer.erase Observer.run Tree.flatten];apply Exchange.bind_spec;exists tt,(Exchange.feed (Tree.flatten t) tail);split.
    + apply Exchange.make_spec;now rewrite <-fresh.
    + rewrite <-view_r;apply IH;[exact (perform_good _ _ _ step G)|exact R].
  - intros st q G path tail;apply (fun path => path_uncons _ _ _ path _ _ eq_refl) in path;destruct path as (mid & step & R).
    destruct (performs_miss _ _ _ _ step) as [diff view_m].
    cbn [Observer.erase Observer.run Tree.flatten];apply Exchange.bind_spec;exists tt,(Exchange.feed (Tree.flatten t) tail);split.
    + apply Exchange.decline_spec;eauto.
    + rewrite <-view_m;apply IH;[exact (perform_good _ _ _ step G)|exact R].
  - exact (follow_exchange value_side s s p nested again rest IN IR).
  - exact (follow_exchange receiver_side s r p nested p rest IN IR).
Qed.

Theorem target_observes_schedule m o : [] ∣ [] ⊢FPLc m:TObs -> forall t last,
 Path.path (Bidirectional.start m) (Tree.flatten t) last -> program last=observation o ->
 Observer.passes (Observer.erase t) (NameTable.code initial_names m) (erc (observation o)).
Proof.
  intros typed t last schedule final. apply Observer.passing_transcript.
  exists (Exchange.feed (Tree.flatten t) []),(view last);split.
  - exact (follows_schedule t (Bidirectional.start m) last good_empty schedule []).
  - exact (observed_path m typed _ _ _ schedule (done _) o final).
Qed.
Theorem test_exact m o p : [] ∣ [] ⊢FPLc m:TObs ->
 (Observer.passes p (NameTable.code initial_names m) (erc (observation o)) <->
  exists t last, Observer.erase t=p /\ Path.path (Bidirectional.start m) (Tree.flatten t) last /\ program last=observation o).
Proof.
 intro typed;split;[apply test_path,typed|].
 intros (t & last & <- & path & answer);exact (target_observes_schedule _ _ typed _ _ path answer).
Qed.

Theorem test_reflects m o : [] ∣ [] ⊢FPLc m:TObs -> forall p,
 Observer.passes p (NameTable.code initial_names m) (erc (observation o)) -> Replay.reaches [] m o.
Proof.
 intros typed p test;destruct (test_path _ _ typed p test) as (t & last & _ & path & answer).
 pose proof (Bidirectional.reflects _ _ _ (path_native _ _ _ path _ (done _)) answer) as native.
 now rewrite (initial_erase _ _ typed) in native.
Qed.

Print Assumptions test_exact.
Print Assumptions target_observes_schedule.
