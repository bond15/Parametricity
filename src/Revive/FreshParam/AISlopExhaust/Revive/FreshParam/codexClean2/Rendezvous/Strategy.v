(* A nested test is a strategy for the observer. Its transcript determines
   the packet names, while its syntax determines where each saved party returns.
   The full observer may stop immediately after saving a party. A nested test
   can finish only after the corresponding return. *)
From Stdlib Require Import List PeanoNat.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Bidirectional.
From Revive.FreshParam.codexClean2.Interaction Require Import Handler Protocol.
From Revive.FreshParam.codexClean2.Rendezvous Require Import Runtime Observer.
Import ListNotations.

Definition segment ps m n :=
 incl (available m) (available n) /\ forall s,
  conversation (fun _=>True) offer n s -> conversation (fun _=>True) offer m (feed ps s).
Lemma sequence a b i j k : segment a i j -> segment b j k -> segment (a++b) i k.
Proof.
 intros [incl_a rounds_a] [incl_b rounds_b];split;[eapply incl_tran;eassumption|].
 intros s at_end;rewrite feed_append;auto.
Qed.
Lemma prepend op tail i j k : segment tail j k -> forall h,
 incl (available i) (available j) -> offer i h -> read h (wire op [])=Some(j,[]) -> segment (op::tail) i k.
Proof.
 intros [keep later] h grow choice heard;split;[eapply incl_tran;eassumption|].
 intros s rest;change (conversation (fun _=>True) offer i (wire op (feed tail s))).
 rewrite <-wire_prefix. eapply another;[exact choice|exact heard|apply later,rest].
Qed.

Theorem describes p : forall x log z rest old, read (run p x) log=Some(z,rest) ->
 exists t new, erase t=p /\ log=feed (Tree.flatten t) rest /\
   segment (Tree.flatten t) (Memory x old) (Memory z new).
Proof.
 induction p as [|p IH|p IH|side body IB rest IR];intros x log z tail old h.
 - apply pure_spec in h as [-> ->]. exists Tree.finish,old;repeat split;auto using incl_refl.
 - cbn [run] in h;apply bind_spec in h as ([]&r&shell&inner). apply make_spec in shell;subst log.
   destruct (IH _ _ _ _ old inner) as (t&new&<-&->&later).
   exists (Tree.allocate (next_key x) t),new;split;[reflexivity|split;[reflexivity|]].
   eapply prepend;[exact later|apply incl_refl|constructor|]. apply update_read;exists tt;split;[apply make_spec|];reflexivity.
 - cbn [run] in h;apply bind_spec in h as ([]&r&shell&inner).
   apply decline_spec in shell as (s&r'&unequal&->).
   destruct (IH _ _ _ _ old inner) as (t&new&<-&->&later).
   exists (Tree.mismatch s r' t),new;split;[reflexivity|split;[reflexivity|]].
   eapply prepend;[exact later|apply incl_refl|apply declines|]. apply update_read;exists tt;split;[|reflexivity].
   apply decline_spec;eauto.
 - cbn [run] in h;apply bind_spec in h as ([p y]&r&shell&inner).
   apply enter_spec in shell as (s&r'&b&B&fresh&->&->).
   apply bind_spec in inner as (mid&suffix&replay&resuming).
   destruct (IB _ _ _ _ (Saved side p (position x)::old) replay) as (nested&now&<-&->&inside).
   destruct (Nat.eqb_spec (tick (position mid)) (tick (position x))) as [same_clock|];[|discriminate].
   apply bind_spec in resuming as ([]&r&closing&later). apply return_spec in closing as (again&->).
   destruct (IR _ _ _ _ now later) as (after&new&<-&->&remaining).
   exists (new_tree side s r' p nested again after),new;split;[apply erase_new|].
   rewrite flatten_new;split.
   { change (wire (open_side side s r' p) (feed (flatten nested) (wire (close_side side p again) (feed (flatten after) tail))) =
       wire (open_side side s r' p) (feed (flatten nested ++ close_side side p again :: flatten after) tail)).
     rewrite feed_append;reflexivity. }
   eapply prepend.
   + eapply sequence;[exact inside|]. eapply prepend;[exact remaining|apply incl_refl| |].
     * apply (resumes _ (Saved side p (position x))).
       -- apply (proj1 inside);left;reflexivity.
       -- symmetry;exact same_clock.
     * apply update_read;exists tt;split;[apply return_spec;exists again;reflexivity|reflexivity].
   + apply incl_tl,incl_refl.
   + apply saves.
   + apply update_read;exists (p,install_at x (logical (source side s r')) b);split;[|reflexivity].
     apply enter_spec;exists s,r',b;auto.
Qed.

Theorem test_is_strategy p m o : Observer.passes p m o -> Runtime.observes m o.
Proof.
 intros H;apply passing_transcript in H as (log & z & heard & seen).
 destruct(describes _ _ _ _ _ [] heard) as (t & new & shape & -> & run).
 unfold Runtime.observes;apply transcript;eexists;split;[|exact seen].
 apply rounds_exact. destruct run as [_ rounds];apply rounds,resting;exact I.
Qed.
