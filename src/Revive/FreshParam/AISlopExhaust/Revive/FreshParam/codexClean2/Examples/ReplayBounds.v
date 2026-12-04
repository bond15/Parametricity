(* A matched cast replays to its own inspection. One call from clock k may
   revisit earlier inspections, then its continuation starts at k+1. *)
From Stdlib Require Import List PeanoNat Lia.
From Revive.FreshParam.codexClean2.Rendezvous Require Import Observer.
Import ListNotations.

Fixpoint surface (p:test) : nat := match p with
 | stop=>0 | allocate rest=>surface rest
 | mismatch rest | rendezvous _ _ rest=>S (surface rest) end.
Fixpoint inspections (p:test) : nat := match p with
 | stop=>0 | allocate rest=>inspections rest | mismatch rest=>S (inspections rest)
 | rendezvous _ nested rest=>S (inspections nested + inspections rest) end.
Fixpoint nesting (p:test) : nat := match p with
 | stop=>0 | allocate rest|mismatch rest=>nesting rest
 | rendezvous _ nested rest=>Nat.max (S (nesting nested)) (nesting rest) end.

Theorem clock_bounds p x input z rest : Handler.read (run p x) input = Some(z,rest) ->
 tick (position z) = tick (position x) + surface p /\ nesting p <= tick (position z) /\
 inspections p + 2 ^ tick (position x) <= 2 ^ tick (position z).
Proof.
  revert x input z rest;induction p as [|p IH|p IH|h inside IN p IH];intros x input z rest accepted.
  - apply pure_spec in accepted;destruct accepted as [<- _];cbn;lia.
  - cbn [run] in accepted;apply bind_spec in accepted;destruct accepted as ([]&t&_&next).
    apply IH in next;exact next.
  - cbn [run] in accepted;apply bind_spec in accepted;destruct accepted as ([]&t&_&next).
    destruct (IH _ _ _ _ next) as [clock [depth count]].
    cbn [position after tick] in clock,count;rewrite Nat.pow_succ_r' in count.
    cbn [surface nesting inspections];pose proof (Nat.pow_nonzero 2 (tick (position x)) ltac:(lia));lia.
  - cbn [run] in accepted;apply bind_spec in accepted;destruct accepted as ([id y]&t&open&next).
    apply enter_spec in open;destruct open as (s&r&b&birth&fresh&->&pre).
    apply bind_spec in next;destruct next as (mid&u&body&next).
    destruct (Nat.eqb_spec (tick (position mid)) (tick (position x))) as [synchronized|];[|discriminate].
    apply bind_spec in next;destruct next as ([]&v&_&next).
    destruct (IN _ _ _ _ body) as [clock_body [depth_body count_body]].
    destruct (IH _ _ _ _ next) as [clock_tail [depth_tail count_tail]].
    cbn [install_at allocate_at fresh_point position tick] in count_body.
    cbn [position after tick] in clock_tail, count_tail;rewrite Nat.pow_succ_r' in count_tail.
    assert (now:tick (resumed h (position x) (position mid))=tick (position x))
      by (destruct h;cbn;congruence).
    rewrite now in clock_tail,count_tail;cbn [surface inspections nesting].
    rewrite synchronized in count_body;pose proof (Nat.pow_nonzero 2 (tick b) ltac:(lia));lia.
Qed.

From Revive.FreshParam.codexClean2.Rendezvous Require Import Realization.

Lemma surface_native t st q : Addresses.good_keys (Bidirectional.registry st) -> Path.path st (Tree.flatten t) q ->
 Bidirectional.clock q=Bidirectional.clock st+surface (Observer.erase t) /\
 inspections (Observer.erase t)+2^Bidirectional.clock st<=2^Bidirectional.clock q.
Proof.
 intros G path;destruct (clock_bounds _ _ _ _ _ (follows_schedule t st q G path [])) as [time [_ work]];auto.
Qed.
