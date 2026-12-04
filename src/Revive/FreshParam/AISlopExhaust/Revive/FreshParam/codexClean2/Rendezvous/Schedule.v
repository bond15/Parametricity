(* Fix a finite native run. To reach its nth configuration it suffices to
   preserve one requested occurrence of a name. At a successful match the
   successor is made from the saved payload and the replayed receiver, or
   vice versa. Save the side containing that occurrence. A recursive call
   to a strictly shorter prefix routes the new key to the other endpoint. *)
From Stdlib Require Import List PeanoNat Lia.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Logic.State Require Import NativeCharts.
From Revive.FreshParam.codexClean.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Machine Bidirectional Charts Routing.
From Revive.FreshParam.codexClean2.Rendezvous Require Export Plan.
From Revive.FreshParam.codexClean2.Rendezvous Require Import Tree Observer.
Import ListNotations.

(* A computed plan has an addressed realization, and the requested key
   still has the same physical identifier at the end of the prefix. *)
Section fixed_run.
Variable W : walk.
Local Abbreviation P := (pos W).
Local Abbreviation E := (Charts.edge W).

Definition reaches p d a f e b g :=
  follows p (at_point W d a f) (at_point W e b g) /\ extends d e /\ archive W e /\ valid e (P b) g.
Definition preserve b := forall a, a<=b -> forall d f j,
  archive W d -> valid d (P a) f -> exists e g,
  reaches (plan W b a j) d a f e b g /\ forall x, ancestor W a x b j -> g j=f x.
Definition successor n (e:action (P n) (P (S n))) := forall d f j,
  archive W d -> valid d (P n) f -> exists h g,
  reaches (round W n e (plan W n) j) d n f h (S n) g /\ forall x, predecessor e j=Some x -> g j=f x.

Lemma silent_successor n wire labels time heap silent : successor n (quiet _ _ wire labels time heap silent).
Proof.
  intros d f j D F. exists d,(route wire f);split.
  - split.
    + cbn [round instruction_at summarize turn];unfold at_point; rewrite time,heap. destruct (silent f) as [same|step].
      * rewrite same;apply Plan.finish.
      * apply Plan.silent;exists True;split;[apply i_internal,step|exact I].
    + split;[apply extends_refl|split;[exact D|eapply valid_route;eassumption]].
  - intros x K;cbn in K;injection K as <-;reflexivity.
Qed.

Lemma new_successor n (b:birth_chart (P n) (P (S n))) : successor n (Charts.allocate _ _ b).
Proof.
  intros d f j D F.
  set (c:=new_form b f). set (p:=physical (length (memory (P n))) (length d)).
  set (g:=install (new_wire b) f p). set (e:=(p,Cell c idle)::d).
  assert (id:logical p=length (memory (P n))) by apply logical_physical.
  exists e,g;split.
  - split.
    + apply Plan.fresh with (p:=p). unfold at_point,e,g,c.
      rewrite (new_time _ _ b), (new_memory _ _ b f).
      assert (edge : Path.edge (State d (created c) (old_heap c) (create_redex c))
          (Some (Label.create p)) (State e (created c) (old_heap c++[payload_type c]) (give c p))).
      { eexists;split;[apply i_create,new_strict|unfold p,c;rewrite new_heap;reflexivity]. }
      unfold e,c in edge. rewrite (new_clock _ _ b f),(new_heap _ _ b f),
        (new_redex _ _ b f),(new_result _ _ b f) in edge. exact edge.
    + split; [apply (extends_cons W)|split].
      * apply (register W); [exact D|]. exists n,b,f;auto.
      * eapply valid_install;[exact F|apply (extends_cons W)|exact id|left;reflexivity].
  - intros x K;cbn [predecessor] in K. unfold g,install;now rewrite K.
Qed.

Lemma miss_successor n s ne next : successor n (Charts.mismatch _ _ s ne next).
Proof.
  intros d f j D F. exists d,(route (test_wire s) f);split.
  - split.
    + pose (t:=test_form s f).
      assert (different: logical (receiver t)<>logical (sender t)).
      { unfold t;rewrite (test_rx _ _ s f),(test_tx _ _ s f),
          (proj1 (F _ (rx_live _ _ s))),(proj1 (F _ (tx_live _ _ s))); exact ne. }
      assert (edge:Path.edge (State d (inspected t) (test_heap t) (cast_redex t))
        (Some (Label.miss (sender t) (receiver t)))
        (State d (S (inspected t)) (test_heap t) (execute (before_cast t) (failure t)))).
      { eexists;split;[apply i_miss,test_strict|exact different]. }
      unfold at_point. rewrite (test_after_clock _ _ s),(test_after_heap _ _ s).
      unfold t in edge. rewrite (test_clock _ _ s f),(test_memory _ _ s f),(test_redex _ _ s f),next in edge.
      eapply Plan.mismatch;exact edge.
    + split;[apply extends_refl|split;[exact D|eapply valid_route;[apply test_routed|exact F]]].
  - intros x H;cbn in H;injection H as <-;reflexivity.
Qed.

Definition open_call (hold:bool) t p := if hold then Label.push (sender t) p else Label.pull (sender t) (receiver t) p.
Definition return_call (hold:bool) t := if hold then Label.deliver (sender t) (receiver t) else Label.take (sender t).

Lemma enter_replay n (s:test_chart (P n) (P (S n))) hold d f u (b:birth_chart (P u) (P (S u))) h old :
 let q:=f (first_slot s hold) in let c:=new_form b h in let t:=test_form s f in
 In (q,Cell c old) d -> let p:=physical (logical q) (length d) in
 Path.edge (at_point W d n f) (Some (open_call hold t p))
   (at_point W ((p,Cell c (offered hold t))::d) (S u) (install (new_wire b) h p)).
Proof.
  cbn zeta;intros found. unfold at_point;rewrite (new_time _ _ b),(new_memory _ _ b h).
  destruct hold; cbn [first_slot offered open_call] in *.
  - rewrite <-(test_tx _ _ s f) in found |- *.
    pose proof (i_push d (test_form s f) (new_form b h) old (physical (logical (sender (test_form s f))) (length d))
      (test_strict _ _ s f) found) as step.
    rewrite (test_clock _ _ s f),(test_memory _ _ s f),(test_redex _ _ s f),
       (new_clock _ _ b h),(new_heap _ _ b h),(new_result _ _ b h) in step.
    eexists;split;[exact step|reflexivity].
  - rewrite <-(test_rx _ _ s f) in found |- *.
    pose proof (i_pull d (test_form s f) (new_form b h) old
      (physical (logical (receiver (test_form s f))) (length d)) (test_strict _ _ s f) found) as step.
    rewrite (test_clock _ _ s f),(test_memory _ _ s f),(test_redex _ _ s f),
       (new_clock _ _ b h),(new_heap _ _ b h),(new_result _ _ b h) in step.
    eexists;split;[exact step|reflexivity].
Qed.

Lemma leave_replay n (s:test_chart (P n) (P (S n))) side hold d f g c :
 (forall l r, resume (test_form s l) (payload (test_form s r)) =
       draw (P (S n)) (mix side (test_wire s) l r)) ->
 In (g (other_slot s hold),Cell c (offered hold (test_form s f))) d ->
 Path.edge (at_point W d n g) (Some (return_call hold (test_form s g)))
     (at_point W d (S n) (filled hold side (test_wire s) f g)).
Proof.
  intros result lookup;unfold at_point;rewrite (test_after_clock _ _ s),(test_after_heap _ _ s).
  assert (same:inspected (test_form s g)=inspected (test_form s f)) by now rewrite !(test_clock _ _ s).
  destruct hold; cbn [other_slot offered filled return_call] in *.
  - rewrite <-(test_rx _ _ s g) in lookup.
    pose proof (i_deliver d (test_form s g) c (test_form s f) (test_strict _ _ s g) lookup) as step.
    rewrite (test_redex _ _ s g),result,(test_clock _ _ s g),(test_memory _ _ s g),
      (test_clock _ _ s f) in step. eexists;split;[exact step|reflexivity].
  - rewrite <-(test_tx _ _ s g) in lookup.
    pose proof (i_take d (test_form s g) c (test_form s f) (test_strict _ _ s g) lookup) as step.
    rewrite (test_redex _ _ s g),result,(test_clock _ _ s g),(test_memory _ _ s g),
      (test_clock _ _ s f),(test_memory _ _ s f) in step. eexists;split;[exact step|reflexivity].
Qed.

Lemma close_exchange (hold:bool) first last p begin entered inside returned exit :
 (if hold then receiver last else sender last) = p ->
 Path.edge begin (Some (open_call hold first p)) entered -> follows inside entered returned ->
 Path.edge returned (Some (return_call hold last)) exit ->
 follows (rendezvous (chosen hold) inside stop) begin exit.
Proof.
  destruct hold;cbn;intros mark opening body closing;rewrite mark in closing;
    [exact (call value_side (sender first) (receiver first) p (sender last) inside _ _ _ _ opening body closing)
    |exact (call receiver_side (sender first) (receiver first) p (receiver last) inside _ _ _ _ opening body closing)].
Qed.

Lemma match_successor n (s:test_chart (P n) (P (S n))) side Eq Mix :
  preserve n -> successor n (match_keys _ _ s side Eq Mix).
Proof.
  intros replay d f j D F.
  set (hold:=side j).
  set (q:=f (first_slot s hold)).
  destruct (F _ (first_live _ _ s hold)) as [id [[c old] found]].
  change (logical q=label (P n) (first_slot s hold)) in id.
  change (In (q,Cell c old) d) in found.
  destruct (D _ _ found) as (u & b & h & H & at_birth & born). cbn in born;subst c.
  assert (other_id:label (P n) (other_slot s hold)=length (memory (P u))).
  { rewrite <-(slots_agree _ _ s hold Eq),<-id;exact at_birth. }
  assert (order:S u<=n).
  { pose proof (live W n _ (other_live _ _ s hold)).
    destruct (Nat.lt_ge_cases u n) as [earlier|later];[lia|]. pose proof (grows_to W n u later);lia. }

  set (p:=physical (logical q) (length d)). set (saved:=Cell (new_form b h) (offered hold (test_form s f))).
  set (waiting_table:=(p,saved)::d). set (restart:=install (new_wire b) h p).
  assert (new_id:logical p=length (memory (P u))) by (unfold p;rewrite logical_physical;exact at_birth).
  assert (A:archive W waiting_table).
  { apply (register W);[exact D|]. exists u,b,h;auto. }
  assert (V:valid waiting_table (P (S u)) restart).
  { eapply valid_install;[exact H|apply (extends_cons W)|exact new_id|left;reflexivity]. }

  destruct (replay (S u) order waiting_table restart (other_slot s hold) A V)
    as (e & g & (body & extends_e & final_archive & final_names) & kept).
  assert (early:label (P n) (other_slot s hold)<length (memory (P (S u)))).
  { rewrite (new_memory _ _ b h),length_app;cbn;lia. }
  destruct (old_has_ancestor W (S u) n _ order (other_live _ _ s hold) early)
    as (x & came_from & named).
  assert (same_key:g (other_slot s hold)=p).
  { rewrite (kept _ came_from). unfold restart,install.
    rewrite (original_key W _ b _ (ancestor_start_live W _ _ _ _ came_from) ltac:(lia));reflexivity. }
  assert (pending:In (g (other_slot s hold),saved) e)
    by (rewrite same_key;apply extends_e;now left).
  assert (all_old:extends d e) by (eapply (extends_trans W);[apply (extends_cons W)|exact extends_e]).
  exists e,(filled hold side (test_wire s) f g). split.
  - split.
    + cbn [round instruction_at summarize turn];fold hold. rewrite other_id. rewrite (birth_known W u b n order).
      eapply (close_exchange hold (test_form s f) (test_form s g) p).
      * destruct hold; cbn [other_slot] in same_key;
          [rewrite test_rx|rewrite test_tx];exact same_key.
      * exact (enter_replay _ _ hold d f u b h old found).
      * exact body.
      * eapply leave_replay;[exact Mix|exact pending].
    + split;[exact all_old|split;[exact final_archive|]].
      pose proof (valid_grows _ _ _ _ all_old F) as initial_names.
      unfold filled;destruct hold;eapply valid_mix;eauto using test_routed.
  - intros k K; cbn [predecessor] in K; injection K as <-.
    unfold filled,hold,mix; destruct (side j) eqn:selected;rewrite selected;reflexivity.
Qed.

Lemma stationary n d f j : archive W d -> valid d (P n) f ->
 reaches (plan W n n j) d n f d n f /\ forall x, ancestor W n x n j -> f j = f x.
Proof.
  intros D F. split.
  - split; [rewrite plan_same;apply Plan.finish|split;[apply extends_refl|auto]].
  - intros x H. now rewrite (ancestor_self W _ _ _ H).
Qed.

Theorem follow_prefix n : preserve n.
Proof.
  induction n as [|n IH];intros a order d f j D F.
  - assert (a=0) by lia;subst;exists d,f;apply stationary;assumption.
  - destruct (Nat.eq_dec a (S n)) as [->|earlier]; [exists d,f;apply stationary;assumption|].
    assert (step:successor n (E n)).
    { destruct (E n);eauto using silent_successor,new_successor,miss_successor,match_successor. }
    set (k:=match predecessor (E n) j with Some p=>p|None=>0 end).
    assert (prefix:a<=n) by lia.
    destruct (IH a prefix d f k D F) as (e & g & (first & inc & arch & names) & before).
    destruct (step e g j arch names) as (z & h & (last & extends_z & D' & F') & after).
    exists z,h;split.
    + split;[rewrite (plan_step W _ _ _ prefix);eapply Plan.extend;eassumption|
               split;[eapply (extends_trans W);eassumption|auto]].
    + intros x inherited.
      destruct (ancestor_last W _ _ _ _ prefix inherited) as (y & prior & linked).
      rewrite (after _ linked); unfold k in before;rewrite linked in before;apply before,prior.
Qed.
End fixed_run.

Theorem arranged_walk W n m : stamp (pos W 0)=0 -> memory (pos W 0)=[] ->
  names (pos W 0)=[] -> (forall f,draw (pos W 0) f=m) ->
  exists d f,follows (plan W n 0 0) (Bidirectional.start m) (at_point W d n f).
Proof.
  intros time heap empty begin.
  assert (A:archive W []) by (intros p c []).
  assert (V:valid [] (pos W 0) (fun _=>0)) by
    (intros j live;unfold width in live;rewrite empty in live;cbn in live;lia).
  destruct (follow_prefix W n 0 ltac:(lia) _ _ 0 A V) as (d & g & (path & _) & _).
  exists d,g;unfold at_point in path at 1;now rewrite time,heap,begin in path.
Qed.

Print Assumptions arranged_walk.

Theorem nested_schedule m o : [] ∣ [] ⊢FPLc m:TObs -> Replay.reaches [] m o ->
  exists t last, Path.path (Bidirectional.start m) (flatten t) last /\ program last = observation o.
Proof.
  intros typed run. destruct (native_walk _ _ typed run) as (W & n & time & heap & names & begin & result).
  destruct (arranged_walk W n m time heap names begin) as (d & f & t & path & chosen).
  exists t,(at_point W d n f);split;[exact path|apply result].
Qed.

