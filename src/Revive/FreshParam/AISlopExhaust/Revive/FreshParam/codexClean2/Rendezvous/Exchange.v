(* The messages exchanged at one allocation or inspection. A method
   reports its identifier before the observer chooses the response. *)
From Stdlib Require Import List PeanoNat.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Addresses Bidirectional.
From Revive.FreshParam.codexClean2.Interaction Require Import Packets Handler.
From Revive.FreshParam.codexClean2.Target Require Import Commands.
From Revive.FreshParam.codexClean2.Rendezvous Require Export Monitor.
Import ListNotations.

Definition reader := handler.
Definition pure {A} (x:A) := finished x.
Definition bind {A B} (h:handler A) (next:A->handler B) := Handler.bind h next.

Lemma pure_spec {A} (a b:A) input tail :
  (pure a) input=Some(b,tail) <-> a=b /\ input=tail.
Proof. apply finished_read. Qed.

Lemma bind_spec {A B} (f:handler A) (k:A->handler B) input a tail :
  (bind f k) input=Some(a,tail) <->
  exists b rest, f input=Some(b,rest) /\ k b rest=Some(a,tail).
Proof. apply read_bind. Qed.

Definition sender_marks s (tail:tape) := mark 1::mark s::tail.
Definition receiver_marks s r (tail:tape) := sender_marks s (answer false::mark 2::mark r::tail).
Definition from_sender {A} (k:nat->handler A) := expect 1 (hear k).
Definition from_receiver {A} (k:nat->nat->handler A) :=
  from_sender (fun s => reply false (expect 2 (hear (k s)))).

Lemma from_sender_spec {A} (k:nat->handler A) log a tail :
 (from_sender k) log=Some(a,tail) <-> exists s rest, log=sender_marks s rest /\ k s rest=Some(a,tail).
Proof.
  split.
  - destruct log as [|[n|i|b] log];try discriminate. destruct n as [|[|n]];try discriminate.
    destruct log as [|[s|i|b] rest];try discriminate. intros H;exists s,rest;auto.
  - intros (s & rest & -> & H);exact H.
Qed.

Lemma from_receiver_spec {A} (k:nat->nat->handler A) log a tail :
 (from_receiver k) log=Some(a,tail) <-> exists s r rest, log=receiver_marks s r rest /\ k s r rest=Some(a,tail).
Proof.
  unfold from_receiver;rewrite from_sender_spec;split.
  - intros (s & wire & -> & H). destruct wire as [|[n|n|[]] wire];try discriminate.
    destruct wire as [|[n|i|b] wire];try discriminate. destruct n as [|[|[|n]]];try discriminate.
    destruct wire as [|[r|i|b] rest];try discriminate. exists s,r,rest;auto.
  - intros (s & r & rest & -> & H);exists s,(answer false::mark 2::mark r::rest);auto.
Qed.

Definition make p : reader unit := exact_word [mark 0;supply p] (pure tt).
Definition decline : reader unit := from_receiver (fun s r =>
 if logical r =? logical s then refuse else exact_word [answer false] (pure tt)).

Definition enter h x : reader (nat*frontier) :=
 let reset key := match birth_of key (births x) with
   | None => refuse
   | Some birth =>
     let p:=physical (logical key) (length (births x)) in
     exact_word [answer true;answer true;supply p] (pure (p,install_at x (logical key) birth))
   end in
 match h with value_side=>from_sender reset | receiver_side=>from_receiver (fun _ r=>reset r) end.

Definition return_to h p : reader unit :=
 let resume observed := if observed =? p then exact_word [answer true;answer false] (pure tt)
                        else refuse in
 match h with value_side=>from_receiver (fun _ r=>resume r) | receiver_side=>from_sender resume end.

Definition wire op tail := Packets.word (Commands.command op) tail.

Lemma wire_prefix op rest : wire op [] ++ rest = wire op rest.
Proof. destruct op;reflexivity. Qed.
Lemma unframe p q s t : wire p s=wire q t -> p=q /\ s=t.
Proof. destruct p,q;cbn;intuition congruence. Qed.

Lemma make_spec p input tail :
 make p input=Some(tt,tail) <-> input=wire (Label.create p) tail.
Proof. unfold make;rewrite exact_spec;split;[intros (r&->&H);apply pure_spec in H;now rewrite (proj2 H)|intros ->;exists tail;auto]. Qed.

Lemma decline_spec input tail : decline input=Some(tt,tail) <->
 exists s r, logical r<>logical s /\ input=wire (Label.miss s r) tail.
Proof.
  unfold decline;rewrite from_receiver_spec;split.
  - intros (s&r&rest&->&H). destruct (Nat.eqb_spec (logical r) (logical s));[discriminate|].
    apply exact_spec in H; destruct H as (t&->&H);apply pure_spec in H;destruct H as [_ ->];eauto.
  - intros (s&r&N&->). exists s,r,(answer false::tail);split;[reflexivity|].
    rewrite (proj2 (Nat.eqb_neq _ _) N);reflexivity.
Qed.

Lemma enter_spec h x input p z tail : enter h x input=Some((p,z),tail) <->
 exists s r b, birth_of (source h s r) (births x)=Some b /\
  p=physical (logical (source h s r)) (length (births x)) /\
  z=install_at x (logical (source h s r)) b /\ input=wire (open_side h s r p) tail.
Proof.
  destruct h;cbn [enter source open_side];rewrite ?from_sender_spec,?from_receiver_spec.
  - split.
    + intros (s&rest&->&H). destruct (birth_of s (births x)) as [b|] eqn:E;[|discriminate].
      apply exact_spec in H;destruct H as (t&->&H). apply pure_spec in H;destruct H as [P ->].
      injection P as <- <-;exists s,s,b;auto.
    + intros (s&r&b&E&->&->&->);exists s,(answer true::answer true::supply (physical (logical s) (length (births x)))::tail).
      split;[reflexivity|rewrite E;apply exact_spec;exists tail;auto].
  - split.
    + intros (s&r&rest&->&H). destruct (birth_of r (births x)) as [b|] eqn:E;[|discriminate].
      apply exact_spec in H;destruct H as (t&->&H). apply pure_spec in H;destruct H as [P ->].
      injection P as <- <-;exists s,r,b;auto.
    + intros (s&r&b&E&->&->&->);exists s,r,(answer true::answer true::supply (physical (logical r) (length (births x)))::tail).
      split;[reflexivity|rewrite E;apply exact_spec;exists tail;auto].
Qed.

Lemma return_spec h p input tail : return_to h p input=Some(tt,tail) <->
 exists s, input=wire (close_side h p s) tail.
Proof.
  destruct h;cbn [return_to close_side];rewrite ?from_sender_spec,?from_receiver_spec.
  - split.
    + intros (s & r & rest & -> & H). destruct (Nat.eqb_spec r p) as [->|];[|discriminate].
      apply exact_spec in H;destruct H as (t&->&H);apply pure_spec in H;destruct H as [_ ->];exists s;reflexivity.
    + intros [s ->];exists s,p,(answer true::answer false::tail);split;[reflexivity|].
      rewrite Nat.eqb_refl;reflexivity.
  - split.
    + intros (s & rest & -> & H). destruct (Nat.eqb_spec s p) as [->|];[|discriminate].
      apply exact_spec in H;destruct H as (t&->&H);apply pure_spec in H;destruct H as [_ ->];exists p;reflexivity.
    + intros [s ->];exists p,(answer true::answer false::tail);split;[reflexivity|].
      rewrite Nat.eqb_refl;reflexivity.
Qed.

Definition feed (packets:list Label.packet) tail := fold_right wire tail packets.
Lemma feed_append a b tail : feed (a++b) tail=feed a (feed b tail).
Proof. unfold feed;apply fold_right_app. Qed.
Lemma feed_tape a : feed a []=tape_of a.
Proof. unfold feed,tape_of;induction a as [|p a IH];[reflexivity|cbn;now rewrite IH]. Qed.

