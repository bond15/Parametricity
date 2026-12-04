(* The other participant in a realizer interaction. It hears a mark emitted
   by the computation and chooses the reply to each request for a label or
   a Boolean. A finished handler accepts only a finished computation. *)
From Stdlib Require Import List PeanoNat.
From Revive.FreshParam.codexClean2.Interaction Require Export Machine.
Import ListNotations.

Inductive handler (A : Type) : Type :=
| finished (result : A)
| refuse
| hear (next : nat -> handler A)
| give (label : nat) (next : handler A)
| reply (choice : bool) (next : handler A).
Arguments finished {A}.
Arguments refuse {A}.
Arguments hear {A}.
Arguments give {A}.
Arguments reply {A}.

Fixpoint bind {A B} (h : handler A) (next : A -> handler B) : handler B :=
  match h with
  | finished x => next x
  | refuse => refuse
  | hear receive => hear (fun i => bind (receive i) next)
  | give i rest => give i (bind rest next)
  | reply b rest => reply b (bind rest next)
  end.

Inductive advances {A} : handler A -> event -> handler A -> Prop :=
| hears receive n : advances (hear receive) (mark n) (receive n)
| gives n rest : advances (give n rest) (supply n) rest
| replies b rest : advances (reply b rest) (answer b) rest.

(* A transcript records the finite exchanges of the two participants. Its
   residual input also describes composition of two handlers by bind. *)
Fixpoint read {A} (h : handler A) (input : tape) : option (A * tape) :=
  match h with
  | finished x => Some (x, input)
  | refuse => None
  | hear receive => match input with mark n :: rest => read (receive n) rest | _ => None end
  | give n next => match input with supply i :: rest => if n =? i then read next rest else None | _ => None end
  | reply b next => match input with answer c :: rest => if Bool.eqb b c then read next rest else None | _ => None end
  end.
Coercion read : handler >-> Funclass.

Lemma finished_read {A} (x y:A) s t :
  read (finished x) s = Some (y,t) <-> x = y /\ s = t.
Proof. cbn. split; [intros E;injection E;auto|intros [-> ->];reflexivity]. Qed.

Lemma read_bind {A B} (h:handler A) (k:A->handler B) s y t :
  read (bind h k) s = Some (y,t) <->
  exists x rest, read h s = Some (x,rest) /\ read (k x) rest = Some (y,t).
Proof.
  revert s. induction h as [x| |recv IH|n next IH|b next IH]; intros s; cbn.
  - split; [eauto|intros (z & r & E & H);injection E as <- <-;exact H].
  - split; [discriminate|intros (? & ? & E & _);discriminate].
  - destruct s as [|[n|n|b] s];try apply IH; split; intros H; try discriminate; destruct H as (? & ? & E & _); discriminate.
  - destruct s as [|[i|i|b] s];try destruct (n=?i);try apply IH;
      split; intros H; try discriminate; destruct H as (? & ? & E & _); discriminate.
  - destruct s as [|[i|i|c] s];try destruct (Bool.eqb b c);try apply IH;
      split; intros H; try discriminate; destruct H as (? & ? & E & _); discriminate.
Qed.

Lemma read_event {A} (h:handler A) a s x t :
  read h (a::s)=Some (x,t) ->
  (exists h', advances h a h' /\ read h' s=Some(x,t)) \/
  (h=finished x /\ t=a::s).
Proof.
  destruct h as [y| |recv|n next|b next];cbn.
  - intros E;injection E as -> ->;auto.
  - discriminate.
  - destruct a;try discriminate;eauto using advances.
  - destruct a as [i|i|c];try discriminate. destruct (Nat.eqb_spec n i) as [->|];try discriminate.
    eauto using advances.
  - destruct a as [i|i|c];try discriminate. destruct b,c;cbn;try discriminate;eauto using advances.
Qed.

Lemma read_advance {A} (h:handler A) a h' s : advances h a h' ->
  read h (a::s) = read h' s.
Proof. intros H;destruct H;cbn;rewrite ?Nat.eqb_refl;try destruct b;reflexivity. Qed.

Lemma external_append s k m t n : external s k m t n ->
  forall u, external (s++u) k m (t++u) n.
Proof. induction 1;cbn;intros;eauto using external. Qed.

Lemma external_head s k m t n : external s k m t n ->
  (s=t /\ external [] k m [] n) \/
  exists a, s=a::t /\ external [a] k m [] n.
Proof.
  induction 1; eauto using external.
  destruct IHexternal as [[-> K]|(a & -> & K)];eauto using external.
Qed.

Definition expect {A} n (next:handler A) :=
  hear (fun i => if n =? i then next else refuse).

Fixpoint exact_word {A} (pre:tape) (next:handler A) : handler A :=
  match pre with
  | [] => next
  | mark n :: rest => expect n (exact_word rest next)
  | supply n :: rest => give n (exact_word rest next)
  | answer b :: rest => reply b (exact_word rest next)
  end.

Lemma exact_spec {A} pre (k:handler A) input a tail :
  (exact_word pre k) input=Some(a,tail) <->
  exists rest, input=pre++rest /\ k rest=Some(a,tail).
Proof.
  revert input. induction pre as [|e pre IH];intros input;cbn.
  - split;[eauto|intros (r & -> & H);exact H].
  - destruct e as [i|i|c], input as [|[j|j|d] input];cbn [exact_word expect read];
      try solve [split;[discriminate|intros (r & E & _);discriminate]].
    all: try destruct (Nat.eqb_spec i j) as [->|N];try destruct c,d;cbn;
      try solve [split;[discriminate|intros (r & E & _);congruence]].
    all: rewrite IH;split;intros (r & E & H);exists r;split;congruence.
Qed.
