(* A completed observer round determines a permitted packet. If the machine
   takes that step, its next public state agrees with the handler's result.
   Conversely, each actual step can be offered by the observer. *)
From Stdlib Require Import List.
From Revive.FreshParam.codexClean2.Interaction Require Import Handler Protocol.
Import ListNotations.

Section matching.
Context {C S P:Type}.
Variables (wire:P->tape) (offer:S->handler S->Prop) (view:C->S)
          (valid:C->Prop) (permitted:C->P->Prop) (step:C->P->C->Prop).
Record certificate := Certificate {
  decode c h pre z : valid c -> offer (view c) h -> read h pre=Some(z,[]) ->
    exists p, pre=wire p /\ permitted c p /\ forall d, step c p d -> view d=z;
  enable c p d : valid c -> step c p d ->
    exists h, offer (view c) h /\ read h (wire p)=Some(view d,[])
}.
Variable cert:certificate.

Lemma communicate c p d s : valid c -> step c p d ->
 conversation (fun _=>True) offer (view d) s ->
 conversation (fun _=>True) offer (view c) (wire p++s).
Proof.
 intros V E later;destruct(enable cert _ _ _ V E) as (h&offered&answers);eapply another;eassumption.
Qed.

(* The program may guarantee more than the invariant needed by the observer.
   Only validity of the public state is used to decode a completed round. *)
Variables (reachable:C->Prop) (seen:C->tape->Prop) (result:C->tape->Prop).
Hypotheses (valid_reached:forall c,reachable c->valid c)
 (finish:forall c,reachable c->seen c []->result c [])
 (consume:forall c p s,reachable c->permitted c p->seen c (wire p++s) ->
          exists d,step c p d /\ reachable d /\ seen d s)
 (before:forall c p d s,step c p d->result d s->result c (wire p++s)).
Theorem realize i t : conversation (fun _=>True) offer i t -> forall c,
 i=view c -> reachable c -> seen c t -> result c t.
Proof.
 induction 1 as [i _|i h pre j rest offered input later IH];intros c -> reached observed.
 - apply finish;assumption.
 - destruct(decode cert _ _ _ _ (valid_reached _ reached) offered input)
     as (p & -> & allowed & tracks).
   destruct(consume c p rest reached allowed observed) as (d & moves & reached_d & seen_d).
   eapply before;[exact moves|].
   apply (IH d);[symmetry;apply tracks,moves|exact reached_d|exact seen_d].
Qed.
End matching.

Arguments communicate {C S P wire offer view valid permitted step} cert.
Arguments realize {C S P wire offer view valid permitted step} cert {reachable seen result}.
