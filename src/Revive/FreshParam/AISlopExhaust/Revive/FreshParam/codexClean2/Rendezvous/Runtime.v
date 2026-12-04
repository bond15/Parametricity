(* One observer for all programs. Its private memory contains the allocation
   points and the incarnations at which one party was saved. A saved method
   can be resumed when the opposite method supplies that incarnation at the
   original inspection. The memory contains neither values nor functions. *)
From Stdlib Require Import List PeanoNat.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Addresses Bidirectional.
From Revive.FreshParam.codexClean2.Interaction Require Import Handler Protocol.
From Revive.FreshParam.codexClean2.Rendezvous Require Export Exchange.
Import ListNotations.

Record saved := Saved { party : side; incarnation : nat; where_saved : point }.
Record memory := Memory { current : frontier; available : list saved }.
Definition empty := Memory (Frontier (Point 0 0) []) [].
Definition next_key x := physical (extent (position x)) (length (births x)).

Definition update {A} (h:handler A) (next:A->memory) := bind h (fun a=>pure (next a)).
Lemma update_read {A} (h:handler A) next pre m :
 read (update h next) pre=Some(m,[]) <->
 exists a, read h pre=Some(a,[]) /\ next a=m.
Proof.
 unfold update;rewrite bind_spec;split.
 - intros (a & rest & finished & answer);apply pure_spec in answer as [value residual];subst m rest;eauto.
 - intros (a & finished & <-);exists a,[];auto.
Qed.

Definition fresh m := let x:=current m in
  update (make (next_key x)) (fun _=>Memory (install_at x (extent (position x)) (position x)) (available m)).
Definition failed_cast m := let x:=current m in
  update decline (fun _=>Memory (after (position x) (births x)) (available m)).
Definition save h m := let x:=current m in
  update (enter h x) (fun '(p,y)=>Memory y (Saved h p (position x)::available m)).
Definition resume t m := let x:=current m in
  update (return_to (party t) (incarnation t)) (fun _=>
    Memory (after (resumed (party t) (where_saved t) (position x)) (births x)) (available m)).

Inductive offer (m:memory) : handler memory -> Prop :=
| allocates : offer m (fresh m)
| declines : offer m (failed_cast m)
| saves h : offer m (save h m)
| resumes t : In t (available m) -> tick (where_saved t)=tick (position (current m)) ->
    offer m (resume t m).

Definition observer := rounds (fun _:memory=>True) offer.
Definition observes m o := runs observer (ready empty) m o.

