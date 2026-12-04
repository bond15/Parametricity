(* Finite tests for inspecting names. A test chooses its nesting in advance.
   It hears the identifiers emitted by the program and supplies a reply at
   each request. The interaction contains neither type witnesses nor payloads. *)
From Stdlib Require Import List PeanoNat.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Addresses Bidirectional.
From Revive.FreshParam.codexClean2.Interaction Require Import Packets Handler.
From Revive.FreshParam.codexClean2.Interaction Require Protocol.
From Revive.FreshParam.codexClean2.Target Require Import Commands.
From Revive.FreshParam.codexClean2.Rendezvous Require Export Exchange Tree.
Import ListNotations.

Inductive test :=
| stop
| allocate (rest:test)
| mismatch (rest:test)
| rendezvous (save:side) (replay rest:test).

Fixpoint erase t := match t with
| Tree.finish => stop
| Tree.allocate _ r => allocate (erase r)
| Tree.mismatch _ _ r => mismatch (erase r)
| Tree.save_value _ _ mid _ r => rendezvous value_side (erase mid) (erase r)
| Tree.save_receiver _ _ _ mid r => rendezvous receiver_side (erase mid) (erase r)
end.

Fixpoint run (p:test) (x:frontier) : reader frontier :=
 match p with
 | stop=>pure x
 | allocate rest=>
    let i:=Monitor.extent (position x) in
    bind (make (physical i (length (births x)))) (fun _=>run rest (install_at x i (position x)))
 | mismatch rest=>bind decline (fun _=>run rest (after (position x) (births x)))
 | rendezvous h nested rest=>
    bind (enter h x) (fun '(p,y)=>
    bind (run nested y) (fun z=>
      if tick (position z) =? tick (position x) then
        bind (return_to h p) (fun _=>run rest (after (resumed h (position x) (position z)) (births z)))
      else refuse))
 end.

Definition new_tree h s r p nested again rest := match h with
 | value_side => Tree.save_value s p nested again rest
 | receiver_side => Tree.save_receiver s r p nested rest end.
Lemma erase_new h s r p nested again rest :
 erase (new_tree h s r p nested again rest)=rendezvous h (erase nested) (erase rest).
Proof. destruct h;reflexivity. Qed.
Lemma flatten_new h s r p nested again rest :
 flatten (new_tree h s r p nested again rest)=open_side h s r p::flatten nested++close_side h p again::flatten rest.
Proof. destruct h;reflexivity. Qed.
Definition initial := Frontier (Point 0 0) [].

Definition passes p m o := Protocol.runs Protocol.handling (run p initial) m o.

Lemma passing_transcript p m o :
  passes p m o <-> exists s z, (run p initial) s=Some(z,[]) /\ observes s m o.
Proof.
  unfold passes;rewrite Protocol.transcript;setoid_rewrite Protocol.handling_exact;firstorder.
Qed.

Definition accepts t := match run (erase t) initial (feed (flatten t) []) with
 | Some (_,[]) => true | _=>false end.
