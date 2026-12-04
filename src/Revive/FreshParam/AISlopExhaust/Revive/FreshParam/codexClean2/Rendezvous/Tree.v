(* A successful match saves one side at a fresh incarnation of its key.
   The subtree replays from that allocation to the same inspection.
   The opposite method then consumes precisely the incarnation just saved. *)
From Stdlib Require Import List.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Bidirectional.
From Revive.FreshParam.codexClean2.Rendezvous Require Export Path.
Import ListNotations.

Inductive tree :=
| finish
| allocate (fresh:nat) (rest:tree)
| mismatch (from into:nat) (rest:tree)
| save_value (from fresh:nat) (replay:tree) (from_again:nat) (rest:tree)
| save_receiver (from into fresh:nat) (replay rest:tree).

Fixpoint flatten t : list Label.packet :=
  match t with
  | finish => []
  | allocate p t => Label.create p :: flatten t
  | mismatch s r t => Label.miss s r :: flatten t
  | save_value s p inside s' t => Label.push s p :: flatten inside ++ Label.deliver s' p :: flatten t
  | save_receiver s r p inside t => Label.pull s r p :: flatten inside ++ Label.take p :: flatten t
  end.

Fixpoint follow t u := match t with
  | finish => u
  | allocate p t => allocate p (follow t u)
  | mismatch s r t => mismatch s r (follow t u)
  | save_value s p inside r t => save_value s p inside r (follow t u)
  | save_receiver s r p inside t => save_receiver s r p inside (follow t u)
  end.
Lemma flatten_follow t u : flatten (follow t u) = flatten t ++ flatten u.
Proof. induction t;cbn;rewrite ?IHt, ?IHt2, <-?app_assoc;reflexivity. Qed.
