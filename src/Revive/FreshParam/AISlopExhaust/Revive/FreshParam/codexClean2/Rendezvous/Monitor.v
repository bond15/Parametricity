(* Public state consists of the current inspection, the size of the logical
   heap, and each physical name's birth point. The test syntax itself records
   the pending return of a replay. *)
From Stdlib Require Import List PeanoNat.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Addresses Bidirectional.
From Revive.FreshParam.codexClean2.Rendezvous Require Export Path.
Import ListNotations.

Record point := Point { tick : nat; extent : nat }.
Record frontier := Frontier { position : point; births : list (nat*point) }.
Definition after x d := Frontier (Point (S (tick x)) (extent x)) d.
Definition fresh_point b := Point (tick b) (S (extent b)).
Definition allocate_at d p b := Frontier (fresh_point b) ((p,b)::d).
Definition install_at x i b := allocate_at (births x) (physical i (length (births x))) b.
Fixpoint birth_of (p:nat) (d:list (nat*point)) := match d with
 | []=>None | (q,b)::rest=>if p=?q then Some b else birth_of p rest end.

Inductive side := value_side | receiver_side.
Definition open_side h s r p := match h with value_side=>Label.push s p | receiver_side=>Label.pull s r p end.
Definition close_side h p s := match h with value_side=>Label.deliver s p | receiver_side=>Label.take p end.
Definition source h (s r:nat) := match h with value_side=>s | receiver_side=>r end.
Definition resumed h (a z:point) := match h with value_side=>z | receiver_side=>a end.
