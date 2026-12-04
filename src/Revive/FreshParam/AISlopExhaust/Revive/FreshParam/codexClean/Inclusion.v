(* Every value and computation of the source language is a native term. *)
From Revive.FreshParam Require Import Typing.

Lemma embed_typed :
  (forall S Γ x A, PL ∣ S ∣ Γ ⊢v x : A -> FPL ∣ S ∣ Γ ⊢v x : A) /\
  (forall S Γ m B, PL ∣ S ∣ Γ ⊢c m : B -> FPL ∣ S ∣ Γ ⊢c m : B).
Proof. apply typed_ind; intros; try discriminate; econstructor; eauto; exact I. Qed.

