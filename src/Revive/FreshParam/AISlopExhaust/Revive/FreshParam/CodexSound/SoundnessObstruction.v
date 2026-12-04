(* Full abstraction of the proposed model is unnecessary for the refutation.
   Only one direction of adequacy at Boolean halts is used. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.CodexSound Require Import PrintedObs.
Import ListNotations.

Section ProposedModel.
Variable thunk_equal bool_equal : vl -> vl -> Prop.
Variable computation_equal : cm -> cm -> Prop.

Definition ground_relation m n :=
  exists b c,
    FPL ∣ [] ∣ [] ⊢v b:TBool /\ FPL ∣ [] ∣ [] ⊢v c:TBool /\
    computation_equal m (Halt b) /\ computation_equal n (Halt c) /\ bool_equal b c.

Definition identity_at_thunk_obs :=
  forall u v, FPL ∣ [] ∣ [] ⊢v u:TU TObs -> FPL ∣ [] ∣ [] ⊢v v:TU TObs ->
    (thunk_equal u v <-> ground_relation (Force u) (Force v)).

Theorem no_observationally_sound_model :
  (forall u, FPL ∣ [] ∣ [] ⊢v u:TU TObs -> thunk_equal u u) ->
  identity_at_thunk_obs ->
  (forall m b, FPL ∣ [] ∣ [] ⊢c m:TObs -> FPL ∣ [] ∣ [] ⊢v b:TBool ->
    computation_equal m (Halt b) -> halts m b) ->
  False.
Proof.
  intros Refl IEP Adequacy.
  assert (T : FPL ∣ [] ∣ [] ⊢v VThunk spin : TU TObs) by repeat constructor.
  destruct (proj1 (IEP _ _ T T) (Refl _ T)) as (b & c & B & _ & E & _).
  apply (spin_cannot_halt b).
  apply (Adequacy unfolding b); [apply T_Force; exact T | exact B | exact E].
Qed.
End ProposedModel.
Print Assumptions no_observationally_sound_model.
