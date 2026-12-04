(* The dictionary used to interpret native allocation in the PL model. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam.codexClean.ScriptReplay Require Export Protocol Twin.
From Revive.FreshParam.codexClean.ScriptReplay Require Import Effects ControlTyped Soundness.
From Revive.FreshParam Require Import Derived.
Import ListNotations.
Definition opt A := Dictionary.option_of A.
Definition kv A := TProd (TU (TArr A (FTy guard))) (TU (TArr guard (opt A))).
Definition gen := TU (TAllV (FTy (kv (var_vty 0)))).
Definition actual := Twin.actual.
Lemma actual_typed η : vdom (Model.tPV (semV gen) η) actual.
Proof. apply Twin.actual_typed. Qed.
Definition local_generator := Effects.call actual.
Definition call3 f a b c := UApp (call2 f a b) c.
Lemma local_pure k m n : m ⤳ n -> forall s o, observes s (plug k m) o <-> observes s (plug k n) o.
Proof. intros H s o;exact (pure_prefix _ _ (plug_step k _ _ H) (s,o)). Qed.
Definition empty (i:nat) (v:uv) := False.
