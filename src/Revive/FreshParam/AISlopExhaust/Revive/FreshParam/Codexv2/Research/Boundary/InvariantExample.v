(* A definable, typed FPL observation can distinguish an implementation
   from its boundary projection. Such an observation fails precisely the
   extensionality obligation on public higher-order predicates. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLRules Translate CtxEquiv OblTests.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import
 Kernel OpenFusion PublicPredicates ProgramPredicates RawFixed.
Import ListNotations.
Definition raw := translated [] kind source source_typed.
Definition guarded := wrap [] kind raw.
Definition test (p:programs [] (trC kind)) : Prop :=
 halts (cplug ask (proj1_sig p)) VTru.
Lemma same_observable_class : @same (public (interface [] kind (Forall_nil _) eq_refl)) raw guarded.
Proof. apply public_equality,ctx_equiv_sym,Kernel.sound,open_wrapper_idempotent;[constructor|reflexivity|exact (proj2_sig raw)]. Qed.
Theorem native_observation_not_invariant :
 ~ oblivious [] kind (Forall_nil _) eq_refl test.
Proof.
 intro O;pose proof (proj1 (O raw guarded same_observable_class)) as E.
 destruct raw_answers as [R W];apply E in R;discriminate (halts_det _ _ _ R W).
Qed.
Print Assumptions native_observation_not_invariant.
