(* Orthogonality against paired, typed native observations. The endpoints
   may be at different types, different native stores, and different
   observation contexts. Ordinary contextual equality acts on each endpoint
   independently. A relation class still has to specify which tests it admits. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Observation.
Import ListNotations.

Record interface := Port { ambient:list vty; result:cty }.
Definition typed P m := FPL ∣ [] ∣ ambient P ⊢c m:result P.
Definition equal P m n := ctx_equiv FPL (ambient P) m n (result P).
Record observer (P:interface) := Observer {
  store:list vty; closed_result:cty; closure:cctx; body:cm;
  well_typed:heap_test (ambient P) (result P) store closed_result closure body
}.
Arguments Observer {_}.
Arguments store {_}.
Arguments closure {_}.
Arguments body {_}.
Definition sees {P} (k:observer P) m := reached (store k) (test (body k) (cplug (closure k) m)).
Definition passes {P Q} (k:observer P) (l:observer Q) m n := forall o,sees k m o <-> sees l n o.

Lemma observation_respects P (k:observer P) m m' :
 equal P m m' -> passes k k m m'.
Proof. intro E;unfold passes,sees;exact (contextual_at_heap _ _ _ _ _ _ _ _ E (well_typed _ k)). Qed.

Lemma diagonal_complete P m n :
 typed P m -> typed P n -> (equal P m n <-> forall k:observer P,passes k k m n).
Proof.
 intros M N. split;[intros E k;apply observation_respects,E|].
 intro D;apply (contextual_iff_heap_tests _ _ _ _ M N).
 intros h F C k T. exact (D (Observer h F C k T)).
Qed.

Section worlds.
Context {W:Type} (extends:W->W->Prop) (compose:forall a b c,extends a b -> extends b c -> extends a c).
Context {P Q:interface}.
Definition answers (tests:W -> observer P -> observer Q -> Prop) w m n :=
 forall u,extends w u -> forall k l,tests u k l -> passes k l m n.
Lemma answers_future tests w u m n : extends w u -> answers tests w m n -> answers tests u m n.
Proof. intros H A t T;apply A,(compose w u t H T). Qed.
Theorem answers_substitution tests w m m' n n' :
 equal P m m' -> equal Q n n' -> answers tests w m n -> answers tests w m' n'.
Proof.
 intros L R H u F k l S o.
 specialize (observation_respects _ k _ _ L o) as X.
 specialize (observation_respects _ l _ _ R o) as Y.
 specialize (H u F k l S o). unfold sees in *;tauto.
Qed.
End worlds.

Definition equality_tests P (k l:observer P) := forall m,typed P m -> passes k l m m.
Theorem identity_orthogonal P m n :
 typed P m -> typed P n ->
 (equal P m n <-> forall k l:observer P,equality_tests P k l -> passes k l m n).
Proof.
 intros M N;split.
 - intros E k l S o. transitivity (sees k n o).
   + exact (observation_respects _ k _ _ E o).
   + exact (S n N o).
 - intro F;apply (diagonal_complete _ _ _ M N). intro k;apply F;intros p _ o;reflexivity.
Qed.
Print Assumptions answers_substitution.
Print Assumptions identity_orthogonal.
