(* Link a locally certified component into any native FPL context.
   Pairwise components can be linked without requiring the context to be
   a source context or the plug-ins to have PL syntax. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codex.ScriptReplay Require Import TypedInterface.
From Revive.FreshParam.Codexv2.Research.Consequence Require Import Operations.
Import ListNotations.

Definition computations Γ B m n :=
 exists p q, output (backend Γ) (convertC B) p q /\ component Γ B m p /\ component Γ B n q.
Definition values Γ A v w :=
 exists p q, input (backend Γ) (convertV A) p q /\
 (lowerV (compiler_env Γ) v p /\ FPL ∣ [] ∣ backend Γ ⊢v p : convertV A) /\
 (lowerV (compiler_env Γ) w q /\ FPL ∣ [] ∣ backend Γ ⊢v q : convertV A).
Lemma same_v Γ x A : FPL ∣ [] ∣ Γ ⊢v x : A -> values Γ A x x.
Proof.
 intro T;destruct (basic_value _ _ _ T) as (p & L & P).
 exists p,p;split;[apply (proj1 self _ _ _ _ P eq_refl)|auto].
Qed.
Lemma same_c Γ x B : FPL ∣ [] ∣ Γ ⊢c x : B -> computations Γ B x x.
Proof.
 intro T;destruct (basic_computation _ _ _ T) as (p & L & P).
 exists p,p;split;[apply (proj2 self _ _ _ _ P eq_refl)|split;split;assumption].
Qed.

Lemma input_self Γ A v : FPL ∣ [] ∣ Γ ⊢v v : A -> input Γ A v v.
Proof. intro T;apply (proj1 self _ _ _ _ T eq_refl). Qed.
Lemma output_self Γ B m : FPL ∣ [] ∣ Γ ⊢c m : B -> output Γ B m m.
Proof. intro T;apply (proj2 self _ _ _ _ T eq_refl). Qed.
Lemma generator_self Γ : input (backend Γ) generator (allocator (compiler_env Γ)) (allocator (compiler_env Γ)).
Proof. apply input_self,(proj1 (backend_ok Γ)). Qed.

Create HintDb certificate.
Local Hint Resolve input_self output_self generator_self : certificate.
Local Hint Constructors lowerC lowerV vtyped ctyped : certificate.
Local Hint Resolve pack_typed dispatch_typed generate_typed : certificate.
Local Hint Resolve pair thunk force lam app types vinst_rule ctypes cinst_rule
 choose_branch unpack halt fixpoint pack_rule dispatch_rule generate_rule : certificate.
Local Hint Resolve convert_vinst convert_cinst : certificate.

Ltac collect :=
 repeat match goal with
 | T:FPL ∣ [] ∣ _ ⊢v _:_ |- _ => let H:=fresh "Val" in pose proof (same_v _ _ _ T) as H;clear T
 | T:FPL ∣ [] ∣ _ ⊢c _:_ |- _ => let H:=fresh "Comp" in pose proof (same_c _ _ _ T) as H;clear T
 end;
 repeat match goal with
 | H:computations _ _ _ _ |- _ => destruct H as (? & ? & ? & [? ?] & [? ?])
 | H:values _ _ _ _ |- _ => destruct H as (? & ? & ? & [? ?] & [? ?])
 end;
 unfold supplies in *;
 cbn [cplug vplug] in *;
 unfold computations,values,component,supplies;
 cbn [convertC convertV];
 rewrite ?convert_vinst,?convert_cinst in *.

Ltac binders :=
 repeat first [ rewrite scope_env_V | rewrite scope_env_C | rewrite scope_env_wk |
                 rewrite backend_V | rewrite backend_C ].
Ltac lower_side := first [assumption | econstructor;binders;assumption].
Ltac type_side := first [solve [apply generate_typed;[apply (proj1 (backend_ok _))|assumption]] | solve [eauto 5 using T_App,pack_typed,dispatch_typed,generate_typed] |
                              solve [econstructor;binders;eauto 4 with certificate] ].
Ltac semantics := first [assumption | solve [eauto 4 with certificate] |
                         solve [apply types;rewrite backend_V;assumption] |
                         solve [apply ctypes;rewrite backend_C;assumption]].

Theorem contexts Γ B m n : computations Γ B m n ->
 (forall C Δ D, FPL ∣ Γ ⊢ B ⇝c C : Δ ⊢ D -> computations Δ D (cplug C m) (cplug C n)) /\
 (forall C Δ A, FPL ∣ Γ ⊢ B ⇝v C : Δ ⊢ A -> values Δ A (vplug C m) (vplug C n)).
Proof.
 intro E. apply ctx_typed_ind;intros;[exact E|..];clear E.
 all:collect;do 2 eexists; split;[shelve|split;split];first [solve [lower_side]|solve [type_side]].
 Unshelve. all:first [solve [apply dispatch_rule;first [assumption|apply input_self;assumption|apply output_self;assumption]]|semantics].
Qed.
Print Assumptions contexts.
