(* The observation-indexed modality has a model using only ordinary FPL
   evaluation. An observer may already carry names; its entire experiment
   must be typable in the heap in which it runs. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Safety.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import Testing Staging Support.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Observation.
From Revive.FreshParam.Codexv2.Research.Obstructions Require Import LogicalTags.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import Definable.
Import ListNotations.

Definition test_at G B m n w F C k :=
 heap_test G B w F C k /\
 FPL ∣ w ∣ [] ⊢c cplug C m:F /\ FPL ∣ w ∣ [] ⊢c cplug C n:F.
Definition equal_at G B m n w :=
 forall u,LogicalTags.future w u -> forall F C k,test_at G B m n u F C k ->
 forall o,reached u (test k (cplug C m)) o <-> reached u (test k (cplug C n)) o.
Lemma equal_grows G B m n : growing (equal_at G B m n).
Proof. intros w u W E z Z;apply E,(future_trans w u z W Z). Qed.
Lemma typed_future w u G m B :
 LogicalTags.future w u -> FPL ∣ w ∣ G ⊢c m:B -> FPL ∣ u ∣ G ⊢c m:B.
Proof. intros [tail ->] T;apply (proj2 (typed_store FPL)),T. Qed.
Lemma test_future G B m n w u F C k :
 LogicalTags.future w u -> test_at G B m n w F C k -> test_at G B m n u F C k.
Proof. intros U [[T K] [M N]];repeat split;auto;eapply typed_future;eassumption. Qed.
Lemma closed_test w B k m :
 FPL ∣ w ∣ [TU B] ⊢c k:TObs -> FPL ∣ w ∣ [] ⊢c m:B ->
 FPL ∣ w ∣ [] ⊢c test k m:TObs.
Proof. intros K M;eapply typed_vsubst1;[exact K|constructor;exact M]. Qed.

Lemma typed_garbage w tail m B : FPL ∣ w ∣ [] ⊢c m:B ->
 forall o,reached w m o <-> reached (w++tail) m o.
Proof.
 intro T. assert (S:supported_c w m).
 { rewrite <-(instId'_cm m). apply (proj2 fpl_support _ _ _ _ T);[lia|intros i H;simpl in H;lia]. }
 pose proof (garbage w (w++tail) m ltac:(rewrite length_app;lia) S) as E.
 intros [[|]|];[apply (E Replay.yes)|apply (E Replay.no)|apply (E Replay.error)].
Qed.
Theorem empty_contextual G B m n :
 FPL ∣ [] ∣ G ⊢c m:B -> FPL ∣ [] ∣ G ⊢c n:B ->
 (equal_at G B m n [] <-> ctx_equiv FPL G m n B).
Proof.
 intros M N. rewrite contextual_iff_heap_tests by assumption;split.
 - intros E w F C k H o. apply (E w ltac:(exists w;reflexivity) F C k);split;[exact H|].
   destruct H as [T K]. assert (W:LogicalTags.future [] w) by (exists w;reflexivity).
   split;[exact (typed_future _ _ _ _ _ W (proj1 (plug_typed _ _ _ _ M) _ _ _ T))|
          exact (typed_future _ _ _ _ _ W (proj1 (plug_typed _ _ _ _ N) _ _ _ T))].
 - intros E w U F C k [H _];exact (E w F C k H).
Qed.

(* Descent tests at u first; an old test program still runs at u+A.
   No assumption is made about the code of a freshly added observer. *)
Theorem equation_descends G B m n w A :
 (forall u,LogicalTags.future w u -> has_case A u -> equal_at G B m n u) ->
 equal_at G B m n w.
Proof.
 intros E u U F C k T o.
 assert (Z:LogicalTags.future u (u++[A])) by (exists [A];reflexivity).
 specialize (E _ (future_trans w u _ U Z) (allocated_case u A)
    _ (future_id _) F C k (test_future _ _ _ _ _ _ _ _ _ Z T) o).
 destruct T as [[_ K] [M N]].
 now rewrite (typed_garbage u [A] _ _ (closed_test _ _ _ _ K M) o),
             (typed_garbage u [A] _ _ (closed_test _ _ _ _ K N) o).
Qed.
Definition modal (Q:proposition) w :=
 forall u,LogicalTags.future w u ->
 forall G B m n,implication Q (equal_at G B m n) u -> equal_at G B m n u.
Definition guarded A (Q:proposition) w :=
 forall u,LogicalTags.future w u -> has_case A u -> Q u.
Theorem semantic_fresh A Q w : guarded A Q w -> modal Q w.
Proof.
 intros P u U G B m n K;eapply (equation_descends _ _ _ _ _ A).
 intros v V T;apply K;[exact V|apply (P v (future_trans w u v U V) T)].
Qed.
Theorem semantic_stability G B m n w :
 modal (equal_at G B m n) w <-> equal_at G B m n w.
Proof.
 split.
 - intro J;apply (J w (future_id w) G B m n);unfold implication;auto.
 - intros E u U G' B' m' n' K;apply K;[apply future_id|apply (equal_grows _ _ _ _ _ _ U E)].
Qed.
Theorem existence_is_observational a d :
 modal (truth some_name a d) [] /\ ~truth some_name a d [].
Proof.
 split;[apply (semantic_fresh TBool);intros u U X;apply represented;now exists TBool|apply empty_false].
Qed.
Print Assumptions empty_contextual.
Print Assumptions equation_descends.
Print Assumptions semantic_fresh.
Print Assumptions existence_is_observational.
