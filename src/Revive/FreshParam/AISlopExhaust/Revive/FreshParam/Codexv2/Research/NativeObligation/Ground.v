(* Uniform ground replacement in every typed heap observer. The actual
   computations may now contain runtime names from the starting heap. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Logic Require Marked GroundContext.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Observation.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import HeapAnswers.
Import ListNotations.
Definition val_of_event o := match o with boolean true=>Some VTru|boolean false=>Some VFls|error=>None end.
Lemma event_outcome s m o : reached s m o <-> Marked.ground_outcome s m (val_of_event o).
Proof. destruct o as [[|]|];reflexivity. Qed.
Definition included (p q:cm) := forall a b g a' b' g' s o,
 Marked.ground_outcome s (subst_cm a b g p) o -> Marked.ground_outcome s (subst_cm a' b' g' q) o.
Lemma replace_in_heap p q h F C k : heap_test [] TObs h F C k -> included p q ->
 forall o, reached h (test k (cplug C p)) o -> reached h (test k (cplug C q)) o.
Proof.
 intros [T K] I o. rewrite !event_outcome. intros [u W].
 set (c:=Halt VTru).
 assert (G:FPL ∣ h ∣ [] ⊢c test k (cplug C c):TObs).
 { eapply closed_test;[exact K|]. apply (typed_future [] h);[exists h;reflexivity|].
   apply (proj1 (plug_typed FPL [] TObs c ltac:(repeat constructor))),T. }
 eapply (Marked.trace_match c p q);[|exact W|reflexivity| |exact G].
 - intros s m x y e A U H. destruct A;[eapply I;exact H|..];
    inversion U;subst;match goal with
      J:Marked.active _ _ _ _ _ _, X:FPL ∣ _ ∣ [] ⊢c _:_ |- _ =>
      discriminate (GroundContext.ground_active_type _ _ _ _ _ J _ _ X) end.
 - eapply Marked.mark_vsubst1;[apply (proj2 (Marked.mark_refl c p q))|].
   apply Marked.mv_thunk,(proj1 (Marked.mark_context c p q)).
Qed.
Theorem ground_heap p q w : included p q -> included q p -> equal_at [] TObs p q w.
Proof. intros L R u U F C k [H _] o;split;apply (replace_in_heap _ _ _ _ _ _ H);assumption. Qed.
