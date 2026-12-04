(* The representation-independence elimination for the existing native
   existential package, at an arbitrary admissible answer relation.
   The label relates the two private representation names; the fields
   can have arbitrary native types and may contain higher-order code. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests Erase.
From Revive.FreshParam.Codex.Bridge Require Import Stacks WrapperSubst.
From Revive.FreshParam.Codex.Operational Require Import Approximants FreshStacks.
From Revive.FreshParam.Codexv2.Research.Target Require Import PayloadSyntax Existential.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import Private StableRelations.
Import ListNotations.
Definition apply_at k A i x := App (App (TAppV (Force k) A) (VName i)) x.
Lemma consume_run h A k x : steps h (consume (Force k) A x) (h++[A]) (apply_at k A (length h) x).
Proof.
 unfold consume,application,apply_at. eapply St_step;[apply S_App,S_New|].
 unfold vsubst1;cbn [subst_cm subst_vl subst_vty scons ren_cm].
 rewrite renSubst_vl instId'_vty. erewrite idSubst_vl;[constructor|..];intros;reflexivity.
Qed.
Lemma package_run ζ V A x Q k h :
 let A':=subst_vty (WrapperSubst.tv ζ) (WrapperSubst.tc ζ) A in
 steps h (invoke (comp ζ (pack V A x)) Q k) (h++[A']) (apply_at k A' (length h) (value ζ x)).
Proof.
 cbn zeta. pose proof (pure_steps_state h _ _ (open_package ζ V A x Q k)) as E.
 eapply steps_trans;[exact E|apply consume_run].
Qed.
Section theorem.
Context {label:Type} (Q Q':cty) (P:family label) (A:admissible Q Q' P).
Context (representation:world label -> vl->vl->Prop).
Definition client w T T' r k l := forall u,future label w u -> forall i j,
 registered label u T T' r i j -> forall x y,representation u x y ->
 P u (apply_at k T i x) (apply_at l T' j y).
Theorem package_elimination w V T T' r x y k l ζ ξ :
 let repL:=subst_vty (WrapperSubst.tv ζ) (WrapperSubst.tc ζ) T in
 let repR:=subst_vty (WrapperSubst.tv ξ) (WrapperSubst.tc ξ) T' in
 (forall u,future label w u -> representation u (value ζ x) (value ξ y)) ->
 client w repL repR r k l ->
 P w (invoke (comp ζ (pack V T x)) Q k) (invoke (comp ξ (pack V T' y)) Q' l).
Proof.
 cbn zeta;intros Fields Client.
 apply (proj2 A);intros u U s t S Tt D o.
 rewrite (head_prefix _ _ _ _ (stack_steps s _ _ _ _ (package_run ζ V T x Q k (left_heap label u))) o)
         (head_prefix _ _ _ _ (stack_steps t _ _ _ _ (package_run ξ V T' y Q' l (right_heap label u))) o).
 set (TL:=subst_vty (WrapperSubst.tv ζ) (WrapperSubst.tc ζ) T).
 set (TR:=subst_vty (WrapperSubst.tv ξ) (WrapperSubst.tc ξ) T').
 set (z:=push label u TL TR r).
 assert (Z:future label u z) by (apply grow,now).
 pose proof (compose _ _ _ U Z) as F.
 apply (D z Z _ _ (Client z F _ _ (push_registers label u TL TR r) _ _ (Fields z F)) o).
Qed.
End theorem.
Print Assumptions package_elimination.
Definition ground {label} : family label := fun w m n=>forall u,future label w u -> forall o,
 reached (left_heap label u) m o <-> reached (right_heap label u) n o.
Lemma ground_admissible {label} : @admissible label TObs TObs ground.
Proof.
 split.
 - intros w u U m n Q z Z;apply Q,(compose w u z U Z).
 - intros w m n H u U o. apply (H u U [] [] (observation_stack _) (observation_stack _)).
   intros t T x y X o';exact (X t (now label t) o').
Qed.
