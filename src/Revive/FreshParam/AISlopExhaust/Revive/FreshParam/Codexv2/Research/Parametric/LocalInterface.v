(* A universal property for a single fresh binder, at an arbitrary native
   body type B. All equations here are derivations in the native kernel. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Universal Congruence.
From Revive.FreshParam.Codexv2.Research.Parametric Require Local.
Import ListNotations.

Definition export m := all_adapter false true m.
Definition protect f := export (Local.seal f).
Lemma literal_import f : Local.seal f=all_adapter true false f.
Proof. reflexivity. Qed.
Lemma export_typed Γ B m : FPL ∣ [] ∣ Γ ⊢c m:TAllV B -> FPL ∣ [] ∣ Γ ⊢c export m:all_type true B.
Proof. exact (all_adapter_typed false true Γ m B). Qed.
Lemma import_respects Γ B f g : equation Γ (all_type true B) f g ->
 equation Γ (TAllV B) (Local.seal f) (Local.seal g).
Proof. intro E;change (equation Γ (all_type false B) (all_adapter true false f) (all_adapter true false g)).
 apply (abstract_congruence false Γ B);exact (elim_respects true false Γ B f g E). Qed.
Lemma export_respects Γ B m n : equation Γ (TAllV B) m n ->
 equation Γ (all_type true B) (export m) (export n).
Proof. intro E;apply (abstract_congruence true Γ B);exact (elim_respects false true Γ B m n E). Qed.
Lemma retract Γ B m : FPL ∣ [] ∣ Γ ⊢c m:TAllV B -> equation Γ (TAllV B) (Local.seal (export m)) m.
Proof. apply universal_retraction. Qed.
Theorem protect_twice Γ B f : FPL ∣ [] ∣ Γ ⊢c f:all_type true B ->
 equation Γ (all_type true B) (protect (protect f)) (protect f).
Proof. intro F;apply export_respects,retract,Local.seal_typed,F. Qed.
Theorem same_import Γ B f g : FPL ∣ [] ∣ Γ ⊢c f:all_type true B -> FPL ∣ [] ∣ Γ ⊢c g:all_type true B ->
 (equation Γ (TAllV B) (Local.seal f) (Local.seal g) <->
  equation Γ (all_type true B) (protect f) (protect g)).
Proof.
 intros F G;split;[apply export_respects|intro E].
 eapply transitivity_rule;[apply symmetry_rule,retract,Local.seal_typed,F|].
 eapply transitivity_rule;[exact (import_respects _ _ _ _ E)|apply retract,Local.seal_typed,G].
Qed.

(* Every observation invariant under protecting its keyed argument factors
   uniquely through the ordinary public interface. Uniqueness is pointwise
   on well-typed terms, so functional extensionality is unnecessary. *)
Definition respects Γ B {Y:Type} (f:cm->Y) := forall m n,equation Γ B m n -> f m=f n.
Theorem universal_property Γ B (Y:Type) (observe:cm->Y) :
 respects Γ (all_type true B) observe ->
 (forall f,FPL ∣ [] ∣ Γ ⊢c f:all_type true B -> observe (protect f)=observe f) ->
 exists h:cm->Y,
 respects Γ (TAllV B) h /\
 (forall f,FPL ∣ [] ∣ Γ ⊢c f:all_type true B -> h (Local.seal f)=observe f) /\
 (forall k:cm->Y,respects Γ (TAllV B) k ->
   (forall f,FPL ∣ [] ∣ Γ ⊢c f:all_type true B -> k (Local.seal f)=observe f) ->
   forall m,FPL ∣ [] ∣ Γ ⊢c m:TAllV B -> k m=h m).
Proof.
 intros O P;exists (fun m=>observe (export m));split.
 - intros m n D;apply O,export_respects,D.
 - split;[exact P|]. intros k K E m M.
   transitivity (k (Local.seal (export m)));[symmetry;apply K,retract,M|apply E,export_typed,M].
Qed.
Print Assumptions same_import.
Print Assumptions universal_property.
