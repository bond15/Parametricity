(* External reading of the quantified interface guards, using the native
   definition of contextual equivalence. This interprets the guards and
   their witnesses. It does not interpret arbitrary FPL assertions. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLRules Derived Translate CtxEquiv.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import
 Kernel Patterns Values Congruence Fusion Retraction Positive PositiveGraph LogicalGraph NativeGraph.
Import ListNotations.

Definition carrier A := { v : vl | [] ⊢Fv v:A }.
Definition value_graph A (z:carrier (trV A)) (x:carrier A) : Prop :=
 ctx_equiv FPL [] (return_map true false A (proj1_sig z)) (ret A (proj1_sig x)) (FTy A).
Definition private_equiv A (x y:carrier A) : Prop :=
 ctx_equiv FPL [] (ret A (proj1_sig x)) (ret A (proj1_sig y)) (FTy A).

Definition shape_private A (v:carrier A) : shaped A (proj1_sig v) :=
 atom_value [] A (proj1_sig v) (Forall_nil _) (proj2_sig v).
Definition shape_public A (v:carrier (trV A)) : shaped A (proj1_sig v) :=
 proj2 (shaped_view A true (proj1_sig v)) (shape_private (trV A) v).
Definition inject A (P:plV A=true) (x:carrier A) : carrier (trV A) :=
 exist _ (converted false true A (proj1_sig x))
   (converted_typed false true A [] _ P (shape_private A x) (proj2_sig x)).
Definition project A (P:plV A=true) (z:carrier (trV A)) : carrier A :=
 exist _ (converted true false A (proj1_sig z))
   (converted_typed true false A [] _ P (shape_public A z) (proj2_sig z)).
Lemma injection_graph A P x : value_graph A (inject A P x) x.
Proof. apply Kernel.sound,export_eq;[assumption|exact (proj2_sig x)|apply shape_private]. Qed.
Lemma projection_graph A P z : value_graph A z (project A P z).
Proof. apply Kernel.sound,import_eq;[assumption|exact (proj2_sig z)|apply shape_public]. Qed.
Theorem graph_is_projection A P z x :
 value_graph A z x <-> private_equiv A (project A P z) x.
Proof.
 split;intros E;eapply ctx_equiv_trans;[apply ctx_equiv_sym,projection_graph|exact E|apply projection_graph|exact E].
Qed.
Theorem section A P x : private_equiv A (project A P (inject A P x)) x.
Proof. apply graph_is_projection,injection_graph. Qed.

Fixpoint ordinary (t:lty) : Type := match t with
 | LProp => Prop
 | LArrV A t => carrier A -> ordinary t
 | LArrL s t => ordinary s -> ordinary t end.
Fixpoint public (t:lty) : Type := match t with
 | LProp => Prop
 | LArrV A t => carrier (trV A) -> carrier A -> public t
 | LArrL s t => public s -> ordinary s -> public t end.
Fixpoint lift (t:lty) : ordinary t -> public t := match t as u return ordinary u -> public u with
 | LProp => fun p=>p
 | LArrV A t => fun p z x=>lift t (p x)
 | LArrL s t => fun p f x=>lift t (p x) end.

(* Each input probe carries the ordinary argument and a public value or
   predicate lying over it. This recurses on the finite logical sort. *)
Fixpoint compare (t:lty) : public t -> public t -> Prop :=
 match t as u return public u -> public u -> Prop with
 | LProp => fun f g=>f <-> g
 | LArrV A t => fun f g=>forall z x,value_graph A z x -> compare t (f z x) (g z x)
 | LArrL s t => fun f g=>forall w x,compare s w (lift s x) -> compare t (f w x) (g w x)
 end.
Fixpoint relates (t:lty) : public t -> ordinary t -> Prop :=
 match t as u return public u -> ordinary u -> Prop with
 | LProp => fun f x=>f <-> x
 | LArrV A t => fun f g=>forall z x,value_graph A z x -> relates t (f z x) (g x)
 | LArrL s t => fun f g=>forall w x,relates s w x -> relates t (f w x) (g x)
 end.

Theorem graph_agreement t : forall F g,relates t F g <-> compare t F (lift t g).
Proof.
 induction t;intros F g.
 - reflexivity.
 - split;intros H z x E;apply IHt,H,E.
 - split;intros H z x E;apply IHt2,H,IHt1,E.
Qed.
Theorem reflection t : forall F,compare t F F.
Proof. induction t;cbn;intros F;[tauto|intros;apply IHt|intros;apply IHt2]. Qed.
Theorem symmetry t : forall F G,compare t F G -> compare t G F.
Proof. induction t;cbn;intros F G E;[tauto|intros z x A;apply IHt,E,A|intros z x A;apply IHt2,E,A]. Qed.
Theorem transitivity t : forall F G H,compare t F G -> compare t G H -> compare t F H.
Proof.
 induction t;cbn;intros F G H E Q;[tauto|intros z x A;apply IHt with (G z x);auto|intros z x A;apply IHt2 with (G z x);auto].
Qed.
Lemma representative t x : relates t (lift t x) x.
Proof. apply graph_agreement,reflection. Qed.
Theorem quantifier t (P:ordinary t->Prop) :
 (forall x,P x) <-> (forall x F,relates t F x -> P x).
Proof. split;intros H x;[intros F _;apply H|apply (H x (lift t x)),representative]. Qed.

Print Assumptions graph_is_projection.
Print Assumptions section.
Print Assumptions graph_agreement.
Print Assumptions quantifier.
