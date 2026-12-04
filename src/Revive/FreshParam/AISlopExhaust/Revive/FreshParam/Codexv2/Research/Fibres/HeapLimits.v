(* Orthogonality to actual paired FPL tests commutes with observational
   limits even when the tests begin at different nonempty heaps. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.Codex.Operational Require Import Approximants FreshStacks.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import ProgramPredicates.
From Revive.FreshParam.Codexv2.Research.Fibres Require Import Admissibility RelationFormers.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Observation AnswerRelations.
Import ListNotations.

Definition inhabitants (P:interface) := programs (ambient P) (result P).
Definition reads {P} (k:observer P) (m:inhabitants P) := sees k (proj1_sig m).
Definition converges {P} (xs:nat->inhabitants P) (x:inhabitants P) :=
 forall k o,reads k x o <-> exists n,reads k (xs n) o.

Lemma as_ordinary {P} (k:observer P) : exists C,
 ctx_typed FPL C (ambient P) (result P) /\
 forall m o,sees k m o <-> reached [] (cplug C m) o.
Proof.
 destruct k as [h F D k [D0 K]].
 exists (ccomp (install F h k) D);split.
 - exact (proj1 (comp_typed _ _ _ _ _ _ D0) _ _ _ (install_typed h k F K)).
 - intros m o;rewrite (proj1 (plug_comp D m));symmetry;apply head_prefix,install_steps.
Qed.
Lemma as_heap {P} C (T:ctx_typed FPL C (ambient P) (result P)) : exists k:observer P,
 forall m o,reached [] (cplug C m) o <-> sees k m o.
Proof.
 assert (K:FPL ∣ [] ∣ [TU TObs] ⊢c Force (var_vl 0):TObs) by (apply T_Force,T_Var;reflexivity).
 exists (Observer [] TObs C (Force (var_vl 0)) (conj T K)).
 intros m o;symmetry;apply head_prefix;eapply St_step;[apply S_Force|constructor].
Qed.

Theorem limits_are_heap_limits P (xs:nat->inhabitants P) x :
 limit (ambient P) (result P) xs x <-> converges xs x.
Proof.
 split.
 - intros L k o;destruct (as_ordinary k) as [C [T E]].
   unfold reads;rewrite E,(L C T o);split;intros [i N];exists i;apply E,N.
 - intros H C T o;destruct (as_heap C T) as [k E].
   rewrite E;pose proof (H k o) as L;unfold reads in L;rewrite L;split;intros [i N];exists i;apply E,N.
Qed.

Section relations.
Context {P Q:interface}.
Definition orthogonal (R:inhabitants P->inhabitants Q->Prop) (k:observer P) (l:observer Q) :=
 forall m n,R m n -> passes k l (proj1_sig m) (proj1_sig n).
Definition polar (T:observer P->observer Q->Prop) (m:inhabitants P) (n:inhabitants Q) :=
 forall k l,T k l -> passes k l (proj1_sig m) (proj1_sig n).
Definition saturate R := polar (orthogonal R).
Theorem galois R T :
 (forall m n,R m n -> polar T m n) <-> (forall k l,T k l -> orthogonal R k l).
Proof. split;[intros H k l T0 m n R0;exact (H m n R0 k l T0)|intros H m n R0 k l T0;exact (H k l T0 m n R0)]. Qed.
Lemma contains (R:inhabitants P->inhabitants Q->Prop) : forall m n,R m n -> saturate R m n.
Proof. intros m n H k l T;apply T,H. Qed.
Lemma saturation (T:observer P->observer Q->Prop) : forall m n,saturate (polar T) m n <-> polar T m n.
Proof.
 intros m n;split;[intros H k l E;apply H;intros a b F;apply F,E|apply contains].
Qed.

Theorem observation_closed T : Admissibility.closure (polar T).
Proof.
 intros xs ys x y X Y R k l E o.
 apply (proj1 (limits_are_heap_limits P xs x)) in X.
 apply (proj1 (limits_are_heap_limits Q ys y)) in Y.
 change (reads k x o <-> reads l y o);rewrite (X k o),(Y l o).
 split;intros [n N];exists n;apply (R n k l E o),N.
Qed.
Lemma observation_proper T : proper (polar T).
Proof.
 intros x x' y y' H J;split;intros R k l E o.
 - pose proof (observation_respects P k _ _ H o);pose proof (observation_respects Q l _ _ J o).
   specialize (R k l E o);tauto.
 - pose proof (observation_respects P k _ _ H o);pose proof (observation_respects Q l _ _ J o).
   specialize (R k l E o);tauto.
Qed.
Definition comp_bottom (A:interface) := bottom (ambient A) (result A).
Definition comp_error (A:interface) := err (ambient A) (result A).

(* This gives an exact two-test criterion for a class of observers to
   present a proper/pointed/admissible relation. All other clauses of
   computation relations hold for every family of typed native tests. *)
Definition represented (T:observer P->observer Q->Prop) m n := forall (k:observer P) (l:observer Q),T k l -> passes k l m n.
Theorem computation_tests T :
 computation_relation (ambient P) (result P) (ambient Q) (result Q) (represented T) <->
 (polar T (comp_bottom P) (comp_bottom Q) /\ polar T (comp_error P) (comp_error Q)).
Proof.
 split.
 - intros [E Err [B C]];split;assumption.
 - intros [B E];constructor;[apply observation_proper|exact E|split;[exact B|apply observation_closed]].
Qed.
End relations.

Theorem diagonal P (x y:inhabitants P) :
 saturate (fun m n:inhabitants P=>equal P (proj1_sig m) (proj1_sig n)) x y <->
 equal P (proj1_sig x) (proj1_sig y).
Proof.
 split;[|intro E;intros k l K;exact (K x y E)].
 intro H;apply (diagonal_complete P _ _ (proj2_sig x) (proj2_sig y));intro k.
 apply H;intros m n E;apply observation_respects,E.
Qed.

Print Assumptions limits_are_heap_limits.
Print Assumptions computation_tests.
Print Assumptions diagonal.
