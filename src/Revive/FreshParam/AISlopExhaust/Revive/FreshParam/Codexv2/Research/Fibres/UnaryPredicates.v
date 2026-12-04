(* A unary predicate on computations is decoded by the diagonal relation
   of the archive. Composition has its own independent bottom condition. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules CtxEquiv OblTests.
From Revive.FreshParam.Codex.Bridge Require Import WrapperSubst.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import PublicPredicates ProgramPredicates.
From Revive.FreshParam.Codexv2.Research.Fibres Require Import Equalizers Admissibility Strictness.
Import ListNotations.

Definition diagonal {G B} (P:programs G B->Prop) (x y:programs G B) :=
 P x /\ @same (observations G B) x y.
Definition closed {G B} (P:programs G B->Prop) :=
 forall xs x,limit G B xs x -> (forall n,P (xs n)) -> P x.
Theorem criterion {G B} (P:programs G B->Prop) :
 adm (diagonal P) <-> P (bottom G B) /\ closed P.
Proof.
 split.
 - intros [[Base _] L];split;[exact Base|intros xs x X R].
   apply (proj1 (L xs xs x x X X (fun n=>conj (R n) (@reflex (observations G B) (xs n))))).
 - intros [Base L];split;[split;[exact Base|apply reflex]|intros xs ys x y X Y R].
   split;[exact (L xs x X (fun n=>proj1 (R n)))|
    exact (proj2 (equality_admissible G B) xs ys x y X Y (fun n=>proj2 (R n)))].
Qed.
Theorem precomposition {G B C} (P:programs G C->Prop) (k:template G B C) :
 closed P -> (adm (diagonal (fun x=>P (call k x))) <-> P (call k (bottom G B))).
Proof.
 intro L;rewrite criterion;split;[apply proj1|intro C0;split;[exact C0|]].
 intros xs x X PX;exact (L _ _ (continuous G B C k xs x X) PX).
Qed.

Definition observer_type := TArr TBool TObs.
Definition test (b:bool) : template [] observer_type TObs.
Proof.
 refine (exist _ (App (Force (var_vl 0)) (if b then VTru else VFls)) _).
 apply (T_App _ _ _ _ _ TBool);[apply T_Force,T_Var;reflexivity|destruct b;constructor].
Defined.
Definition ignores_input : template [] TObs observer_type.
Proof. refine (exist _ (Lam TBool (Halt (var_vl 0))) _);apply T_Lam;[exact I|apply T_Halt,T_Var;reflexivity]. Defined.
Definition agrees_on_booleans := equalizer [] observer_type TObs (test true) (test false).

Lemma sees_divergence b : open_cycle (proj1_sig (call (test b) (bottom [] observer_type))).
Proof.
 intros ζ;destruct b;
 [exists (App (loop observer_type) VTru)|exists (App (loop observer_type) VFls)];
 intro h;split;[apply S_App,S_Force|apply S_App,(S_Fix h _ (Force (var_vl 0)))|
                apply S_App,S_Force|apply S_App,(S_Fix h _ (Force (var_vl 0)))].
Qed.
Lemma admitted : adm (diagonal agrees_on_booleans).
Proof.
 apply (proj2 (equalizer_admissible [] observer_type TObs _ _)).
 apply same_loop;[exact (proj2_sig (call (test true) (bottom [] _)))|exact (proj2_sig (call (test false) (bottom [] _)))|
 apply sees_divergence|apply sees_divergence].
Qed.
Lemma constant_refutes : ~agrees_on_booleans (call ignores_input (bottom [] TObs)).
Proof.
 intros [_ [_ C]];destruct (C CHole (CT_Hole FPL [] TObs)) as [B _].
 assert (Y:halts (proj1_sig (call (test true) (call ignores_input (bottom [] TObs)))) VTru) by (eexists;run).
 assert (N:halts (proj1_sig (call (test false) (call ignores_input (bottom [] TObs)))) VFls) by (eexists;run).
 discriminate (halts_det _ _ _ (proj1 (B VTru) Y) N).
Qed.
Theorem unrestricted_composition_fails :
 adm (diagonal agrees_on_booleans) /\ ~adm (diagonal (fun x=>agrees_on_booleans (call ignores_input x))).
Proof. split;[apply admitted|intros [[E _] _];exact (constant_refutes E)]. Qed.
Print Assumptions precomposition.
Print Assumptions unrestricted_composition_fails.
