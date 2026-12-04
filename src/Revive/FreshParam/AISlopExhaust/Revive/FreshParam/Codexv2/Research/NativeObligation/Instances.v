(* Direct instances of the typed-spine theorem for CBPV function and
   universal types. The domain relation of a function may concern
   arbitrary higher-order native values. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Safety.
From Revive.FreshParam.Codex.Operational Require Import FreshStacks.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import Private StableRelations.
Import ListNotations.
Section formers.
Context {label:Type}.
Local Notation W := (world label).
Local Notation fam := (family label).
Local Notation successor := (future label).
Lemma pointwise B C (P Q:fam) :
 (forall w x y,P w x y <-> Q w x y) -> admissible B C P -> admissible B C Q.
Proof.
 intros E [G H];split.
 - intros w u U x y Q0;apply E,(G w u U x y),E,Q0.
 - intros w x y S;apply E,H;intros u U k l K J V;apply S;try assumption.
   intros t T p q Q0;apply (V t T p q),E,Q0.
Qed.
Section functions.
Context (A A':vty) (B B':cty) (V:W->vl->vl->Prop) (P:fam).
Definition arrow : fam := fun w p q=>forall u,successor w u -> forall x y,V u x y ->
 P u (App p x) (App q y).
Lemma arrow_admissible :
 (forall w u,successor w u -> forall x y,V w x y -> V u x y) ->
 (forall w x y,V w x y -> FPL ∣ left_heap label w ∣ [] ⊢v x:A /\ FPL ∣ right_heap label w ∣ [] ⊢v y:A') ->
 admissible B B' P -> admissible (TArr A B) (TArr A' B') arrow.
Proof.
 intros Push T C.
 let G:=constr:(fun (w:W) (i:vl*vl)=>V w (fst i) (snd i)) in
 pose proof (quantified_closed G (fun i=>[argument (fst i)]) (fun i=>[argument (snd i)])
   (fun _=>B) (fun _=>B') (fun _=>P) (TArr A B) (TArr A' B')
   ltac:(intros w u F [x y];apply Push,F)
   ltac:(intros w [x y] J;destruct (T w x y J);split;eapply arg;[eassumption|constructor|eassumption|constructor])
   (fun _=>C)) as Q.
 eapply pointwise;[|exact Q]. intros w p q;split.
 - intros F u U x y Vxy;apply (F u U (x,y) Vxy).
 - intros F u U [x y] Vxy;apply (F u U x y Vxy).
Qed.
End functions.
Section universals.
Context {I:Type} (permit:W->I->Prop).
Hypothesis permits_future : forall w u,successor w u -> forall i,permit w i -> permit u i.
Variables (P:I->fam) (B B':cty).
Theorem computation_universal (A A':I->cty) :
 (forall i,admissible (cinst B (A i)) (cinst B' (A' i)) (P i)) ->
 admissible (TAllC B) (TAllC B')
   (fun w p q=>forall u,successor w u -> forall i,permit u i ->
      P i u (TAppC p (A i)) (TAppC q (A' i))).
Proof.
 intro T;apply (quantified_closed permit (fun i=>[comp_type (A i)]) (fun i=>[comp_type (A' i)])
   (fun i=>cinst B (A i)) (fun i=>cinst B' (A' i)) P (TAllC B) (TAllC B'));
 [apply permits_future|intros;split;apply tc,done|apply T].
Qed.
Theorem value_universal (A A':I->vty) :
 (forall i,admissible (vinst B (A i)) (vinst B' (A' i)) (P i)) ->
 admissible (TAllV B) (TAllV B')
   (fun w p q=>forall u,successor w u -> forall i,permit u i ->
      P i u (TAppV p (A i)) (TAppV q (A' i))).
Proof.
 intro T;apply (quantified_closed permit (fun i=>[value_type (A i)]) (fun i=>[value_type (A' i)])
   (fun i=>vinst B (A i)) (fun i=>vinst B' (A' i)) P (TAllV B) (TAllV B'));
 [apply permits_future|intros;split;apply tv,done|apply T].
Qed.
Definition keyed (B0:cty) := TAllV (TArr (TCase (var_vty 0)) B0).
Theorem keyed_universal (A A':I->vty) (r:I->label) (i1 i2:I->nat) :
 (forall w i,permit w i -> registered label w (A i) (A' i) (r i) (i1 i) (i2 i)) ->
 (forall i,admissible (vinst B (A i)) (vinst B' (A' i)) (P i)) ->
 admissible (keyed B) (keyed B')
   (fun w p q=>forall u,successor w u -> forall i,permit u i ->
      P i u (App (TAppV p (A i)) (VName (i1 i))) (App (TAppV q (A' i)) (VName (i2 i)))).
Proof.
 intros Names T.
 eapply (quantified_closed permit (fun i=>[value_type (A i);argument (VName (i1 i))])
   (fun i=>[value_type (A' i);argument (VName (i2 i))]) (fun i=>vinst B (A i)) (fun i=>vinst B' (A' i))
   P (keyed B) (keyed B'));[apply permits_future| |apply T].
 intros w i F;destruct (Names w i F) as [L [R E]].
 split;apply tv;apply arg;[eapply T_Name;[reflexivity|exact L]|apply done|eapply T_Name;[reflexivity|exact R]|apply done].
Qed.
End universals.
End formers.
Print Assumptions arrow_admissible.
Print Assumptions keyed_universal.
