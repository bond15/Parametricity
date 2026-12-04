(* Symbolic extraction is natural in program values. Finite PL environments
   can replace their entries by provably equal values in any program template. *)
From Stdlib Require Import List Arith Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived Safety.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Reindex.
Import ListNotations.
Definition self_terms e (s t:nat->vl) := forall i, value e (s i)=t i.
Lemma terms_var e s t : self_terms e s t -> self_terms e (up_vl_vl s) (up_vl_vl t).
Proof. intros H [|i];[reflexivity|]. unfold up_vl_vl,funcomp,scons.
 rewrite (proj1 at_program _ _ _ _ _ _ _ _ (aligned_id e));now rewrite H. Qed.
Lemma terms_vty e s t : self_terms e s t -> self_terms (liftV e) (up_vty_vl s) (up_vty_vl t).
Proof. intros H i;unfold up_vty_vl,funcomp. rewrite (proj1 at_program _ _ _ _ _ _ _ _ (proj1 (shifts e)));now rewrite H. Qed.
Lemma terms_cty e s t : self_terms e s t -> self_terms (liftC e) (up_cty_vl s) (up_cty_vl t).
Proof. intros H i;unfold up_cty_vl,funcomp. rewrite (proj1 at_program _ _ _ _ _ _ _ _ (proj2 (shifts e)));now rewrite H. Qed.

Lemma cm_vty_identity m s : subst_cm (up_vty_vty var_vty) (up_vty_cty var_cty) s m = subst_cm var_vty var_cty s m.
Proof. apply ext_cm;intros [|i];reflexivity. Qed.
Lemma cm_cty_identity m s : subst_cm (up_cty_vty var_vty) (up_cty_cty var_cty) s m = subst_cm var_vty var_cty s m.
Proof. apply ext_cm;intros [|i];reflexivity. Qed.

Theorem abstract_program_substitution :
 (forall v e s t, self_terms e s t ->
  value e (subst_vl var_vty var_cty s v) = subst_vl var_vty var_cty t (value e v)) /\
 (forall m e s t, self_terms e s t ->
  comp e (subst_cm var_vty var_cty s m) = subst_cm var_vty var_cty t (comp e m)).
Proof.
 apply ord_ind;intros;cbn [subst_vl subst_cm comp value];
 rewrite ?subst_id_vty,?subst_id_cty,?cm_vty_identity,?cm_cty_identity;
 try solve [reflexivity|auto|f_equal;eauto using terms_var,terms_vty,terms_cty].
 
Qed.

Definition typed_values L X G s := forall i A, nth_error X i = Some A -> L ∣ [] ∣ G ⊢v s i : A.
Lemma plug_values_typed L X G s v B : typed_values L X G s -> L ∣ [] ∣ X ⊢v v : B ->
 L ∣ [] ∣ G ⊢v subst_vl var_vty var_cty s v : B.
Proof.
 intros H T;rewrite <-(subst_id_vty B). apply (proj1 (typed_subst L) [] _ _ _ T _ _ _ _ (okS_id L)).
 intros i A I. rewrite subst_id_vty;apply H,I.
Qed.

Definition replace (n:nat) z (s:nat->vl) i := if Nat.eqb i n then z else s i.
Definition omit n (s:nat->vl) := replace n (var_vl 0) (fun i => ren_vl id id shift (s i)).
Lemma replace_self n s v :
 subst_vl var_vty var_cty (replace n (s n) s) v = subst_vl var_vty var_cty s v.
Proof. apply ext_vl;try reflexivity. intro i;unfold replace;destruct (Nat.eqb_spec i n);subst;reflexivity. Qed.
Lemma fill_omit n s z v :
 subst_vl var_vty var_cty (scons z var_vl) (subst_vl var_vty var_cty (omit n s) v) =
 subst_vl var_vty var_cty (replace n z s) v.
Proof. rewrite substSubst_vl. apply ext_vl;try reflexivity. intro i;unfold omit,replace,funcomp.
 destruct (i =? n);[reflexivity|apply subst_vl_shift]. Qed.
Lemma typed_replace L X G s n A z : nth_error X n = Some A -> L ∣ [] ∣ G ⊢v z:A ->
 typed_values L X G s -> typed_values L X G (replace n z s).
Proof. intros K T H i U E. unfold replace;destruct (Nat.eqb_spec i n);subst;[rewrite K in E;now injection E as <-|apply H,E]. Qed.
Lemma typed_omit X G s n A : nth_error X n = Some A -> typed_values PL X G s ->
 typed_values PL X (A::G) (omit n s).
Proof. intros K H. unfold omit;eapply typed_replace;[exact K|constructor;reflexivity|]. intros i U E;apply weakenV,H,E. Qed.
Lemma template_single X G s n A x v B :
 nth_error X n=Some A -> typed_values PL X G s -> X ⊢PLv v:B ->
 G ⨾ [] ⨾ [] ⊩ PEq A (s n) x ->
 G ⨾ [] ⨾ [] ⊩ PEq B (subst_vl var_vty var_cty s v) (subst_vl var_vty var_cty (replace n x s) v).
Proof.
 intros K H T E. rewrite <-(replace_self n s v),<-!fill_omit.
 eapply eq_cong;[apply (plug_values_typed _ _ _ _ _ _ (typed_omit _ _ _ _ _ K H) T)|
 rewrite fill_omit,replace_self; eapply plug_values_typed;eassumption|exact E].
Qed.
Theorem template_congruence X G n s t v B :
 n <= length X -> (forall i, n<=i -> s i=t i) ->
 typed_values PL X G s -> typed_values PL X G t ->
 (forall i A, nth_error X i=Some A -> G ⨾ [] ⨾ [] ⊩ PEq A (s i) (t i)) ->
 X ⊢PLv v : B -> G ⨾ [] ⨾ [] ⊩ PEq B (subst_vl var_vty var_cty s v) (subst_vl var_vty var_cty t v).
Proof.
 revert s. induction n as [|n IH];intros s Bound Beyond Ts Tt E V.
 - replace (subst_vl var_vty var_cty t v) with (subst_vl var_vty var_cty s v) by (apply ext_vl;try reflexivity;intro i;apply Beyond;lia).
   apply D_Refl;eapply plug_values_typed;eassumption.
 - destruct (nth_error X n) as [A|] eqn:K;[|apply nth_error_None in K;lia].
   eapply eq_trans;[exact (template_single _ _ _ _ _ _ _ _ K Ts V (E _ _ K))| |eapply plug_values_typed;eassumption].
   apply IH;[lia| |eapply typed_replace;eauto|exact Tt| |exact V].
   + intros i U;unfold replace;destruct (Nat.eqb_spec i n);[subst;reflexivity|apply Beyond;lia].
   + intros i C Q;unfold replace;destruct (Nat.eqb_spec i n);[subst;apply D_Refl,Tt,Q|apply E,Q].
Qed.

Record val_eq G A p q := {
 left_type : vtyped FPL [] G p A;
 right_type : vtyped FPL [] G q A;
 left_ordinary : ordinaryV p;
 right_ordinary : ordinaryV q;
 symbolic : map (typeV schematic) G ⨾ [] ⨾ [] ⊩ PEq (typeV schematic A) (value schematic p) (value schematic q)
}.
Arguments left_type {_ _ _ _} _.
Arguments right_type {_ _ _ _} _.
Arguments left_ordinary {_ _ _ _} _.
Arguments right_ordinary {_ _ _ _} _.
Arguments symbolic {_ _ _ _} _.
Definition comp_eq G B p q := val_eq G (TU B) (VThunk p) (VThunk q).
Definition slots G X s t := forall i A, nth_error X i=Some A -> val_eq G A (s i) (t i).
Lemma typed_left G A p q : val_eq G A p q -> map (typeV schematic) G ⊢PLv value schematic p : typeV schematic A.
Proof. intros E;exact (proj1 abstract_typed _ _ _ _ (left_type E) (left_ordinary E) _ basic_pl). Qed.
Lemma typed_right G A p q : val_eq G A p q -> map (typeV schematic) G ⊢PLv value schematic q : typeV schematic A.
Proof. intros E;exact (proj1 abstract_typed _ _ _ _ (right_type E) (right_ordinary E) _ basic_pl). Qed.

Theorem template G X s t v B : vtyped FPL [] X v B -> ordinaryV v ->
 ordinaryV (subst_vl var_vty var_cty s v) -> ordinaryV (subst_vl var_vty var_cty t v) ->
 (forall i, length X <= i -> s i=t i) -> slots G X s t ->
 val_eq G B (subst_vl var_vty var_cty s v) (subst_vl var_vty var_cty t v).
Proof.
 intros V O Os Ot N E. constructor;[eapply plug_values_typed;[intros i A K;exact (left_type (E _ _ K))|exact V]|
 eapply plug_values_typed;[intros i A K;exact (right_type (E _ _ K))|exact V]|exact Os|exact Ot|].
 rewrite (proj1 abstract_program_substitution _ _ _ (fun i=>value schematic (s i)) ltac:(intro;reflexivity)).
 rewrite (proj1 abstract_program_substitution _ _ _ (fun i=>value schematic (t i)) ltac:(intro;reflexivity)).
 eapply template_congruence with (n:=length X) (X:=map (typeV schematic) X).
 - rewrite length_map;lia.
 - intros i K;now rewrite N by assumption.
 - intros i A K;rewrite nth_error_map in K;destruct (nth_error X i) as [C|] eqn:I;try discriminate;injection K as <-. apply (typed_left _ _ _ _ (E _ _ I)).
 - intros i A K;rewrite nth_error_map in K;destruct (nth_error X i) as [C|] eqn:I;try discriminate;injection K as <-. apply (typed_right _ _ _ _ (E _ _ I)).
 - intros i A K;rewrite nth_error_map in K;destruct (nth_error X i) as [C|] eqn:I;try discriminate;injection K as <-. exact (symbolic (E _ _ I)).
 - exact (proj1 abstract_typed _ _ _ _ V O _ basic_pl).
Qed.
Print Assumptions abstract_program_substitution.
Print Assumptions template.
