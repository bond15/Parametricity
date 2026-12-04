(* The Obs clause of the prelim's Fig. RelInterp, instantiated at U Obs.
   The proof uses the common higher-order logical rules. The printed instance
   is an explicit object-language hypothesis, never a Rocq axiom. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules CtxEquiv OblTests.
Import ListNotations.

Definition spin : cm := Fix TObs (Force (var_vl 0)).
Definition thunk_obs := TU TObs.

Definition printed_relation (m n : cm) : ltm :=
  let above := ren_cm id id (fun x => S (S x)) in
  PExV TBool (PExV TBool
    (PAnd (PEqC TObs (above m) (Halt (var_vl 1)))
      (PAnd (PEqC TObs (above n) (Halt (var_vl 0)))
            (PEq TBool (var_vl 1) (var_vl 0))))).

Definition printed_iep : ltm :=
  PAllV thunk_obs (PAllV thunk_obs
    (PIff (printed_relation (Force (var_vl 1)) (Force (var_vl 0)))
          (PEq thunk_obs (var_vl 1) (var_vl 0)))).

Lemma printed_iep_formed : [] ⨾ [] ⊢ₗ printed_iep : LProp.
Proof. ltc. Qed.

(* Only universal elimination, reflexivity, and backward iff elimination.
   No fixed-point proof rule is needed even when m is the divergent program. *)
Ltac type_operand := first [solve [tc] | solve [repeat constructor]].
Ltac instantiate_printed m :=
  pose proof (D_Hyp [] [] [printed_iep] printed_iep (or_introl eq_refl)) as ax;
  pose proof (D_AllVE _ _ _ _ _ (VThunk m) ax ltac:(type_operand)) as at_left;
  cbv beta iota zeta delta [printed_iep instP_vl subst_ltm] in at_left;
  pose proof (D_AllVE _ _ _ _ _ (VThunk m) at_left ltac:(type_operand)) as at_both;
  change ([] ⨾ [] ⨾ [printed_iep] ⊩ PIff (printed_relation (Force (VThunk m)) (Force (VThunk m)))
                                     (PEq thunk_obs (VThunk m) (VThunk m))) in at_both;
  eapply D_IffE2; [exact at_both | first [solve [ltc] | cbv; repeat constructor] | apply D_Refl; type_operand].

Theorem printed_spin_derivation :
  [] ⨾ [] ⨾ [printed_iep] ⊩ printed_relation (Force (VThunk spin)) (Force (VThunk spin)).
Proof. instantiate_printed spin. Qed.

Theorem printed_error_derivation :
  [] ⨾ [] ⨾ [printed_iep] ⊩ printed_relation (Force (VThunk Err)) (Force (VThunk Err)).
Proof. instantiate_printed Err. Qed.

(* This is the literal truth condition of the two Boolean existentials and
   conjunctions above when computation equality denotes contextual equivalence. *)
Definition denotes_printed (m n : cm) :=
  exists b c : vl,
    FPL ∣ [] ∣ [] ⊢v b : TBool /\ FPL ∣ [] ∣ [] ⊢v c : TBool /\
    ctx_equiv FPL [] m (Halt b) TObs /\
    ctx_equiv FPL [] n (Halt c) TObs /\ b = c.

Definition unfolding : cm := Force (VThunk spin).

Lemma spin_pair_closed h p h' q :
  p = spin \/ p = unfolding -> step h p h' q -> q = spin \/ q = unfolding.
Proof.
  intros [E | E] S; subst p.
  - destruct (step_det _ _ _ _ (S_Fix h TObs (Force (var_vl 0))) _ _ S) as [_ <-].
    right; reflexivity.
  - destruct (step_det _ _ _ _ (S_Force h spin) _ _ S) as [_ <-].
    left; reflexivity.
Qed.

Lemma spin_pair_reachable h p h' q :
  steps h p h' q -> p = spin \/ p = unfolding -> q = spin \/ q = unfolding.
Proof. induction 1; [auto|intro P; apply IHsteps; eapply spin_pair_closed; eassumption]. Qed.

Lemma spin_cannot_halt b : ~halts unfolding b.
Proof.
  intros [h H]. destruct (spin_pair_reachable _ _ _ _ H (or_intror eq_refl)); discriminate.
Qed.

Lemma error_cannot_halt b : ~halts (Force (VThunk Err)) b.
Proof.
  intros [h H]. inversion H as [| ? ? s p ? ? S R]; subst.
  destruct (step_det _ _ _ _ (S_Force [] Err) _ _ S) as [<- <-].
  inversion R; subst. match goal with E : step _ Err _ _ |- _ => inversion E end.
Qed.

Lemma equal_halt_observed m b : ctx_equiv FPL [] m (Halt b) TObs -> halts m b.
Proof.
  intros [_ [_ C]]. destruct (C CHole (CT_Hole FPL [] TObs)) as [B _].
  apply (proj2 (B b)). exists []; constructor.
Qed.

Lemma without_halt_refutes_printed m : (forall b, ~halts m b) -> ~denotes_printed m m.
Proof.
  intros H (b & c & _ & _ & E & _). exact (H b (equal_halt_observed _ _ E)).
Qed.

Theorem printed_iep_unsound :
  ([] ⨾ [] ⨾ [printed_iep] ⊩ printed_relation unfolding unfolding) /\
  ~denotes_printed unfolding unfolding.
Proof. split; [exact printed_spin_derivation|apply without_halt_refutes_printed, spin_cannot_halt]. Qed.

Theorem error_alone_refutes_printed_iep :
  ([] ⨾ [] ⨾ [printed_iep] ⊩ printed_relation (Force (VThunk Err)) (Force (VThunk Err))) /\
  ~denotes_printed (Force (VThunk Err)) (Force (VThunk Err)).
Proof. split; [exact printed_error_derivation|apply without_halt_refutes_printed, error_cannot_halt]. Qed.
Print Assumptions printed_iep_unsound.
Print Assumptions error_alone_refutes_printed_iep.

(* A false *equational* conclusion in a sequent with a true hypothesis.
   The premise below is an ordinary proposition about this one program. *)
Definition no_boolean_halt :=
  PAllV TBool (PNot (PEqC TObs unfolding (Halt (var_vl 0)))).
Definition different_answers := PEqC TObs (Halt VTru) (Halt VFls).

Theorem conditional_ground_equation :
  [] ⨾ [] ⨾ [printed_iep] ⊩ PImp no_boolean_halt different_answers.
Proof.
  apply D_ImpI.
  pose proof (weaken _ _ _ _ printed_spin_derivation
    [no_boolean_halt; printed_iep] ltac:(intros p P; right; exact P)) as witnesses.
  eapply D_ExVE; [exact witnesses| |ltc].
  eapply D_ExVE; [apply D_Hyp; left; reflexivity| |ltc].
  apply D_FalseE; [|ltc].
  match goal with |- ?g ⨾ ?d ⨾ ?hs ⊩ _ =>
    assert (one : g ⨾ d ⨾ hs ⊩ PEqC TObs unfolding (Halt (var_vl 1))) by
      (eapply D_AndE1; [apply D_Hyp; left; reflexivity|ltc])
  end.
  eapply D_ImpE; [|exact one].
  match goal with |- ?g ⨾ ?d ⨾ ?hs ⊩ _ =>
    change (g ⨾ d ⨾ hs ⊩ instP_vl
      (PNot (PEqC TObs unfolding (Halt (var_vl 0)))) (var_vl 1))
  end.
  apply (D_AllVE _ _ _ TBool); [apply D_Hyp; right; right; left; reflexivity|tc].
Qed.

Theorem conditional_ground_counterexample :
  ([] ⨾ [] ⨾ [printed_iep] ⊩ PImp no_boolean_halt different_answers) /\
  (forall b, ~ctx_equiv FPL [] unfolding (Halt b) TObs) /\
  ~ctx_equiv FPL [] (Halt VTru) (Halt VFls) TObs.
Proof.
  split; [apply conditional_ground_equation|split].
  - intros b E. exact (spin_cannot_halt b (equal_halt_observed _ _ E)).
  - intro E. pose proof (equal_halt_observed _ _ E) as H.
    assert (T : halts (Halt VTru) VTru) by (exists []; constructor).
    discriminate (halts_det _ _ _ T H).
Qed.
Print Assumptions conditional_ground_counterexample.

Definition says b := PEqC TObs unfolding (Halt b).
Definition either_halt := POr (says VTru) (says VFls).

Lemma boolean_halt_cases G D H :
  G ⨾ D ⨾ H ⊩ PAllV TBool (PImp (says (var_vl 0)) either_halt).
Proof.
  apply D_IndB.
  - change (G ⨾ D ⨾ H ⊩ PImp (says VTru) either_halt).
    apply D_ImpI, D_OrI1, D_Hyp; left; reflexivity.
  - change (G ⨾ D ⨾ H ⊩ PImp (says VFls) either_halt).
    apply D_ImpI, D_OrI2, D_Hyp; left; reflexivity.
Qed.

(* This closed disjunction dispenses with any semantic witness-extraction
   assumption. Each of its two concrete equations is falsified by CHole. *)
Theorem printed_false_disjunction :
  ([] ⨾ [] ⨾ [printed_iep] ⊩ either_halt) /\
  ~ (ctx_equiv FPL [] unfolding (Halt VTru) TObs \/
     ctx_equiv FPL [] unfolding (Halt VFls) TObs).
Proof.
  split.
  - eapply D_ExVE; [exact printed_spin_derivation| |ltc].
    eapply D_ExVE; [apply D_Hyp; left; reflexivity| |ltc].
    eapply D_ImpE with (φ:=says (var_vl 1)).
    + match goal with |- ?g ⨾ ?d ⨾ ?hs ⊩ _ =>
        exact (D_AllVE g d hs TBool _ (var_vl 1) (boolean_halt_cases g d hs) ltac:(tc))
      end.
    + eapply D_AndE1; [apply D_Hyp; left; reflexivity|ltc].
  - intros [H|H]; exact (spin_cannot_halt _ (equal_halt_observed _ _ H)).
Qed.
Print Assumptions printed_false_disjunction.
