(* A native expression and a chosen implementation occupy the same native
   interface. Native computation rules justify changing the implementation.
   The logical structure and source embedding are independent of that choice. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts TTBoundary.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Congruence Values LocalRules UniformContexts DeadAllocation.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL LocalPrograms Garbage.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import
 Language Literal FreshFormulas Presentation.
From Revive.FreshParam.Codexv2.Research.Consequence Require LocalEquations Linked.
Import ListNotations.

Inductive presents (Γ:list vty) : ltm -> ltm -> Prop :=
| p_var i : presents Γ (var_ltm i) (var_ltm i)
| p_lam A f g : presents (A::Γ) f g -> presents Γ (LLamV A f) (LLamV A g)
| p_app f g v w : presents Γ f g -> (forall A, Γ ⊢Fv w:A -> vequation Γ A v w) ->
    presents Γ (LAppV f v) (LAppV g w)
| p_pred_lam t f g : presents Γ f g -> presents Γ (LLamL t f) (LLamL t g)
| p_pred_app f g x y : presents Γ f g -> presents Γ x y -> presents Γ (LAppL f x) (LAppL g y)
| p_eq A v w x y : vequation Γ A v x -> vequation Γ A w y ->
    presents Γ (PEq A v w) (PEq A x y)
| p_arrow p q r s : presents Γ p r -> presents Γ q s -> presents Γ (PImp p q) (PImp r s)
| p_forall A p q : presents (A::Γ) p q -> presents Γ (PAllV A p) (PAllV A q)
| p_pred t p q : presents Γ p q -> presents Γ (PAllL t p) (PAllL t q)
| p_type p q : presents (shiftV Γ) p q -> presents Γ (PAllTV p) (PAllTV q)
| p_ctype p q : presents (shiftC Γ) p q -> presents Γ (PAllTC p) (PAllTC q)
| p_admissible B D p q : presents Γ p q -> presents Γ (PAdm B D p) (PAdm B D q).

Definition logical_rules : logical_structure presents.
Proof. constructor;intros;constructor;assumption. Defined.

Lemma value_rep Γ v A : Γ ⊢PLv v:A -> vequation Γ A (elabV true v) v.
Proof. intro T;destruct (proj1 LocalRules.total _ _ _ _ T) as [p L];exact (proj1 LocalEquations.introduced _ _ _ _ L). Qed.
Lemma source_operand Γ v A : Γ ⊢PLv v:A -> forall T, Γ ⊢Fv v:T -> vequation Γ T (elabV true v) v.
Proof.
 intros P T V. pose proof (DeadAllocation.value_normalization _ _ _ (proj1 (LocalPrograms.typed true) _ _ _ _ V)) as E.
 rewrite (proj1 Garbage.fresh_is_literal _ _ _ _ P) in E;exact E.
Qed.
Theorem source : source_presentation presents.
Proof. intros Γ Δ φ t T;induction T;cbn [fresh_formula map_values];econstructor;eauto using value_rep,source_operand. Qed.
Theorem identity Γ Δ p t : Γ ⨾ Δ ⊢ₗF p:t -> presents Γ p p.
Proof. induction 1;econstructor;eauto using value_refl. Qed.

Theorem translate Γ Δ H p PG PD TH Tp : Γ ⨾ Δ ⨾ H ⊩ p ->
 sequent (source_hypotheses presents Γ Δ H source PG PD TH)
         (source_statement presents Γ Δ p LProp source PG PD Tp eq_refl).
Proof. apply Presentation.proof_translation. Qed.

Lemma force_uniform Γ B x y : Language.proves Γ [] [] (PEq (TU B) x y) ->
 Language.proves Γ [] [] (PEqC B (Force x) (Force y)).
Proof.
 intros (K & f & Ks & F & D);inversion Ks;subst.
 inversion F as [| | | | |? ? a ? b P Q| | | | | | ];subst.
 eapply UniformContexts.introduce with (p:=Force a) (q:=Force b).
 - destruct P;split;constructor;assumption.
 - destruct Q;split;constructor;assumption.
 - change (hG schematic Γ ⨾ [] ⨾ [] ⊩ PEqC (hC schematic B) (Force (value schematic a)) (Force (value schematic b))).
   apply (eq_cong _ [] [] (hV schematic (TU B)) _ (VThunk (Force (var_vl 0)))).
   + apply T_Thunk,T_Force,T_Var;reflexivity.
   + apply T_Thunk,T_Force;exact (vtyped_image _ _ _ _ _ P basic_pl).
   + exact D.
Qed.

Lemma observe_rep Γ B m v : vequation Γ (TU B) (VThunk m) v -> equation Γ B m (Force v).
Proof.
 intro E;destruct (veq_typed _ _ _ _ E) as [T _];inversion T;subst.
 eapply transitivity_rule;[apply symmetry_rule|exact (force_value _ _ _ _ E)].
 eapply lred;[apply T_Force,T|eassumption|apply pure_force].
Qed.

Definition theorem_at Γ B m n := exports presents Γ [] [] (PEqC B m n).
Definition implementations Γ B m n := exists u v,
 equation Γ B m u /\ equation Γ B n v /\ Language.proves Γ [] [] (PEqC B u v).
Theorem programs Γ B m n : theorem_at Γ B m n <-> implementations Γ B m n.
Proof.
 split.
 - intros (K & f & H & F & D);inversion H;subst;inversion F;subst.
   do 2 eexists;split;[eapply observe_rep;eassumption|split;[eapply observe_rep;eassumption|]].
   apply force_uniform,D.
 - intros (u & v & M & N & D);exists [],(PEqC B u v);split;[constructor|split;[|exact D]].
   constructor;apply value_thunk;assumption.
Qed.

Theorem sound Γ B m n : theorem_at Γ B m n -> ctx_equiv FPL Γ m n B.
Proof.
 intros (u & v & M & N & D)%programs.
 eapply ctx_equiv_trans;[exact (Kernel.sound _ _ _ _ M)|].
 eapply ctx_equiv_trans;[|apply ctx_equiv_sym;exact (Kernel.sound _ _ _ _ N)].
 apply Linked.sound_formula_equation;[exact (proj2 (equation_typed _ _ _ _ M))|exact (proj2 (equation_typed _ _ _ _ N))|exact D].
Qed.

Theorem new_congruence Γ A B m n : theorem_at (TCase A::Γ) B m n ->
 theorem_at Γ B (New A m) (New A n).
Proof.
 intros (u & v & M & N & D)%programs;apply programs;exists (New A u),(New A v).
 split;[|split;[|exact (UniformContexts.new_congruence _ _ _ _ _ D)]].
 all:eapply (context_rule _ _ _ _ (CNew A CHole));[eassumption|apply CT_New;[reflexivity|constructor]].
Qed.
Print Assumptions translate.
Print Assumptions sound.
Print Assumptions new_congruence.

Theorem displayed_translation Γ Δ H p : pureG Γ -> Forall (fun t=>plL t=true) Δ ->
 Forall (fun h=>Γ ⨾ Δ ⊢ₗ h:LProp) H -> Γ ⨾ Δ ⊢ₗ p:LProp -> Γ ⨾ Δ ⨾ H ⊩ p ->
 exports presents Γ Δ (map fresh_formula H) (fresh_formula p).
Proof.
 intros PG PD TH Tp D;pose proof (Presentation.forget (source_hypotheses presents Γ Δ H source PG PD TH)
    (source_statement presents Γ Δ p LProp source PG PD Tp eq_refl)
    (translate Γ Δ H p PG PD TH Tp D)) as R.
 now rewrite source_displays in R.
Qed.
Theorem equality_translation Γ B m n : pureG Γ ->
 Γ ⊢PLc m:B -> Γ ⊢PLc n:B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B m n ->
 theorem_at Γ B (elabC true m) (elabC true n).
Proof.
 intros G M N D;apply (displayed_translation Γ [] [] (PEqC B m n) G);[constructor|constructor|apply L_Eq;constructor;assumption|exact D].
Qed.
Theorem transfer Γ B m n : pureG Γ ->
 Γ ⊢PLc m:B -> Γ ⊢PLc n:B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B m n ->
 ctx_equiv FPL Γ (elabC true m) (elabC true n) B.
Proof. intros G M N D;apply sound;exact (equality_translation _ _ _ _ G M N D). Qed.

Lemma generic_reflexive Γ B m : Γ ⊢Fc m:B -> Language.proves Γ [] [] (PEqC B m m).
Proof.
 intro T;destruct (basic_computation _ _ _ T) as (p & P).
 eapply UniformContexts.introduce;[exact P|exact P|apply D_Refl,T_Thunk;exact (UniformContexts.component_typed _ _ _ _ P)].
Qed.
Theorem native_conversion Γ B m n : equation Γ B m n -> theorem_at Γ B m n.
Proof.
 intro E;pose proof (proj2 (equation_typed _ _ _ _ E)) as N.
 apply programs;exists n,n;repeat split;auto using reflexivity_rule,generic_reflexive.
Qed.
Print Assumptions equality_translation.
Print Assumptions transfer.
Print Assumptions native_conversion.
