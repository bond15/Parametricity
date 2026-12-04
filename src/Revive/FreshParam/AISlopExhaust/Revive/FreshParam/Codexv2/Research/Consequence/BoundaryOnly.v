(* The ordinary public interface admits literal inclusion of PL terms and
   formulas. Only an explicitly keyed implementation being imported at a
   universal needs to be sealed. No equational representative is selected
   for a native term in this calculus. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules CtxEquiv.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import
 Language Literal Marked FreshFormulas Presentation RelationRenaming Weakening.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import ValueInstantiation.
From Revive.FreshParam.Codexv2.Research.Parametric Require Local.
From Revive.FreshParam.Codexv2.Research.Consequence Require Linked.
Import ListNotations.

Definition assertion Γ Δ := Marked.assertion id schematic Γ Δ.
Definition proves {Γ Δ} (H:list (assertion Γ Δ)) p := Marked.sequent H p.
Definition include_formula := Presentation.source_mark.
Fixpoint include_hypotheses Γ Δ (H:list ltm) PG PD :
 Forall (fun h=>Γ ⨾ Δ ⊢ₗ h:LProp) H -> list (assertion Γ Δ) :=
 match H as K return Forall (fun h=>Γ ⨾ Δ ⊢ₗ h:LProp) K -> _ with
 | []=>fun _=>[]
 | p::K=>fun T=>include_formula Γ Δ p LProp PG PD (Forall_inv T) eq_refl ::
                include_hypotheses Γ Δ K PG PD (Forall_inv_tail T)
 end.
Lemma hypothesis_codes Γ Δ H PG PD TH :
 Marked.readings (include_hypotheses Γ Δ H PG PD TH)=map (tyren unscoped.shift id) H.
Proof. induction H;cbn;[reflexivity|f_equal;apply IHlist]. Qed.
Theorem include_derivation Γ Δ H p PG PD TH Tp : Γ ⨾ Δ ⨾ H ⊩ p ->
 proves (include_hypotheses Γ Δ H PG PD TH) (include_formula Γ Δ p LProp PG PD Tp eq_refl).
Proof.
 intro D;unfold proves,Marked.sequent;rewrite hypothesis_codes,(source_context _ PG),(source_logical_context _ PD).
 eapply extends_proof;[exact (ProofRenaming.rename_derivation _ _ _ _ D unscoped.shift id)|apply extends_tail].
Qed.

(* Every typed occurrence of a native term is compiled at its own type.
   In particular the actual allocator is present in the code of seal(f). *)
Theorem import_value Γ Δ A (H:list (assertion Γ Δ)) (p:assertion (A::Γ) Δ) v :
 Γ ⊢Fv v:A -> proves H (Marked.allV A basic_pl p) ->
 exists q:assertion Γ Δ, Marked.surface q=instP_vl (Marked.surface p) v /\ proves H q.
Proof.
 intros V P;destruct (Marked.all_values id schematic Γ A v (fun _ _ _ T=>T) basic_pl V) as [u U].
 exists (value_expression identity_laws p u);split;[cbn;now rewrite U|exact (value_elimination identity_laws basic_pl H p u P)].
Qed.
Theorem import_keyed Γ Δ B (H:list (assertion Γ Δ)) (p:assertion (TU (TAllV B)::Γ) Δ) f :
 Γ ⊢Fc f:TAllV (TArr Local.local_case B) -> proves H (Marked.allV _ basic_pl p) ->
 exists q:assertion Γ Δ, Marked.surface q=instP_vl (Marked.surface p) (VThunk (Local.seal f)) /\ proves H q.
Proof. intros F P;apply import_value;[apply T_Thunk,Local.seal_typed,F|exact P]. Qed.

Theorem sound Γ B m n (p:assertion Γ []) : Marked.surface p=PEqC B m n -> proves [] p ->
 ctx_equiv FPL Γ m n B.
Proof.
 intros S D;pose proof (Marked.native_formation p) as T;rewrite S in T;inversion T;subst.
 match goal with M:Γ ⊢Fv VThunk m:TU B, N:Γ ⊢Fv VThunk n:TU B |- _=>inversion M;inversion N;subst end.
 apply Linked.sound_formula_equation;[assumption|assumption|].
 pose proof (Marked.forget id Γ [] [] p D) as E.
 unfold FreshFormulas.normalized_proves in E;rewrite Presentation.leaves_identity,S in E;exact E.
Qed.
Print Assumptions include_derivation.
Print Assumptions import_keyed.
Print Assumptions sound.

(* Substituting an import discharges its value binder throughout the
   premises as well as the conclusion. Generalize the deduction theorem
   over the list of premises before instantiating the quantifier. *)
Lemma substitute_head Γ Δ A H p v : A::Γ ⨾ Δ ⨾ H ⊩ p -> Γ ⊢PLv v:A ->
 Γ ⨾ Δ ⨾ map (fun h=>instP_vl h v) H ⊩ instP_vl p v.
Proof.
 intros D V;revert p D;induction H as [|h H IH];intros p D.
 - eapply D_AllVE;[apply D_AllVI;exact D|exact V].
 - pose proof (IH (PImp h p) (D_ImpI _ _ _ _ _ D)) as S.
   eapply D_ImpE;[eapply (PLRules.weaken _ _ _ _ S);apply incl_tl,incl_refl|apply D_Hyp;left;reflexivity].
Qed.
Definition instantiate {Γ Δ A} (x:Marked.operand id schematic Γ A) (p:assertion (A::Γ) Δ) :=
 value_expression identity_laws p x.
Theorem substitute_import Γ Δ A H (p:assertion (A::Γ) Δ) (x:Marked.operand id schematic Γ A) :
 proves H p -> proves (map (instantiate x) H) (instantiate x p).
Proof.
 intro D;unfold proves,Marked.sequent;unfold Marked.readings;rewrite map_map.
 change (hG schematic Γ ⨾ map (hL schematic) Δ ⨾
  map (fun h=>instP_vl (Marked.code h) (value schematic (Marked.marked_value x))) H
  ⊩ instP_vl (Marked.code p) (value schematic (Marked.marked_value x))).
 pose proof (substitute_head (hG schematic Γ) (map (hL schematic) Δ) (hV schematic A)
    (Marked.readings H) (Marked.code p) _ D (Marked.value_typing x)) as S.
 unfold Marked.readings in S;rewrite map_map in S;exact S.
Qed.

(* Native modules may have additional free variables, including previously
   allocated keys. A source declaration requires only its own variables. *)
Lemma native_extend Γ Δ p t : Γ ⨾ Δ ⊢ₗF p:t -> forall K,extends Γ K -> K ⨾ Δ ⊢ₗF p:t.
Proof.
 induction 1;intros;econstructor;unfold shiftV,shiftC in *;eauto using extends_cons,extends_map;
 eapply (proj1 (extends_program FPL));eassumption.
Qed.
Lemma code_extend Γ K : pureG Γ -> extends Γ K -> extends (map (ren_vty unscoped.shift id) Γ) (hG schematic K).
Proof.
 intros PG W i A U;rewrite nth_error_map in U;destruct (nth_error Γ i) as [X|] eqn:O;[injection U as <-|discriminate].
 unfold hG;rewrite nth_error_map,(extends_backend Γ K PG W i X O);cbn.
 f_equal;apply (proj1 ordinary_types);[exact (PG i X O)|exact schematic_represents].
Qed.
Definition include_at Γ Δ K p t (PG:pureG Γ) (PD:Forall (fun t=>plL t=true) Δ) (W:extends Γ K) (T:Γ ⨾ Δ ⊢ₗ p:t) (Pt:plL t=true) :
 Marked.expression id schematic K Δ t.
Proof.
 refine {|Marked.surface:=p;Marked.code:=tyren unscoped.shift id p|}.
 - eapply native_extend;[apply native_literal_formation,T|exact W].
 - rewrite leaves_identity;exact (literal_formula Γ Δ p t T PG _ _ _ _ schematic_represents W).
 - rewrite (ordinary_hL _ _ _ _ schematic_represents Pt),(source_logical_context _ PD).
   eapply extends_formula;[apply ProofRenaming.ren_formation,T|apply code_extend;assumption].
Defined.
Fixpoint assumptions_at Γ Δ K (H:list ltm) PG PD W :
 Forall (fun h=>Γ ⨾ Δ ⊢ₗ h:LProp) H -> list (assertion K Δ) :=
 match H as J return Forall (fun h=>Γ ⨾ Δ ⊢ₗ h:LProp) J -> _ with
 | []=>fun _=>[]
 | p::J=>fun T=>include_at Γ Δ K p LProp PG PD W (Forall_inv T) eq_refl ::
             assumptions_at Γ Δ K J PG PD W (Forall_inv_tail T)
 end.
Lemma assumption_codes Γ Δ K H PG PD W T :
 Marked.readings (assumptions_at Γ Δ K H PG PD W T)=map (tyren unscoped.shift id) H.
Proof. induction H;cbn;[reflexivity|f_equal;apply IHlist]. Qed.
Theorem include_open Γ Δ K H p PG PD W TH Tp : Γ ⨾ Δ ⨾ H ⊩ p ->
 proves (assumptions_at Γ Δ K H PG PD W TH) (include_at Γ Δ K p LProp PG PD W Tp eq_refl).
Proof.
 intro D;unfold proves,Marked.sequent;rewrite assumption_codes,(source_logical_context _ PD).
 eapply extends_proof;[exact (ProofRenaming.rename_derivation _ _ _ _ D unscoped.shift id)|apply code_extend;assumption].
Qed.

Lemma assumption_surfaces Γ Δ K H PG PD W T :
 Marked.surfaces (assumptions_at Γ Δ K H PG PD W T)=H.
Proof. induction H;cbn;[reflexivity|f_equal;apply IHlist]. Qed.

(* The implementation f lives in an arbitrary larger native context.
   All source hypotheses may mention both the import and the other variables. *)
Theorem plug_one Γ Δ K A H p v :
 pureG Γ -> plV A=true -> Forall (fun t=>plL t=true) Δ -> extends Γ K ->
 Forall (fun h=>A::Γ ⨾ Δ ⊢ₗ h:LProp) H -> A::Γ ⨾ Δ ⊢ₗ p:LProp ->
 A::Γ ⨾ Δ ⨾ H ⊩ p -> K ⊢Fv v:A ->
 exists J (q:assertion K Δ), Marked.surfaces J=map (fun h=>instP_vl h v) H /\
             Marked.surface q=instP_vl p v /\ proves J q.
Proof.
 intros PG PA PD X TH TP D V.
 destruct (Marked.all_values id schematic K A v (fun _ _ _ T=>T) basic_pl V) as [u Eu].
 set (W:=extends_cons Γ K A X);set (G:=pure_cons Γ A PA PG).
 set (J:=assumptions_at (A::Γ) Δ (A::K) H G PD W TH).
 set (q:=include_at (A::Γ) Δ (A::K) p LProp G PD W TP eq_refl).
 exists (map (instantiate u) J),(instantiate u q).
 split.
 - change (map Marked.surface (map (instantiate u) J)=map (fun h=>instP_vl h v) H);rewrite map_map.
   change (map (fun h=>instP_vl (Marked.surface h) (Marked.native_value u)) J=map (fun h=>instP_vl h v) H);rewrite Eu.
   transitivity (map (fun h=>instP_vl h v) (Marked.surfaces J)).
   + unfold Marked.surfaces;rewrite map_map;reflexivity.
   + unfold J;now rewrite (assumption_surfaces _ _ _ _ _ _ _ _).
 - split;[change (instP_vl p (Marked.native_value u)=instP_vl p v);now rewrite Eu|].
   apply substitute_import;exact (include_open _ _ _ _ _ G PD W TH TP D).
Qed.

Theorem plug_keyed Γ Δ K B H p f :
 pureG Γ -> plC B=true -> Forall (fun t=>plL t=true) Δ -> extends Γ K ->
 Forall (fun h=>TU (TAllV B)::Γ ⨾ Δ ⊢ₗ h:LProp) H ->
 TU (TAllV B)::Γ ⨾ Δ ⊢ₗ p:LProp -> TU (TAllV B)::Γ ⨾ Δ ⨾ H ⊩ p ->
 K ⊢Fc f:TAllV (TArr Local.local_case B) ->
 exists J (q:assertion K Δ),
 Marked.surfaces J=map (fun h=>instP_vl h (VThunk (Local.seal f))) H /\
 Marked.surface q=instP_vl p (VThunk (Local.seal f)) /\ proves J q.
Proof. intros;eapply (plug_one Γ Δ K (TU (TAllV B)));try assumption;apply T_Thunk,Local.seal_typed;assumption. Qed.

Theorem linked_clients Γ K B C m n f :
 pureG Γ -> plC B=true -> extends Γ K ->
 (TU (TAllV B)::Γ) ⊢PLc m:C -> (TU (TAllV B)::Γ) ⊢PLc n:C ->
 TU (TAllV B)::Γ ⨾ [] ⨾ [] ⊩ PEqC C m n ->
 K ⊢Fc f:TAllV (TArr Local.local_case B) ->
 ctx_equiv FPL K (vsubst1 m (VThunk (Local.seal f))) (vsubst1 n (VThunk (Local.seal f))) C.
Proof.
 intros G TB W M N D F.
 assert (P:TU (TAllV B)::Γ ⨾ [] ⊢ₗ PEqC C m n:LProp) by (apply L_Eq;constructor;assumption).
 destruct (plug_keyed Γ [] K B [] (PEqC C m n) f G TB (Forall_nil _) W (Forall_nil _) P D F) as (J&q&H&T&E).
 destruct J;[|discriminate];apply (sound _ _ _ _ q);[|exact E].
 change (Marked.surface q=PEqC (subst_cty var_vty var_cty C) (vsubst1 m (VThunk (Local.seal f))) (vsubst1 n (VThunk (Local.seal f)))) in T.
 now rewrite instId'_cty in T.
Qed.
Print Assumptions plug_keyed.
Print Assumptions linked_clients.
