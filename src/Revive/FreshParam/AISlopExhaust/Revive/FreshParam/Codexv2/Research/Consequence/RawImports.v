(* Separate compilation at a native interface. Substitutions may fill every
   free program variable, including occurrences in higher-order assumptions.
   An imported keyed universal is a particular well-typed module. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL Local.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Literal Marked Presentation Weakening.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import ValueInstantiation.
From Revive.FreshParam.Codexv2.Research.Consequence Require Import RawLogic.
From Revive.FreshParam.Codexv2.Research.Consequence Require BoundaryOnly AnnotationLogic.
Import ListNotations.

Lemma instantiate_proof Γ Δ A H p v : Γ ⊢PLv v:A -> AnnotationLogic.proof (A::Γ) Δ H p ->
 AnnotationLogic.proof Γ Δ (map (fun h=>instP_vl h v) H) (instP_vl p v).
Proof.
 intros V;revert p;induction H as [|h H IH];intros p D.
 - apply (AnnotationLogic.value_elim Γ Δ [] A p v V),AnnotationLogic.value_intro,D.
 - pose proof (IH (PImp h p) (AnnotationLogic.implication_intro _ _ _ _ _ D)) as K.
   eapply AnnotationLogic.implication_elim.
   + eapply AnnotationLogic.weaken_assumptions;[|exact K];apply incl_tl,incl_refl.
   + apply AnnotationLogic.original,D_Hyp;left;reflexivity.
Qed.
Theorem subst_value e Γ Δ A H p v : plenv e -> Γ ⊢Fv v:A -> derives e (A::Γ) Δ H p ->
 derives e Γ Δ (map (fun h=>instP_vl h v) H) (instP_vl p v).
Proof.
 intros E V (J&q&Jt&Q&D);destruct (vi_total _ _ _ V) as [w W].
 exists (map (fun h=>instP_vl h (value e w)) J),(instP_vl q (value e w));split.
 - clear Q D;induction Jt;cbn;constructor;auto;eapply instantiate_value;eassumption.
 - split;[exact (instantiate_value _ _ _ _ _ _ _ Q W)|].
   apply (instantiate_proof (hG e Γ) _ (hV e A));[exact (vtyped_image _ _ _ _ _ W E)|exact D].
Qed.

(* A finite telescope of native imports. An implementation can refer to
   the imports that will be linked next and to the final native context. *)
Inductive imports : list vty -> list vty -> list vl -> Prop :=
| stop Γ : imports Γ Γ []
| supply A Γ K v vs : Γ ⊢Fv v:A -> imports Γ K vs -> imports (A::Γ) K (v::vs).
Fixpoint link (vs:list vl) (p:ltm) := match vs with
 | []=>p | v::rest=>link rest (instP_vl p v) end.
Theorem substitute e Γ K vs : imports Γ K vs -> plenv e -> forall Δ H p,derives e Γ Δ H p ->
 derives e K Δ (map (link vs) H) (link vs p).
Proof.
 intros I E;induction I as [Γ|A Γ K v vs V I IH];intros Δ H p D.
 - change (derives e Γ Δ (map id H) p);now rewrite map_id.
 - change (derives e K Δ (map (fun h=>link vs (instP_vl h v)) H) (link vs (instP_vl p v))).
   pose proof (IH Δ _ _ (subst_value e Γ Δ A H p v E V D)) as R.
   now rewrite map_map in R.
Qed.
Theorem source_in Γ Δ K H p : pureG Γ -> Forall (fun t=>plL t=true) Δ -> extends Γ K ->
 Forall (fun h=>Γ ⨾ Δ ⊢ₗ h:LProp) H -> Γ ⨾ Δ ⊢ₗ p:LProp -> Γ ⨾ Δ ⨾ H ⊩ p ->
 proves K Δ H p.
Proof.
 intros G D X TH TP P.
 set (J:=BoundaryOnly.assumptions_at Γ Δ K H G D X TH).
 set (q:=BoundaryOnly.include_at Γ Δ K p LProp G D X TP eq_refl).
 pose proof (Marked.forget id K Δ J q (BoundaryOnly.include_open _ _ _ _ _ G D X TH TP P)) as T.
 apply uniform;unfold FreshFormulas.normalized_proves in T;rewrite leaves_identity in T.
 assert (Id:forall xs,map (FreshFormulas.map_values id) xs=xs) by (induction xs;cbn;[reflexivity|f_equal;auto using leaves_identity]).
 unfold J in T;rewrite Id,(BoundaryOnly.assumption_surfaces _ _ _ _ _ _ _ _) in T;exact T.
Qed.
Theorem link_proof Γ Δ Ω vs H p : pureG Γ -> Forall (fun t=>plL t=true) Δ ->
 Forall (fun h=>Γ ⨾ Δ ⊢ₗ h:LProp) H -> Γ ⨾ Δ ⊢ₗ p:LProp -> Γ ⨾ Δ ⨾ H ⊩ p ->
 imports (Γ++Ω) Ω vs -> proves Ω Δ (map (link vs) H) (link vs p).
Proof. intros G L TH TP D I;eapply substitute;[exact I|apply basic_pl|];eapply source_in;[exact G|exact L|apply extends_tail|exact TH|exact TP|exact D]. Qed.
Lemma sealed_import B Γ K f vs : Γ ⊢Fc f:TAllV (TArr Local.local_case B) -> imports Γ K vs ->
 imports (TU (TAllV B)::Γ) K (VThunk (Local.seal f)::vs).
Proof. intros F I;constructor;[apply T_Thunk,Local.seal_typed,F|exact I]. Qed.
Print Assumptions subst_value.
Print Assumptions link_proof.

Fixpoint link_program vs m := match vs with []=>m | v::rest=>link_program rest (vsubst1 m v) end.
Lemma link_equation vs : forall B m n,
 link vs (PEqC B m n)=PEqC B (link_program vs m) (link_program vs n).
Proof.
 induction vs as [|v rest IH];intros;[reflexivity|].
 change (link rest (PEqC (subst_cty var_vty var_cty B) (vsubst1 m v) (vsubst1 n v))=PEqC B (link_program rest (vsubst1 m v)) (link_program rest (vsubst1 n v))).
 rewrite instId'_cty;apply IH.
Qed.
Lemma linked_typed Γ Ω vs : imports Γ Ω vs -> forall B m,Γ ⊢Fc m:B -> Ω ⊢Fc link_program vs m:B.
Proof. induction 1;intros;[assumption|apply IHimports;eapply typed_vsubst1;eassumption]. Qed.
Theorem linked_equality Γ Ω vs B m n : pureG Γ -> Γ ⊢PLc m:B -> Γ ⊢PLc n:B ->
 Γ ⨾ [] ⨾ [] ⊩ PEqC B m n -> imports (Γ++Ω) Ω vs ->
 ctx_equiv FPL Ω (link_program vs m) (link_program vs n) B.
Proof.
 intros G M N D V;apply RawLogic.sound.
 - eapply linked_typed;[exact V|apply (proj2 (extends_program FPL) _ _ _ _ (proj2 use_source _ _ _ _ M)),extends_tail].
 - eapply linked_typed;[exact V|apply (proj2 (extends_program FPL) _ _ _ _ (proj2 use_source _ _ _ _ N)),extends_tail].
 - rewrite <-link_equation;exact (link_proof Γ [] Ω vs [] (PEqC B m n) G (Forall_nil _) (Forall_nil _)
    ltac:(apply L_Eq;constructor;assumption) D V).
Qed.
Print Assumptions linked_equality.
