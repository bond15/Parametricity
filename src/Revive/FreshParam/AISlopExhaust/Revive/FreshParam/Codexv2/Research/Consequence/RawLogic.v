(* A sequent of ordinary FPL assertions. The implicit result types selected
   when compiling a program can be chosen independently at each inference.
   Their erasures agree, including at higher-order predicate applications. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Literal Marked Presentation AssertionShape.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import ValueInstantiation.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Parametric Require Local.
From Revive.FreshParam.Codexv2.Research.Consequence Require AnnotationLogic Certificate FreeAlgebra BoundaryOnly Linking.
Import ListNotations.
Definition derives e Γ Δ H p := exists J q, Forall2 (formula e Γ) H J /\ formula e Γ p q /\
 AnnotationLogic.proof (hG e Γ) (map (hL e) Δ) J q.
Definition proves := derives schematic.
Lemma same_readings e Γ H J K : Forall2 (formula e Γ) H J -> Forall2 (formula e Γ) H K ->
 Forall2 AnnotationLogic.same J K.
Proof.
 intros T;revert K;induction T;intros K D;inversion D;subst;constructor;auto.
 unfold AnnotationLogic.same;etransitivity;[eapply annotation_independence;eassumption|symmetry;eapply annotation_independence;eassumption].
Qed.
Theorem any_reading e Γ Δ H p : derives e Γ Δ H p -> forall J q, Forall2 (formula e Γ) H J -> formula e Γ p q ->
 AnnotationLogic.proof (hG e Γ) (map (hL e) Δ) J q.
Proof.
 intros (K&r&Ks&R&D) J q Js Q;eapply AnnotationLogic.annotations;[exact (same_readings _ _ _ _ _ Ks Js)| |exact D].
 unfold AnnotationLogic.same;transitivity (AssertionShape.direct e Γ p);[apply annotation_independence,R|symmetry;apply annotation_independence,Q].
Qed.
Lemma uniform Γ Δ H p : Language.proves Γ Δ H p -> proves Γ Δ H p.
Proof. intros (J&q&Jt&Q&D);exists J,q;auto using AnnotationLogic.original. Qed.
Theorem translate Γ Δ H p : pureG Γ -> Forall (fun t=>plL t=true) Δ ->
 Forall (fun h=>Γ ⨾ Δ ⊢ₗ h:LProp) H -> Γ ⨾ Δ ⊢ₗ p:LProp -> Γ ⨾ Δ ⨾ H ⊩ p -> proves Γ Δ H p.
Proof. intros;apply uniform,Literal.embed;assumption. Qed.

Theorem cut e Γ Δ H p q : derives e Γ Δ H p -> derives e Γ Δ (p::H) q -> derives e Γ Δ H q.
Proof.
 intros D (J&r&Js&R&F);inversion Js;subst;do 2 eexists;split;[eassumption|split;[exact R|]].
 eapply AnnotationLogic.cut;[eapply any_reading;[exact D|eassumption|eassumption]|exact F].
Qed.
Theorem implication_intro e Γ Δ H p q : derives e Γ Δ (p::H) q -> derives e Γ Δ H (PImp p q).
Proof.
 intros (J&r&T&R&D);inversion T;subst;do 2 eexists;split;[eassumption|split;[constructor;eassumption|apply AnnotationLogic.implication_intro,D]].
Qed.
Theorem implication_elim e Γ Δ H p q : derives e Γ Δ H (PImp p q) -> derives e Γ Δ H p -> derives e Γ Δ H q.
Proof.
 intros (J&r&T&R&D) E;inversion R;subst;do 2 eexists;split;[exact T|split;[eassumption|]].
 eapply AnnotationLogic.implication_elim;[exact D|eapply any_reading;eassumption].
Qed.
Theorem sound Γ B m n : Γ ⊢Fc m:B -> Γ ⊢Fc n:B -> proves Γ [] [] (PEqC B m n) -> ctx_equiv FPL Γ m n B.
Proof.
 intros M N (J&q&T&R&D);inversion T;subst;inversion R as [| | | | |? ? a ? b [L P] [K Q]| | | | | | ];subst.
 inversion L;subst;inversion K;subst;inversion P;subst;inversion Q;subst.
 apply FreeAlgebra.sound_link;[exact M|exact N|].
 do 2 eexists;split;[eapply (Certificate.component_valid Γ B m n);[split;eassumption|split;eassumption|]|repeat split;eassumption].
 pose proof (AnnotationLogic.sound _ _ _ _ D) as V;unfold hG,backend in V;rewrite map_app,map_map in V;exact V.
Qed.
Theorem value_elim e Γ Δ H A p v : plenv e -> A::Γ ⨾ Δ ⊢ₗF p:LProp -> Γ ⊢Fv v:A ->
 derives e Γ Δ H (PAllV A p) -> derives e Γ Δ H (instP_vl p v).
Proof.
 intros E P V (J&q&T&Q&D);inversion Q;subst.
 destruct (vi_total _ _ _ V) as [w W].
 do 2 eexists;split;[exact T|split;[eapply instantiate_value;[eassumption|exact W]|]].
 eapply AnnotationLogic.value_elim;[eapply vtyped_image;[exact W|exact E]|exact D].
Qed.
Theorem keyed_elim Γ Δ H B p f :
 TU (TAllV B)::Γ ⨾ Δ ⊢ₗF p:LProp -> Γ ⊢Fc f:TAllV (TArr Local.local_case B) ->
 proves Γ Δ H (PAllV (TU (TAllV B)) p) -> proves Γ Δ H (instP_vl p (VThunk (Local.seal f))).
Proof. intros;apply (value_elim _ _ _ _ (TU (TAllV B)));auto using basic_pl,T_Thunk,Local.seal_typed. Qed.
Theorem transport_import Γ Δ K B H p f :
 pureG Γ -> plC B=true -> Forall (fun t=>plL t=true) Δ -> Weakening.extends Γ K ->
 Forall (fun h=>TU (TAllV B)::Γ ⨾ Δ ⊢ₗ h:LProp) H ->
 TU (TAllV B)::Γ ⨾ Δ ⊢ₗ p:LProp -> TU (TAllV B)::Γ ⨾ Δ ⨾ H ⊩ p ->
 K ⊢Fc f:TAllV (TArr Local.local_case B) ->
 proves K Δ (map (fun h=>instP_vl h (VThunk (Local.seal f))) H) (instP_vl p (VThunk (Local.seal f))).
Proof.
 intros G TB PD W TH T D F;destruct (BoundaryOnly.plug_keyed _ _ _ _ _ _ _ G TB PD W TH T D F) as (J&q&Jt&Qt&Q).
 apply uniform;pose proof (Marked.forget id K Δ J q Q) as E;unfold FreshFormulas.normalized_proves in E.
 rewrite Presentation.leaves_identity in E.
 assert (Id:forall xs,map (FreshFormulas.map_values id) xs=xs) by (induction xs;cbn;[reflexivity|f_equal;auto using Presentation.leaves_identity]).
 now rewrite Id,Jt,Qt in E.
Qed.
Print Assumptions translate.
Print Assumptions cut.
Print Assumptions sound.
Print Assumptions transport_import.
