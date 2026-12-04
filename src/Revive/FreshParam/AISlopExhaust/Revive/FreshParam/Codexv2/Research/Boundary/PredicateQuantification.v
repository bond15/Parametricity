(* At higher logical sorts a representative is a logical expression.
   Leibniz equality expresses identification of representatives without
   requiring computation rules for logical abstraction. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived Translate.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Reindex Marked TypedDisplay.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Native Presentation.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import LogicalGraph.
Import ListNotations.

Definition indist t u v := PAllL (LArrL t LProp) (PImp (LAppL (var_ltm 0) (lift_ltm u)) (LAppL (var_ltm 0) (lift_ltm v))).
Definition at_key t w := indist t (var_ltm 0) (lift_ltm w).
Definition protected ρ τ w p := PAllL ρ (PAllL τ (PImp (at_key τ w) (lift_ltm p))).

Lemma indist_reflexive G D H t x : G ⨾ D ⨾ H ⊩ indist t x x.
Proof. apply D_AllLI,D_ImpI,D_Hyp;left;reflexivity. Qed.
Lemma inst_indist t p q x : instP_ltm (indist t p q) x=indist t (instP_ltm p x) (instP_ltm q x).
Proof.
 unfold instP_ltm,indist,lift_ltm;cbn [subst_ltm];rewrite instId'_lty.
 f_equal;f_equal;f_equal;rewrite renSubst_ltm,substRen_ltm;apply ext_ltm;intros [|i];unfold_ups;cbn;asimpl;reflexivity.
Qed.
Lemma diagonal_key t w : instP_ltm (at_key t w) w=indist t w w.
Proof. unfold at_key;rewrite inst_indist,inst_lift_ltm;reflexivity. Qed.
Lemma eliminate_self_pred p : instP_ltm (ren_ltm id id id (up_ren shift) p) (var_ltm 0)=p.
Proof. unfold instP_ltm;rewrite renSubst_ltm;apply idSubst_ltm;intros [|i];reflexivity. Qed.
Lemma twice_pred p : instP_ltm (ren_ltm id id id (up_ren shift) (ren_ltm id id id (up_ren shift) p)) (var_ltm 1)=lift_ltm p.
Proof. unfold instP_ltm,lift_ltm;rewrite renRen_ltm,renSubst_ltm,rinstInst'_ltm;apply ext_ltm;intros [|i];reflexivity. Qed.
Lemma open_pred_assumption G D H τ p : G ⨾ D ⨾ H ⊩ lift_ltm (PAllL τ p) -> G ⨾ D ⊢ₗ var_ltm 0:τ -> G ⨾ D ⨾ H ⊩ p.
Proof. intros Hf V;rewrite <-(eliminate_self_pred p);eapply D_AllLE;[|exact V].
 unfold lift_ltm in Hf;cbn [ren_ltm] in Hf;rewrite rinstId'_lty in Hf;exact Hf. Qed.
Lemma protect_from G D H ρ τ w p : G ⨾ D ⨾ H ⊩ PImp (PAllL ρ p) (protected ρ τ w p).
Proof.
 apply D_ImpI,D_AllLI,D_AllLI,D_ImpI.
 rewrite <-(twice_pred p);eapply D_AllLE;[|apply L_Var;reflexivity].
 apply D_Hyp;right;left;unfold lift_ltm;cbn [ren_ltm];now rewrite !rinstId'_lty.
Qed.
Lemma protect_to G D H ρ τ w p : G ⨾ ρ::D ⊢ₗ w:τ ->
 G ⨾ D ⨾ H ⊩ PImp (protected ρ τ w p) (PAllL ρ p).
Proof.
 intro W;apply D_ImpI,D_AllLI;set (H':=map lift_ltm (protected ρ τ w p::H)).
 assert (A:G ⨾ ρ::D ⨾ H' ⊩ PAllL τ (PImp (at_key τ w) (lift_ltm p))).
 { eapply open_pred_assumption;[apply D_Hyp;left;reflexivity|apply L_Var;reflexivity]. }
 pose proof (D_AllLE _ _ _ _ _ _ A W) as I.
 change (G ⨾ ρ::D ⨾ H' ⊩ PImp (instP_ltm (at_key τ w) w) (instP_ltm (lift_ltm p) w)) in I.
 rewrite diagonal_key,inst_lift_ltm in I;eapply D_ImpE;[exact I|apply indist_reflexive].
Qed.

Lemma move_native_l G D p t u : G ⨾ D ⊢ₗF p:t -> G ⨾ u::D ⊢ₗF lift_ltm p:t.
Proof. intro T;exact (rename_logic_typed _ _ _ _ T shift (u::D) (fun i U E=>E)). Qed.
Lemma move_code_l G D p t u : G ⨾ D ⊢ₗ p:t -> G ⨾ u::D ⊢ₗ lift_ltm p:t.
Proof. intro T;pose proof (retype_code _ _ _ _ T id id id shift G (u::D) (same_scope G) (lscope_wk D u)) as Q.
 now rewrite rinstId'_lty in Q. Qed.
Lemma lift_representation e G p q : formula e G p q -> formula e G (lift_ltm p) (lift_ltm q).
Proof. intro F;exact (represented_renaming _ _ _ _ F id id id id id shift e G (place_id e G)). Qed.
Lemma logical_formation G D t x y : G ⨾ D ⊢ₗF x:t -> G ⨾ D ⊢ₗF y:t -> G ⨾ D ⊢ₗF indist t x y:LProp.
Proof. intros X Y;apply FL_AllL,FL_Imp;eapply FL_AppL;[apply FL_Var;reflexivity|apply move_native_l,X|
 apply FL_Var;reflexivity|apply move_native_l,Y]. Qed.
Lemma logical_code G D t x y : plL t=true -> G ⨾ D ⊢ₗ x:t -> G ⨾ D ⊢ₗ y:t -> G ⨾ D ⊢ₗ indist t x y:LProp.
Proof. intros T X Y;apply L_AllL;[cbn;now rewrite T|]. apply L_Imp;eapply L_AppL;[apply L_Var;reflexivity|apply move_code_l,X|
 apply L_Var;reflexivity|apply move_code_l,Y]. Qed.
Lemma represented_logical e G t x y u v : formula e G x u -> formula e G y v ->
 formula e G (indist t x y) (indist (hL e t) u v).
Proof. intros U V;apply I_allL,I_imp;apply I_predapp;try constructor;apply lift_representation;assumption. Qed.

Definition underlying_key {e G D ρ τ} (P:plenv e) (w:Marked.expression id e G (ρ::D) τ) : Marked.assertion id e G (τ::ρ::D).
Proof.
 refine {|surface:=at_key τ (surface w);code:=at_key (hL e τ) (code w)|}.
 - apply logical_formation;[apply FL_Var;reflexivity|apply move_native_l,native_formation].
 - rewrite Presentation.leaves_identity;apply represented_logical;[constructor|apply lift_representation].
   pose proof (elaborates w) as W;now rewrite Presentation.leaves_identity in W.
 - apply logical_code;[apply pl_hL,P|apply L_Var;reflexivity|apply move_code_l;exact (code_formation w)].
Defined.
Definition key_mark {e G D ρ τ} (P:plenv e) (w:Marked.expression id e G (ρ::D) τ) : Native.assertion e G (τ::ρ::D).
Proof.
 pose (k:=underlying_key P w);exact {|display:=surface k;interpretation:=k;
  exhibits:=identities _ Native.reflexive _ _ _ _ (native_formation k)|}.
Defined.
Definition quantified {e G D ρ τ} (P:plenv e) (w:Marked.expression id e G (ρ::D) τ) (p:Native.assertion e G (ρ::D)) :=
 TypedDisplay.allL ρ P (TypedDisplay.allL τ P (TypedDisplay.implication (key_mark P w) (TypedDisplay.wkL Native.reindex τ p))).
Lemma display_quantified {e G D ρ τ} P (w:Marked.expression id e G (ρ::D) τ) (p:Native.assertion e G (ρ::D)) :
 display (quantified P w p)=protected ρ τ (surface w) (display p).
Proof. reflexivity. Qed.
Lemma read_quantified {e G D ρ τ} P (w:Marked.expression id e G (ρ::D) τ) (p:Native.assertion e G (ρ::D)) :
 code (interpretation (quantified P w p))=protected (hL e ρ) (hL e τ) (code w) (code (interpretation p)).
Proof. reflexivity. Qed.
Theorem logical_key {e G D ρ τ} P (w:Marked.expression id e G (ρ::D) τ) (p:Native.assertion e G (ρ::D)) H :
 Native.sequent H (TypedDisplay.implication (TypedDisplay.allL ρ P p) (quantified P w p)) /\
 Native.sequent H (TypedDisplay.implication (quantified P w p) (TypedDisplay.allL ρ P p)).
Proof. split;[apply protect_from|apply protect_to;exact (code_formation w)]. Qed.
Definition paired_quantifier τ p := protected τ (public_sort τ) (representative τ (var_ltm 0)) p.
Theorem all_logical_quantification {e G D τ} P (p:Native.assertion e G (τ::D)) :
 exists q:Native.assertion e G D, display q=paired_quantifier τ (display p) /\
 forall H,Native.sequent H (TypedDisplay.implication (TypedDisplay.allL τ P p) q) /\
          Native.sequent H (TypedDisplay.implication q (TypedDisplay.allL τ P p)).
Proof.
 pose proof (representative_typed τ G (τ::D) (var_ltm 0) ltac:(apply FL_Var;reflexivity)) as J.
 destruct (Marked.all_expressions id e G (τ::D) _ _ (fun _ _ _ V=>V) P J) as (w & W).
 exists (quantified P w p);split;[rewrite display_quantified,W;reflexivity|intro;apply logical_key].
Qed.
Print Assumptions logical_key.
Print Assumptions all_logical_quantification.
