(* A split projection, built solely from the two interface adapters. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import
  OpenCharacterization Reentry OpenAdapters TTSound TTOpen MixedConversion TTBoundary.
Import ListNotations.

Section interface.
Context (Γ : list vty) (B : cty).
Hypothesis HG : Forall (fun A => plV A = true) Γ.
Hypothesis HB : plC B = true.

Local Notation old := (ctx_equiv FPL Γ).
Local Notation new := (ctx_equiv FPL (map trV Γ)).
Definition expose := cross_program false true Γ B.
Definition hide := cross_program true false Γ B.
Definition project (p : cm) := expose (hide p).

Lemma expose_typed m : FPL ∣ [] ∣ Γ ⊢c m : B ->
 FPL ∣ [] ∣ map trV Γ ⊢c expose m : trC B.
Proof.
 intro H. change (FPL ∣ [] ∣ map (viewV true) Γ ⊢c cross_program false true Γ B m : viewC true B).
 apply cross_typed; [exact HG|exact HB|now rewrite plain_map].
Qed.

Lemma hide_typed p : FPL ∣ [] ∣ map trV Γ ⊢c p : trC B ->
 FPL ∣ [] ∣ Γ ⊢c hide p : B.
Proof. apply reenter_typed;assumption. Qed.

Lemma expose_respects m n : old m n B -> new (expose m) (expose n) (trC B).
Proof.
 intro H. apply (cross_congruence false true Γ B m n HG HB). now rewrite plain_map.
Qed.

Lemma hide_respects p q : new p q (trC B) -> old (hide p) (hide q) B.
Proof.
 intro H. pose proof (cross_congruence true false Γ B p q HG HB H) as H'. now rewrite plain_map in H'.
Qed.

Lemma hide_expose m : FPL ∣ [] ∣ Γ ⊢c m : B -> old (hide (expose m)) m B.
Proof.
 intro HT.
 pose proof (eta_typed _ _ _ HG HB HT) as HE.
 eapply ctx_equiv_trans with (N := plain_eta Γ B (plain_eta Γ B m)).
 2: { eapply ctx_equiv_trans; eapply plain_eta_contextual; eassumption. }
 apply native_sound.
 - apply hide_typed,expose_typed,HT.
 - apply eta_typed;assumption.
 - intros. change (⊢ present_qC (mode literal) Γ (hide (expose m)) (plain_eta Γ B (plain_eta Γ B m)) B).
   rewrite -(ordinary_endpoint literal _ _ _ _ eq_refl).
   iApply (cross_related right_literal literal _ _ _ _ HG HB).
   iApply (cross_related literal right_literal _ _ _ _ HG HB).
   rewrite (ordinary_endpoint literal _ _ _ _ eq_refl). iApply (ttfund_c _ _ _ HT).
 - intros. change (⊢ present_qC (mode literal) Γ (plain_eta Γ B (plain_eta Γ B m)) (hide (expose m)) B).
   rewrite -(ordinary_endpoint literal _ _ _ _ eq_refl).
   iApply (cross_related left_literal literal _ _ _ _ HG HB).
   iApply (cross_related literal left_literal _ _ _ _ HG HB).
   rewrite (ordinary_endpoint literal _ _ _ _ eq_refl). iApply (ttfund_c _ _ _ HT).
Qed.

Theorem project_idempotent p : FPL ∣ [] ∣ map trV Γ ⊢c p : trC B ->
 new (project (project p)) (project p) (trC B).
Proof. intro HT. apply expose_respects,hide_expose,hide_typed,HT. Qed.

Theorem project_image p :
 new (project p) p (trC B) <->
 exists m, FPL ∣ [] ∣ Γ ⊢c m : B /\ new (expose m) p (trC B).
Proof.
 split.
 - intro H. exists (hide p). split;[apply hide_typed;exact (proj1 (proj2 H))|exact H].
 - intros (m & HT & H). eapply ctx_equiv_trans;[|exact H].
   apply expose_respects. eapply ctx_equiv_trans;[apply hide_respects,ctx_equiv_sym,H|apply hide_expose,HT].
Qed.

Theorem expose_fully_faithful m n : FPL ∣ [] ∣ Γ ⊢c m : B -> FPL ∣ [] ∣ Γ ⊢c n : B ->
 (new (expose m) (expose n) (trC B) <-> old m n B).
Proof.
 intros Hm Hn. split;[intro H|apply expose_respects].
 eapply ctx_equiv_trans;[apply ctx_equiv_sym,hide_expose,Hm|].
 eapply ctx_equiv_trans;[apply hide_respects,H|apply hide_expose,Hn].
Qed.

Lemma hide_translation m : Γ ⊢PLc m : B -> old (hide (trc m)) m B.
Proof.
 intro HT. pose proof (proj2 AlgebraAdequacy.embed_typed _ _ _ _ HT) as HT'.
 eapply ctx_equiv_trans with (N := plain_eta Γ B m); [|apply plain_eta_contextual; assumption].
 apply native_sound.
 - apply hide_typed. exact (proj2 tr_typed _ _ _ _ HT).
 - apply eta_typed;assumption.
 - intros. change (⊢ present_qC (mode literal) Γ (hide (trc m)) (plain_eta Γ B m) B).
   rewrite -(ordinary_endpoint literal _ _ _ _ eq_refl).
   iApply (cross_related right_literal literal _ _ _ _ HG HB).
   rewrite (ordinary_endpoint right_literal _ _ _ _ eq_refl).
   iApply (proj2 (proj2 raw_translated _ _ _ _ HT)).
 - intros. change (⊢ present_qC (mode literal) Γ (plain_eta Γ B m) (hide (trc m)) B).
   rewrite -(ordinary_endpoint literal _ _ _ _ eq_refl).
   iApply (cross_related left_literal literal _ _ _ _ HG HB).
   rewrite (ordinary_endpoint left_literal _ _ _ _ eq_refl).
   iApply (proj1 (proj2 raw_translated _ _ _ _ HT)).
Qed.

Theorem project_translation m : Γ ⊢PLc m : B ->
 new (project (trc m)) (WG Γ B (trc m)) (trC B).
Proof.
 intro H. eapply ctx_equiv_trans;[apply expose_respects,hide_translation,H|].
 apply wrapped_is_open_boundary; assumption.
Qed.

(* Two uses of the paper wrapper, on an arbitrary target term, factor exactly
   through the ordinary interface. No PL typing derivation is needed. *)
Lemma double_wrap p : FPL ∣ [] ∣ map trV Γ ⊢c p : trC B ->
 new (project p) (WG Γ B (WG Γ B p)) (trC B).
Proof.
 intro HT. apply native_sound.
 - apply expose_typed,hide_typed,HT.
 - apply WG_typed,WG_typed,HT.
 - intros. rewrite -!public_program.
   rewrite -(native_endpoint true). iApply (cross_related left_literal public _ _ _ _ HG HB).
   iApply (cross_related public left_literal _ _ _ _ HG HB).
   rewrite (native_endpoint true). iApply (ttfund_c _ _ _ HT).
 - intros. rewrite -!public_program.
   rewrite -(native_endpoint true). iApply (cross_related right_literal public _ _ _ _ HG HB).
   iApply (cross_related public right_literal _ _ _ _ HG HB).
   rewrite (native_endpoint true). iApply (ttfund_c _ _ _ HT).
Qed.

Lemma wrap_exposed m : FPL ∣ [] ∣ Γ ⊢c m : B ->
 new (WG Γ B (expose m)) (expose m) (trC B).
Proof.
 intro HT. eapply ctx_equiv_trans with (N := expose (plain_eta Γ B m)).
 2: { apply expose_respects,plain_eta_contextual;assumption. }
 apply native_sound.
 - apply WG_typed,expose_typed,HT.
 - apply expose_typed,eta_typed;assumption.
 - intros. rewrite -public_program -(native_endpoint true).
   iApply (cross_related right_literal public _ _ _ _ HG HB).
   iApply (cross_related literal right_literal _ _ _ _ HG HB).
   rewrite (ordinary_endpoint literal _ _ _ _ eq_refl). iApply (ttfund_c _ _ _ HT).
 - intros. rewrite -public_program -(native_endpoint true).
   iApply (cross_related left_literal public _ _ _ _ HG HB).
   iApply (cross_related literal left_literal _ _ _ _ HG HB).
   rewrite (ordinary_endpoint literal _ _ _ _ eq_refl). iApply (ttfund_c _ _ _ HT).
Qed.

Lemma wrap_respects p q :
 new p q (trC B) -> new (WG Γ B p) (WG Γ B q) (trC B).
Proof. intro H. rewrite -!public_program. exact (cross_congruence true true Γ B p q HG HB H). Qed.

Theorem wrapped_translations_fixed m : Γ ⊢PLc m : B ->
 new (WG Γ B (WG Γ B (trc m))) (WG Γ B (trc m)) (trC B).
Proof.
 intro H. eapply ctx_equiv_trans;[apply ctx_equiv_sym,double_wrap;exact (proj2 tr_typed _ _ _ _ H)|].
 exact (project_translation m H).
Qed.

Theorem wrapper_fixed_iff_image p : FPL ∣ [] ∣ map trV Γ ⊢c p : trC B ->
 (new (WG Γ B p) p (trC B) <-> exists m, FPL ∣ [] ∣ Γ ⊢c m : B /\ new (expose m) p (trC B)).
Proof.
 intro HT;split.
 - intro HW. apply project_image. eapply ctx_equiv_trans;[apply double_wrap,HT|].
   eapply ctx_equiv_trans;[apply wrap_respects,HW|exact HW].
 - intros (m & Hm & Hp). eapply ctx_equiv_trans;[apply wrap_respects,ctx_equiv_sym,Hp|].
   eapply ctx_equiv_trans;[apply wrap_exposed,Hm|exact Hp].
Qed.

End interface.
Print Assumptions hide_expose.
Print Assumptions project_idempotent.
Print Assumptions project_translation.
