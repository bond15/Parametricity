(* The repaired ground relation is determined by the ordinary FPL evaluator.
   At closed Obs it is exactly contextual equivalence, including agreement on
   error and on divergence. No totality or termination decision is needed. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Bridge Require Import TTSound WrapperSubst.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import NativeEquality NativeProbe.
Import ListNotations.

Definition observes_at_ground m n :=
  forall o, reached [] m o <-> reached [] n o.

Lemma substitution_related m :
  FPL ∣ [] ∣ [] ⊢c m:TObs ->
  forall left right, proof_observation (comp left m) (comp right m).
Proof.
  intros T left right Σ HG.
  iPoseProof (ttfund_c [] m TObs T) as "H".
  set (δ := @KEnv Σ (fun _ _ => False%I) (fun _ _ => False%I)).
  iSpecialize ("H" $! δ left right with "[]").
  { iIntros "!>" ([|i] A Hi); discriminate. }
  iApply ("H" $! [] [] with "[]"); done.
Qed.

Lemma native_inclusion m n :
  FPL ∣ [] ∣ [] ⊢c m:TObs -> FPL ∣ [] ∣ [] ⊢c n:TObs ->
  (forall o, reached [] m o -> reached [] n o) ->
  forall Σ (HG:fplG Σ), ⊢ qC true [] m n TObs.
Proof.
  intros M N I Σ HG.
  iIntros "!>" (δ left right) "_".
  iIntros "!>" (k l) "%K". change ((k,l) = ([],[])) in K. injection K as -> ->.
  iApply (OE_mono_right _ (comp ident m) _).
  - intros h o E. rewrite identical in E.
    apply (operational_OE _ _ (substitution_related n N ident right) [] h o).
    rewrite identical. apply I. exact (proj2 (closed_ground_store m M h o) E).
  - iApply (substitution_related m M left ident).
Qed.

Theorem ground_identity_extension m n :
  FPL ∣ [] ∣ [] ⊢c m:TObs -> FPL ∣ [] ∣ [] ⊢c n:TObs ->
  (observes_at_ground m n <-> ctx_equiv FPL [] m n TObs).
Proof.
  intros M N; split.
  - intro E. apply native_sound; try assumption.
    + apply native_inclusion; try assumption. intros o; apply E.
    + apply native_inclusion; try assumption. intros o; apply E.
  - intros E o. exact (contextual_closing_heap [] TObs m n CHole E (CT_Hole FPL [] TObs) [] o).
Qed.

Corollary ground_relation_is_unique R :
  (forall m n, FPL ∣ [] ∣ [] ⊢c m:TObs -> FPL ∣ [] ∣ [] ⊢c n:TObs ->
               (R m n <-> ctx_equiv FPL [] m n TObs)) ->
  forall m n, FPL ∣ [] ∣ [] ⊢c m:TObs -> FPL ∣ [] ∣ [] ⊢c n:TObs ->
              (R m n <-> observes_at_ground m n).
Proof.
  intros H m n M N. exact (iff_trans (H m n M N) (iff_sym (ground_identity_extension m n M N))).
Qed.
Print Assumptions ground_identity_extension.
Print Assumptions ground_relation_is_unique.

Lemma final_stuck h o h' m : ~ step h (final o) h' m.
Proof. destruct o as [[|]|]; intros S; inversion S. Qed.

Lemma finished_agree h m h1 p :
  steps h m h1 p -> forall h2 q, steps h m h2 q ->
  (forall k t, ~step h1 p k t) -> (forall k t, ~step h2 q k t) -> p = q.
Proof.
  induction 1 as [s x|s x t y u z S Rest IH]; intros h2 q Other A B.
  - inversion Other; subst; [reflexivity|exfalso; eapply A; eassumption].
  - inversion Other as [| ? ? t' y' ? ? F Tail]; subst.
    + exfalso; eapply B; exact S.
    + destruct (step_det _ _ _ _ S _ _ F) as [-> ->]. eapply IH; eassumption.
Qed.

Lemma event_unique h m a b : reached h m a -> reached h m b -> a = b.
Proof.
  intros [u A] [v B].
  pose proof (finished_agree _ _ _ _ A _ _ B (final_stuck _ _) (final_stuck _ _)) as E.
  destruct a as [[|]|], b as [[|]|]; cbn in E; congruence.
Qed.

Theorem equality_to_answer m o :
  FPL ∣ [] ∣ [] ⊢c m:TObs ->
  (ctx_equiv FPL [] m (final o) TObs <-> reached [] m o).
Proof.
  intro M.
  assert (T : FPL ∣ [] ∣ [] ⊢c final o:TObs) by (destruct o as [[|]|]; repeat constructor).
  assert (V : reached [] (final o) o) by (exists []; constructor).
  rewrite -(ground_identity_extension _ _ M T).
  split.
  - intro H. exact (proj2 (H o) V).
  - intros R e. split; intro Q.
    + rewrite <-(event_unique _ _ _ _ R Q). exact V.
    + rewrite <-(event_unique _ _ _ _ V Q). exact R.
Qed.

(* This logical formula uses only equality to the individual finite answers.
   Agreement on divergence is expressed by the absence of all three answers. *)
Corollary observable_ground_formula m n :
  FPL ∣ [] ∣ [] ⊢c m:TObs -> FPL ∣ [] ∣ [] ⊢c n:TObs ->
  (ctx_equiv FPL [] m n TObs <->
   forall e, ctx_equiv FPL [] m (final e) TObs <-> ctx_equiv FPL [] n (final e) TObs).
Proof.
  intros M N. rewrite -(ground_identity_extension m n M N). unfold observes_at_ground.
  split; intros E e.
  - rewrite (equality_to_answer m e M) (equality_to_answer n e N). apply E.
  - rewrite -(equality_to_answer m e M) -(equality_to_answer n e N). apply E.
Qed.
Print Assumptions observable_ground_formula.
