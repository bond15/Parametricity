(* A derived introduction and elimination rule at a public-key context.
   Its free term parameter has a pair of related assignments.  The conclusion
   is an ordinary native FPL contextual equivalence at a universal type. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From Stdlib Require Import List.
Import ListNotations.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import TTSound WrapperSubst.
From Revive.FreshParam.CodexSound.Repaired.Keyed Require Import PairedScope.

Section scoped.
Context `{fplG Σ}.
Definition scoped_all (B : cty) (M N : cm) : iProp Σ :=
  □ ∀ δ ζ ξ a b, ⌜val ζ 0 = VName a ∧ val ξ 0 = VName b⌝ →
    named a b boolean -∗
    ∀ A A' (R : @VR Σ), tC true B (kconsV R δ)
                      (TAppV (comp ζ M) A) (TAppV (comp ξ N) A').

Lemma scoped_universal_rule B M N :
  qC true public M N (TAllV B) ⊣⊢ scoped_all B M N.
Proof.
  iSplit.
  - iIntros "#H !>" (δ ζ ξ a b [Hz Hx]) "#ab". iIntros (A A' R).
    iPoseProof ("H" $! δ ζ ξ with "[]") as "Hclosed".
    { by iApply (public_environment _ _ _ _ _ Hz Hx with "ab"). }
    iEval (rewrite tC_allV_raw) in "Hclosed".
    iApply ("Hclosed" $! A A' R).
  - iIntros "#H !>" (δ ζ ξ) "#G".
    iDestruct ("G" $! 0 (TCase TBool) with "[%]") as (a b Eq) "#ab"; [done|].
    injection Eq as Hz Hx. rewrite tC_allV_raw.
    iIntros "!>" (A A' R). iApply ("H" $! δ ζ ξ a b with "[%] ab"); done.
Qed.

(* A logical relation can be replaced by any pointwise equivalent predicate,
   under every FPL type constructor, including nested quantifiers and Case. *)
Lemma relation_extensionality B δ (R S : @VR Σ) M N :
  (∀ p, R p ⊣⊢ S p) →
  tC true B (kconsV R δ) M N ⊣⊢ tC true B (kconsV S δ) M N.
Proof.
  intros Eq. apply TT_proper; intros p.
  pose proof (proj2 (kren true) B id id (kconsV R δ) (kconsV S δ)) as Hren.
  rewrite rinstId'_cty in Hren. apply Hren; [intros [|n] q; [apply Eq|reflexivity]|reflexivity].
Qed.

(* Specializing X at a FPL value type uses that type's own binary
   interpretation, with its higher-order clauses intact. *)
Lemma scoped_type_substitution B A δ M N :
  tC true B (kconsV (tV true A δ) δ) M N ⊣⊢ tC true (vinst B A) δ M N.
Proof. apply TT_proper; intro p. symmetry. apply kvinst. Qed.
End scoped.

Theorem scoped_contextual_equivalence B M N :
  FPL ∣ [] ∣ public ⊢c M : TAllV B →
  FPL ∣ [] ∣ public ⊢c N : TAllV B →
  (∀ Σ (HG : fplG Σ), ⊢ @scoped_all Σ HG B M N) →
  (∀ Σ (HG : fplG Σ), ⊢ @scoped_all Σ HG B N M) →
  public ⊢FPL M ≅ N : TAllV B.
Proof.
  intros HM HN LR RL. apply native_sound; auto.
  - intros. rewrite scoped_universal_rule. apply LR.
  - intros. rewrite scoped_universal_rule. apply RL.
Qed.

Print Assumptions scoped_universal_rule.
Print Assumptions relation_extensionality.
Print Assumptions scoped_type_substitution.
Print Assumptions scoped_contextual_equivalence.
