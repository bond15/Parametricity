(* Annotation conversion, all quantifiers and ordinary cut preserve the
   original PL realizer semantics. An allocator which aborts therefore
   separates the native garbage equation even in the unmarked calculus. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Adequacy OblTests.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language AssertionSemantics.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Incomplete.
From Revive.FreshParam.Codexv2.Research.Consequence Require AnnotationLogic RawLogic.
Import ListNotations.

Lemma same_holds p q η γ δ : AnnotationLogic.same p q -> Dwf δ -> (holds η γ δ p <-> holds η γ δ q).
Proof.
 intros E W. pose proof (meaning_erase p η γ δ δ (Dwf_erel _ W) KProp) as X.
 pose proof (meaning_erase q η γ δ δ (Dwf_erel _ W) KProp) as Y.
 unfold AnnotationLogic.same in E; rewrite E in X;cbn [resp] in X,Y; unfold holds;tauto.
Qed.
Lemma same_context η γ δ : Dwf δ -> forall H J,Forall2 AnnotationLogic.same H J ->
 (forall q,In q J -> holds η γ δ q) -> forall p,In p H -> holds η γ δ p.
Proof.
 intros W H J R;induction R as [|p q H J E R IH];intros K z I;[inversion I|destruct I as [<-|I]].
 - apply (same_holds _ _ _ _ _ E W),K;left;reflexivity.
 - apply IH;[intros x X;apply K;right;exact X|exact I].
Qed.
Theorem ordinary_sound Γ Δ H p : AnnotationLogic.proof Γ Δ H p -> valid Γ Δ H p.
Proof.
 induction 1;eauto 3 using Revive.FreshParam.Soundness.soundness,sound_ImpI,sound_ImpE,sound_AllVI,sound_AllVE,
 sound_AllLI,sound_AllLE,sound_AllTVI,sound_AllTVE,sound_AllTCI,sound_AllTCE,sound_Subst.
 - intros η γ δ W G D K;apply (same_holds _ _ _ _ _ H1 W),IHproof;auto.
   eapply same_context;eassumption.
 - intros η γ δ W G D K;apply IHproof;auto.
Qed.

Lemma valid_equation_adequate Γ B M N :
  Γ ⊢PLc M : B -> Γ ⊢PLc N : B -> valid Γ [] [] (PEqC B M N) -> Γ ⊢PL M ≅ N : B.
Proof.
  intros HM HN HD. split; [exact HM | split; [exact HN |]]. intros C HC.
  assert (Hs : cequiv Γ M N B).
  { intros ρ γ γ' Hρ HG.
    assert (HGP : GrelP (eL ρ) Γ γ γ) by (intros x A E; exact (proj1 (proj2 (HG x A E)))).
    pose proof (HD (eL ρ) γ δ0 Dwf_δ0 HGP ltac:(intros [|i] τ E; discriminate)
                  ltac:(intros ψ [])) as H1.
    apply holds_PEqC in H1.
    pose proof (proj2 fundamental _ _ _ _ HN ρ γ γ' Hρ HG) as H2.
    destruct (tRC_sat (semC B) ρ Hρ) as [Hl _]. exact (Hl _ _ _ H1 H2). }
  pose proof (proj1 (ctx_cong _ _ _ _ Hs) C [] TObs HC) as HCs.
  set (η0 := PEnv (fun _ => boolPER) (fun _ => obsC)).
  pose proof (HCs (diag η0) var_uv var_uv (wf_diag η0) ltac:(intros [|x] A E; discriminate)) as H.
  rewrite !instId'_uc in H.
  apply same_outcome_erase.
  - exact (proj1 (plug_typed _ _ _ _ HM) _ _ _ HC).
  - exact (proj1 (plug_typed _ _ _ _ HN) _ _ _ HC).
  - exact (H [] [] perp_obs).
Qed.

Theorem private_allocation_missing : ~ RawLogic.proves [] [] [] Incomplete.law.
Proof.
 intro D;destruct D as (J&q&F&Q&D);inversion F;subst.
 inversion Q as [| | | | |? ? a ? b [L P] [K W]| | | | | | ];subst.
 pose proof (vtyped_image schematic [] _ _ _ (conj L P) basic_pl) as TypedLeft.
 inversion L;subst;inversion K;subst;inversion P;subst;inversion W;subst.
 pose proof (ordinary_sound _ _ _ _ D) as V.
 unfold Incomplete.unused,Incomplete.finish in *.
 repeat match goal with H:lowerC _ (New _ _) _ |- _ => inversion H;clear H;subst
                      | H:lowerC _ (Halt _) _ |- _ => inversion H;clear H;subst
                      | H:lowerV _ VTru _ |- _ => inversion H;clear H;subst end.
 apply (Incomplete.aborting_separates B), valid_equation_adequate.
 - change ([abstract_generator] ⊢PLv VThunk (comp schematic (generate (var_vl 0) TBool B Incomplete.finish)) : TU TObs) in TypedLeft.
   inversion TypedLeft;subst;assumption.
 - repeat constructor.
 - exact V.
Qed.
Print Assumptions ordinary_sound.
Print Assumptions private_allocation_missing.

(* The obstruction already arises for an ordinary definable unary predicate
   P(x) := x = thunk (halt true). It needs neither a predicate variable nor
   an exotic functional in the semantic domain. *)
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
Definition equals_finish := PEq (TU TObs) (var_vl 0) (VThunk Incomplete.finish).
Theorem exported_equality_not_substitutable :
 [TU TObs] ⨾ [] ⊢ₗF equals_finish:LProp /\
 ctx_equiv FPL [] Incomplete.unused Incomplete.finish TObs /\
 RawLogic.proves [] [] [] (instP_vl equals_finish (VThunk Incomplete.finish)) /\
 ~RawLogic.proves [] [] [] (instP_vl equals_finish (VThunk Incomplete.unused)).
Proof.
 split;[constructor;[apply T_Var;reflexivity|repeat constructor]|].
 split;[exact Incomplete.native_law|]. split;[|exact private_allocation_missing].
 change (RawLogic.proves [] [] [] (PEqC TObs Incomplete.finish Incomplete.finish)).
 apply RawLogic.translate;[intros [|i] A E;discriminate|constructor|constructor| |].
 - apply L_Eq;repeat constructor.
 - apply D_Refl;repeat constructor.
Qed.
Print Assumptions exported_equality_not_substitutable.
