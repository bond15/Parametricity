(* The ordinary proof rules plus congruence for type annotations erased by
   the typed program semantics. Logical type annotations remain significant. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require AssertionShape.
From Revive.FreshParam.Codex.ScriptReplay Require Import Soundness.
From Revive.FreshParam.Codexv2.Research.Consequence Require Import RawInterpretation.
Import ListNotations.

Definition same (p q:ltm) := AssertionShape.erase p=AssertionShape.erase q.
Inductive proof : list vty -> list lty -> list ltm -> ltm -> Prop :=
| original Γ Δ H p : Γ ⨾ Δ ⨾ H ⊩ p -> proof Γ Δ H p
| annotations Γ Δ H J p q : Forall2 same H J -> same p q -> proof Γ Δ H p -> proof Γ Δ J q
| cut Γ Δ H p q : proof Γ Δ H p -> proof Γ Δ (p::H) q -> proof Γ Δ H q
| implication_intro Γ Δ H p q : proof Γ Δ (p::H) q -> proof Γ Δ H (PImp p q)
| implication_elim Γ Δ H p q : proof Γ Δ H (PImp p q) -> proof Γ Δ H p -> proof Γ Δ H q
| value_intro Γ Δ H A p : proof (A::Γ) Δ (map lift_vl H) p -> proof Γ Δ H (PAllV A p)
| value_elim Γ Δ H A p v : Γ ⊢PLv v:A -> proof Γ Δ H (PAllV A p) -> proof Γ Δ H (instP_vl p v)
| logical_intro Γ Δ H t p : proof Γ (t::Δ) (map lift_ltm H) p -> proof Γ Δ H (PAllL t p)
| logical_elim Γ Δ H t p x : Γ ⨾ Δ ⊢ₗ x:t -> proof Γ Δ H (PAllL t p) -> proof Γ Δ H (instP_ltm p x)
| vtype_intro Γ Δ H p : proof (shiftV Γ) (shiftLV Δ) (map lift_vty H) p -> proof Γ Δ H (PAllTV p)
| vtype_elim Γ Δ H p A : plV A=true -> proof Γ Δ H (PAllTV p) -> proof Γ Δ H (instP_vty p A)
| ctype_intro Γ Δ H p : proof (shiftC Γ) (shiftLC Δ) (map lift_cty H) p -> proof Γ Δ H (PAllTC p)
| ctype_elim Γ Δ H p B : plC B=true -> proof Γ Δ H (PAllTC p) -> proof Γ Δ H (instP_cty p B)
| leibniz Γ Δ H A v w p : A::Γ ⨾ Δ ⊢ₗ p:LProp -> proof Γ Δ H (PEq A v w) ->
 proof Γ Δ H (instP_vl p v) -> proof Γ Δ H (instP_vl p w)
| weaken_assumptions Γ Δ H J p : incl H J -> proof Γ Δ H p -> proof Γ Δ J p.

Lemma agree p q η γ δ : same p q -> Dwf δ -> (holds η γ δ p <-> holds η γ δ q).
Proof. intros E W;exact (reading p q E η γ δ δ (Dwf_erel _ W) KProp). Qed.
Lemma antecedents η γ δ : Dwf δ -> forall H J, Forall2 same H J ->
 (forall q,In q J -> holds η γ δ q) -> forall p,In p H -> holds η γ δ p.
Proof.
 intros W H J R;induction R as [|p q H J E R IH];intros K z I;[inversion I|destruct I as [<-|I]].
 - apply (agree _ _ _ _ _ E W),K;left;reflexivity.
 - apply IH;[intros x X;apply K;right;exact X|exact I].
Qed.
Theorem sound Γ Δ H p : proof Γ Δ H p -> valid Γ Δ H p.
Proof.
 induction 1;eauto 3 using soundness,sound_ImpI,sound_ImpE,sound_AllVI,sound_AllVE,
 sound_AllLI,sound_AllLE,sound_AllTVI,sound_AllTVE,sound_AllTCI,sound_AllTCE,sound_Subst.
 - intros η γ δ W G D K;apply (agree _ _ _ _ _ H1 W),IHproof;auto.
   eapply antecedents;eassumption.
 - intros η γ δ W G L K;apply IHproof;auto;intros z I;apply K,H0,I.

Qed.
Print Assumptions sound.
