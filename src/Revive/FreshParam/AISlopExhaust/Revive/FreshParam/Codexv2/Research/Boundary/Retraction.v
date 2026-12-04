(* The untagged diagonal is ordinary eta. Together with fusion this yields
   a split retraction and characterizes the image by internal equations. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate.
From Revive.FreshParam.Codex.Bridge Require Import Adapters Reentry OpenAdapters
  WrapperSubst TTBoundary Stacks CloseApply PathAbstraction.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import
 Kernel Renaming Universal Congruence Patterns Values Fusion Environments OpenFusion.
Import ListNotations.
Definition value_unit A := forall Γ v, plV A=true -> shaped A v -> FPL ∣ [] ∣ Γ ⊢v v : A ->
 vequation Γ A (converted false false A v) v.
Definition comp_unit B := forall Γ m, plC B=true -> FPL ∣ [] ∣ Γ ⊢c m : B ->
 equation Γ B (adaptC false false B m) m.

Theorem units : (forall A,value_unit A) /\ (forall B,comp_unit B).
Proof.
 apply vty_cty_ind.
 - intros x Γ v _ _ HT;apply value_refl,HT.
 - intros Γ v _ _ HT;apply value_refl,HT.
 - intros A IHA D IHD Γ v Hpl HS HV. apply Bool.andb_true_iff in Hpl as [HA HD].
   destruct v;try contradiction;destruct HS as [SX SY]. inversion HV;subst.
   apply value_pair;[apply IHA|apply IHD];assumption.
 - intros B IH Γ v Hpl _ HV. eapply value_trans with (w:=VThunk (Force v)).
   + apply value_thunk,IH;[exact Hpl|apply T_Force,HV].
   + exact (value_thunk_eta_under Γ B (TU B) v (var_vl 0) HV ltac:(constructor;reflexivity)).
 - intros x _ Γ v H;discriminate.
 - intros Γ v H;discriminate.
 - intros x Γ m _ HT;apply reflexivity_rule,HT.
 - intros Γ m _ HT;apply reflexivity_rule,HT.
 - intros A IHA B IHB Γ m Hpl HT. apply Bool.andb_true_iff in Hpl as H0. destruct H0 as [HA HB].
   apply shaped_arrow;[exact (proj2 adapters_typed (TArr A B) false false [] Γ m Hpl HT)|exact HT|].
   intros Δ r x Vr Hx Sx. rewrite ren_adapter. set (h:=ren_cm id id r m).
   pose proof (term_ren_typed _ _ _ _ _ Vr HT) as Hh.
   pose proof (proj2 adapters_typed (TArr A B) false false [] Δ h Hpl Hh) as HTf.
   pose proof (IHA Δ x HA Sx Hx) as Ex.
   eapply transitivity_rule;[eapply evaluate;[eapply T_App;[exact HTf|exact Hx]|apply test_arrow,Sx]|].
   eapply transitivity_rule;[apply IHB;[exact HB|eapply T_App;[exact Hh|exact (proj1 (veq_typed _ _ _ _ Ex))]]|].
   apply (app_value _ _ _ _ _ _ Ex Hh).
 - intros B IH Γ m Hpl HT. cbn [adaptC].
   eapply transitivity_rule with (n:=TLamV (atV m));[|apply equation_rule;[apply T_TLamV,open_typevar_v,HT|exact HT|apply eta_value]].
   eapply (context_rule _ _ _ _ (CTLamV CHole));[apply IH;[exact Hpl|apply open_typevar_v,HT]|apply CT_TLamV,CT_Hole].
 - intros B IH Γ m Hpl HT. cbn [adaptC].
   eapply transitivity_rule with (n:=TLamC (atC m));[|apply equation_rule;[apply T_TLamC,open_typevar_c,HT|exact HT|apply eta_computation]].
   eapply (context_rule _ _ _ _ (CTLamC CHole));[apply IH;[exact Hpl|apply open_typevar_c,HT]|apply CT_TLamC,CT_Hole].
Qed.

Theorem open_unit Γ B m : Forall (fun A=>plV A=true) Γ -> plC B=true ->
 FPL ∣ [] ∣ Γ ⊢c m : B -> equation Γ B (plain_eta Γ B m) m.
Proof.
 intros HG HB HM. pose proof (eta_typed Γ B m HG HB HM) as HE.
 apply shape_environment;[exact HE|exact HM|]. intros Δ σ Vσ Sσ.
 assert (S0:envshape (map (viewV false) Γ) σ) by (now rewrite plain_map).
 destruct (run_boundary false false Γ B m σ S0) as (τ & Hτ & Run).
 assert (V0:envtype (map (viewV false) Γ) Δ σ) by (now rewrite plain_map).
 pose proof (output_types Γ false false Δ σ τ HG S0 V0 Hτ) as Vτ. rewrite plain_map in Vτ.
 eapply transitivity_rule;[eapply evaluate;[exact (type_instance Γ Δ σ _ B Vσ HE)|exact Run]|].
 eapply transitivity_rule;[apply (proj2 units B);[exact HB|eapply type_instance;eassumption]|].
 eapply environment_equations;[exact HM|]. intros i A Hi;rewrite (Hτ i A Hi). apply (proj1 units A).
 - rewrite List.Forall_forall in HG;apply HG;eapply nth_error_In,Hi.
 - exact (Sσ i A Hi).
 - exact (Vσ i A Hi).
Qed.

Theorem split_section Γ B m : Forall (fun A=>plV A=true) Γ -> plC B=true -> FPL ∣ [] ∣ Γ ⊢c m:B ->
 equation Γ B (cross_program true false Γ B (cross_program false true Γ B m)) m.
Proof.
 intros HG HB H. eapply transitivity_rule;[|apply open_unit;assumption].
 pose proof (open_fusion false true false Γ B m HG HB) as L. rewrite plain_map in L. exact (L H).
Qed.
Theorem split_projection Γ B m : Forall (fun A=>plV A=true) Γ -> plC B=true -> FPL ∣ [] ∣ map trV Γ ⊢c m:trC B ->
 equation (map trV Γ) (trC B) (cross_program false true Γ B (cross_program true false Γ B m)) (WG Γ B m).
Proof.
 intros HG HB H. rewrite -public_program. apply (open_fusion true false true Γ B m HG HB H).
Qed.
Print Assumptions units.
Print Assumptions split_section.
Print Assumptions split_projection.
