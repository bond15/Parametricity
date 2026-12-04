(* Boundary constructors preserve kernel equations, including underneath
   their negative binders and their CPS treatment of positive products. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import
  Adapters MixedBoundary TTBoundary Stacks WrapperSubst CloseApply PathAbstraction.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Renaming Universal.
Import ListNotations.
Local Notation wk := (ren_cm id id unscoped.shift).

Lemma equation_typed Γ B m n : equation Γ B m n ->
 FPL ∣ [] ∣ Γ ⊢c m : B /\ FPL ∣ [] ∣ Γ ⊢c n : B.
Proof. intro E;pose proof (sound _ _ _ _ E) as H; auto using proj1,proj2. destruct H as [? [? _]];auto. Qed.
Lemma lred Γ B m n : FPL ∣ [] ∣ Γ ⊢c m : B -> FPL ∣ [] ∣ Γ ⊢c n : B ->
 pure_steps m n -> equation Γ B m n.
Proof. intros Hm Hn H. apply equation_rule;auto using internal. Qed.
Lemma eq_subst1 A Γ B k k' v : equation (A::Γ) B k k' -> FPL ∣ [] ∣ Γ ⊢v v : A ->
 equation Γ B (vsubst1 k v) (vsubst1 k' v).
Proof.
 intros E V. destruct (equation_typed _ _ _ _ E) as [H H'].
 eapply transitivity_rule with (n:=App (Lam A k) v).
 { apply symmetry_rule,lred.
   - eapply T_App;[apply T_Lam;[exact I|exact H]|exact V].
   - eapply typed_vsubst1;eassumption.
   - apply pure_beta. }
 eapply transitivity_rule with (n:=App (Lam A k') v).
 - eapply (context_rule _ _ _ _ (CAppL (CLam A CHole) v) _ _ E).
   eapply CT_AppL;[apply CT_Lam;[exact I|constructor]|exact V].
 - apply lred.
   + eapply T_App;[apply T_Lam;[exact I|exact H']|exact V].
   + eapply typed_vsubst1;eassumption.
   + apply pure_beta.
Qed.
Lemma eq_ren_x Γ B m n Δ r : equation Γ B m n -> valid (ren id id r) Γ Δ ->
 equation Δ B (ren_cm id id r m) (ren_cm id id r n).
Proof.
 intros E H. pose proof (equation_ren _ _ _ _ E _ _ H) as Er.
 change (equation Δ (ren_cty id id B) (ren_cm id id r m) (ren_cm id id r n)) in Er.
 rewrite rinstId'_cty in Er;exact Er.
Qed.
Lemma valid_skip_pair Γ A D s d : valid (ren id id (fun i=>S(S(S(S i))))) Γ
 (viewV d D :: viewV d A :: viewV s D :: viewV s A :: Γ).
Proof. intro i;cbn;destruct (nth_error Γ i);cbn;[rewrite rinstId'_vty|];reflexivity. Qed.
Lemma eq_pair_cont Γ A D B s d k k' :
 equation (viewV d (TProd A D)::Γ) B k k' ->
 equation (viewV d D :: viewV d A :: viewV s D :: viewV s A :: Γ) B
  (subst_cm var_vty var_cty pair_sub k) (subst_cm var_vty var_cty pair_sub k').
Proof.
 intro E. set (v:=VPair (var_vl 1) (var_vl 0)).
 set (r:=fun i=>S(S(S(S i)))). set (Δ:=viewV d D::viewV d A::viewV s D::viewV s A::Γ).
 assert (HV: FPL ∣ [] ∣ Δ ⊢v v : viewV d (TProd A D)).
 { unfold Δ,v. rewrite viewV_pair;constructor;constructor;reflexivity. }
 pose proof (eq_ren_x _ _ _ _ _ _ E (valid_term _ _ _ _ (valid_skip_pair Γ A D s d))) as Er.
 unfold rvty in Er. cbn [rv rc] in Er. rewrite rinstId'_vty in Er.
 change (equation (viewV d (TProd A D)::Δ) B (ren_cm id id (up_ren r) k) (ren_cm id id (up_ren r) k')) in Er.
 pose proof (eq_subst1 _ _ _ _ _ v Er HV) as H.
 assert (Esub:forall K,vsubst1 (ren_cm id id (up_ren r) K) v = subst_cm var_vty var_cty pair_sub K).
 { intro K. unfold vsubst1;rewrite renSubst_cm;apply ext_cm;intros [|i];reflexivity. }
 now rewrite !Esub in H.
Qed.

Lemma adapt_cont A : forall Γ B s d v k k', plV A=true ->
 FPL ∣ [] ∣ Γ ⊢v v : viewV s A -> equation (viewV d A::Γ) B k k' ->
 equation Γ B (adaptV s d A v k) (adaptV s d A v k').
Proof.
 induction A;intros Γ B s d v k k' HA HV E;try discriminate.
 - apply (eq_subst1 _ _ _ _ _ _ E). destruct d,s;exact HV.
 - apply (eq_subst1 _ _ _ _ _ _ E). destruct d,s;exact HV.
 - apply Bool.andb_true_iff in HA as [HA HD].
   cbn [adaptV]. eapply (context_rule (viewV s A2::viewV s A1::Γ) B _ _ (CRecProd1 v CHole)).
   + apply IHA1;[exact HA|apply T_Var;reflexivity|]. apply IHA2;[exact HD|apply T_Var;reflexivity|].
     apply eq_pair_cont,E.
   + rewrite viewV_pair in HV. eapply CT_RecProd1;[exact HV|constructor].
 - apply (eq_subst1 _ _ _ _ _ _ E). rewrite viewV_thunk. apply T_Thunk.
   apply (proj2 adapters_typed);[exact HA|apply T_Force;now rewrite -viewV_thunk].
Qed.

Lemma atC_respects Γ B m n : equation Γ (TAllC B) m n -> equation (shiftC Γ) B (atC m) (atC n).
Proof.
 intro E. set (r:=ren id unscoped.shift id).
 assert (V:valid r Γ (shiftC Γ)) by (intro i;apply nth_error_map).
 pose proof (equation_ren _ _ _ _ E r _ V) as Er.
 eapply (context_rule _ _ _ _ (CTAppC CHole (var_cty 0)) _ _ Er).
 rewrite <-(cinst_ren_up B) at 2. eapply CT_TAppC;[exact I|constructor].
Qed.
Lemma atV_respects Γ B m n : equation Γ (TAllV B) m n -> equation (shiftV Γ) B (atV m) (atV n).
Proof.
 intro E. set (r:=ren unscoped.shift id id).
 assert (V:valid r Γ (shiftV Γ)) by (intro i;apply nth_error_map).
 pose proof (equation_ren _ _ _ _ E r _ V) as Er.
 eapply (context_rule _ _ _ _ (CTAppV CHole (var_vty 0)) _ _ Er).
 rewrite <-(vinst_ren_up B) at 2. eapply CT_TAppV;[exact I|constructor].
Qed.
Lemma eq_wk Γ B m n A : equation Γ B m n -> equation (A::Γ) B (wk m) (wk n).
Proof.
 intro E. eapply eq_ren_x;[exact E|]. intro i;cbn;destruct (nth_error Γ i);cbn;[rewrite rinstId'_vty|];reflexivity.
Qed.
Lemma elim_respects s d Γ B m n : equation Γ (all_type s B) m n ->
 equation (inner_env d Γ) B (elimV d s m) (elimV d s n).
Proof.
 intro E. destruct s.
 - assert (H := atV_respects _ _ _ _ E).
   destruct d; unfold inner_env,elimV.
   all: eapply (context_rule _ _ _ _ (CNew (var_vty 0) (CAppL CHole (var_vl 0)))).
   + pose proof (eq_wk _ _ _ _ (TCase (var_vty 0)) (eq_wk _ _ _ _ (TCase (var_vty 0)) H)) as HW.
     unfold atV in HW. cbn [ren_cm ren_vty] in HW. rewrite !renRen_cm in HW. exact HW.
   + apply CT_New;[reflexivity|]. eapply CT_AppL;[constructor|constructor;reflexivity].
   + pose proof (eq_wk _ _ _ _ (TCase (var_vty 0)) H) as HW.
     unfold atV in HW. cbn [ren_cm ren_vty] in HW. rewrite !renRen_cm in HW. exact HW.
   + apply CT_New;[reflexivity|]. eapply CT_AppL;[constructor|constructor;reflexivity].
 - destruct d;[|exact (atV_respects _ _ _ _ E)].
   pose proof (eq_wk _ _ _ _ (TCase (var_vty 0)) (atV_respects _ _ _ _ E)) as HW.
   unfold atV in HW. cbn [ren_cm ren_vty] in HW. rewrite !renRen_cm in HW. exact HW.
Qed.
Lemma adapt_comp_respects B : forall s d Γ m n, plC B=true -> equation Γ (viewC s B) m n ->
 equation Γ (viewC d B) (adaptC s d B m) (adaptC s d B n).
Proof.
 induction B as [i| |v B IHB|B IHB|B IHB];intros s d Γ m n Hpl E.
 - destruct s,d;exact E.
 - destruct s,d;exact E.
 - apply Bool.andb_true_iff in Hpl as [HX HY].
   cbn [adaptC]. eapply (context_rule _ (viewC d B) _ _ (CLam (viewV d v) CHole));[|rewrite viewC_arr;apply CT_Lam;[exact I|constructor]].
   apply adapt_cont;[exact HX|constructor;reflexivity|]. apply IHB;[exact HY|].
   rewrite viewC_arr in E.
   pose proof (eq_wk _ _ _ _ (viewV s v) (eq_wk _ _ _ _ (viewV d v) E)) as HW. rewrite !renRen_cm in HW.
   eapply (context_rule _ _ _ _ (CAppL CHole (var_vl 0)) _ _ HW).
   eapply CT_AppL;[constructor|constructor;reflexivity].
 - assert (VD:forall a,viewC a (TAllV B)=all_type a (viewC a B)) by (intros [];reflexivity).
   cbn [adaptC]. rewrite VD. apply (abstract_congruence d Γ (viewC d B)).
   apply IHB;[exact Hpl|]. rewrite VD in E. apply elim_respects,E.
 - cbn [adaptC]. rewrite viewC_allC. eapply (context_rule _ _ _ _ (CTLamC CHole));[|apply CT_TLamC,CT_Hole].
   apply IHB;[exact Hpl|]. rewrite viewC_allC in E. apply atC_respects,E.
Qed.
Print Assumptions adapt_comp_respects.
