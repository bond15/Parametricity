(* An equational fusion theorem for the complete, type-directed computation
   boundary. Proofs use beta, eta, positive product patterns and fresh drop. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Adapters MixedBoundary
 Stacks WrapperSubst TTBoundary AdapterSubstitution CloseApply PathAbstraction ContextPath.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Renaming Universal Congruence Patterns Values.
Import ListNotations.
Local Notation wk := (ren_cm id id unscoped.shift).
Definition term_ren r := Close var_vty var_cty (fun i=>var_vl(r i)).
Lemma apply_term_ren r m : comp (term_ren r) m=ren_cm id id r m.
Proof. unfold comp,term_ren;rewrite rinstInst'_cm;apply ext_cm;reflexivity. Qed.
Lemma ren_adapter r s d B m : ren_cm id id r (adaptC s d B m) = adaptC s d B (ren_cm id id r m).
Proof. rewrite -!apply_term_ren. apply (proj2 adapter_sub);split;reflexivity. Qed.
Definition extra (t : bool) := if t then unscoped.shift else id.
Lemma cancel_plain d k :
 pure_steps (elimV d false (introV false k)) (ren_cm id id (extra d) k).
Proof.
 destruct d;unfold elimV,extra,introV;cbn [ren_cm].
 all:econstructor;[intros;apply S_BetaV|].
 all:match goal with |- pure_steps ?x ?y => replace x with y;[constructor|] end.
 all:unfold tsubstV;cbn [subst_cm subst_vl subst_vty];simplify_subst.
Qed.
Lemma cancel_case d k :
 pure_steps (once_open d (introV true k)) (ren_cm id id (up_ren (extra d)) k).
Proof.
 destruct d;unfold once_open,extra,introV;cbn [ren_cm].
 all:econstructor;[intros;apply S_App,S_BetaV|].
 all:econstructor;[intros;apply S_Beta|].
 all:match goal with |- pure_steps ?x ?y => replace x with y;[constructor|] end.
 all:unfold vsubst1,tsubstV;cbn [ren_cm subst_cm subst_vl subst_vty];simplify_subst.
Qed.
Lemma move_plain d s m : ren_cm id id (extra d) (elimV false s m)=elimV d s m.
Proof. destruct d,s; unfold extra,elimV; cbn [ren_cm ren_vty ren_vl];simplify_subst. Qed.
Lemma move_case d s m : ren_cm id id (up_ren (extra d)) (elimV true s m)=wk (elimV d s m).
Proof. destruct d,s; unfold extra,elimV; cbn [ren_cm ren_vty ren_vl];simplify_subst. Qed.
Lemma all_adapter_type a B : viewC a (TAllV B)=all_type a (viewC a B).
Proof. destruct a;reflexivity. Qed.
Lemma open_converted s mid d Γ B m : plC B=true ->
 FPL ∣ [] ∣ Γ ⊢c m : viewC s (TAllV B) ->
 equation (inner_env d Γ) (viewC mid B)
  (elimV d mid (adaptC s mid (TAllV B) m)) (adaptC s mid B (elimV d s m)).
Proof.
 intros HB HT. pose proof (elim_typed d s [] Γ B m HT) as Hs.
 pose proof (proj2 adapters_typed B s mid [] _ _ HB Hs) as Hd.
 pose proof (proj2 adapters_typed (TAllV B) s mid [] Γ m HB HT) as Hmid.
 pose proof (elim_typed d mid [] Γ B _ Hmid) as Houter. destruct mid.
 - change (equation (inner_env d Γ) (viewC true B) (New (var_vty 0) (once_open d (adaptC s true (TAllV B) m))) (adaptC s true B (elimV d s m))).
   eapply transitivity_rule with (n:=New (var_vty 0) (wk (adaptC s true B (elimV d s m)))).
   + eapply (context_rule _ _ _ _ (CNew (var_vty 0) CHole));[|apply CT_New;[reflexivity|constructor]].
     apply equation_rule.
     * inversion Houter;subst;eassumption.
     * apply typed_cwk,Hd.
     * apply internal. cbn [adaptC].
       pose proof (cancel_case d (adaptC s true B (elimV true s m))) as P.
       rewrite ren_adapter move_case -ren_adapter in P. exact P.
   + apply equation_rule;[apply T_New;[reflexivity|apply typed_cwk,Hd]|exact Hd|apply drop].
 - apply equation_rule;[exact Houter|exact Hd|]. apply internal. cbn [adaptC].
   pose proof (cancel_plain d (adaptC s false B (elimV false s m))) as P.
   rewrite ren_adapter move_plain in P. exact P.
Qed.

Lemma test_typed Γ B m n : pure_steps m n -> FPL ∣ [] ∣ Γ ⊢c m : B -> FPL ∣ [] ∣ Γ ⊢c n : B.
Proof. intros H M;induction H;[exact M|]. apply IHpure_steps. apply (preservation FPL [] _ [] _ (H [])),M. Qed.
Lemma evaluate Γ B m n : FPL ∣ [] ∣ Γ ⊢c m : B -> pure_steps m n -> equation Γ B m n.
Proof. intros HT H;apply lred;[exact HT|eapply test_typed;[exact H|exact HT]|exact H]. Qed.

Lemma atArg_typed Γ D B m : FPL ∣ [] ∣ Γ ⊢c m : TArr D B ->
 FPL ∣ [] ∣ D::Γ ⊢c atArg m : B.
Proof. intro H. eapply T_App;[apply typed_cwk,H|constructor;reflexivity]. Qed.
Lemma fill_arg r v m : fill r v (atArg m) = App (ren_cm id id r m) v.
Proof. unfold fill,atArg;cbn [subst_cm subst_vl]. f_equal. rewrite renSubst_cm rinstInst'_cm;apply ext_cm;reflexivity. Qed.
Lemma shaped_arrow Γ A B f g :
 FPL ∣ [] ∣ Γ ⊢c f : TArr A B -> FPL ∣ [] ∣ Γ ⊢c g : TArr A B ->
 (forall Δ r x, fits r Γ Δ -> FPL ∣ [] ∣ Δ ⊢v x : A -> shaped A x ->
 equation Δ B (App (ren_cm id id r f) x) (App (ren_cm id id r g) x)) ->
 equation Γ (TArr A B) f g.
Proof.
 intros HF HG H. eapply transitivity_rule with (n:=Lam A (atArg f)).
 { apply symmetry_rule,equation_rule;[apply T_Lam;[exact I|apply atArg_typed,HF]|exact HF|apply eta_arg]. }
 eapply transitivity_rule with (n:=Lam A (atArg g)).
 2:{ apply equation_rule;[apply T_Lam;[exact I|apply atArg_typed,HG]|exact HG|apply eta_arg]. }
 eapply (context_rule _ _ _ _ (CLam A CHole));[|apply CT_Lam;[exact I|constructor]].
 apply pattern_ext;[apply atArg_typed,HF|apply atArg_typed,HG|].
 intros Δ r x Vr Hx Hs;rewrite !fill_arg;apply H;assumption.
Qed.

Definition value_fuses A := forall s mid d Γ v, plV A=true -> shaped A v ->
 FPL ∣ [] ∣ Γ ⊢v v : viewV s A ->
 vequation Γ (viewV d A) (converted mid d A (converted s mid A v)) (converted s d A v).
Definition computation_fuses B := forall s mid d Γ m, plC B=true ->
 FPL ∣ [] ∣ Γ ⊢c m : viewC s B ->
 equation Γ (viewC d B) (adaptC mid d B (adaptC s mid B m)) (adaptC s d B m).

Lemma fusion_pair A D : value_fuses A -> value_fuses D -> value_fuses (TProd A D).
Proof.
 intros X Y s mid d Γ v Hpl Hs Ht. apply Bool.andb_true_iff in Hpl as [HA HD].
 destruct v;try contradiction;destruct Hs as [Sx Sy]. rewrite viewV_pair in Ht. inversion Ht;subst.
 rewrite viewV_pair;apply value_pair;[apply X|apply Y];assumption.
Qed.
Lemma fusion_thunk B : computation_fuses B -> value_fuses (TU B).
Proof.
 intros IH s mid d Γ v HB _ HT. rewrite viewV_thunk in HT. rewrite viewV_thunk. apply value_thunk.
 assert (F: FPL ∣ [] ∣ Γ ⊢c Force v : viewC s B) by (apply T_Force,HT).
 pose proof (proj2 adapters_typed B s mid [] Γ _ HB F) as Hm.
 eapply transitivity_rule;[|apply IH;assumption].
 apply adapt_comp_respects;[exact HB|]. apply evaluate;[apply T_Force,T_Thunk,Hm|apply pure_force].
Qed.
Lemma term_ren_typed r Γ Δ m B : fits r Γ Δ -> FPL ∣ [] ∣ Γ ⊢c m : B ->
 FPL ∣ [] ∣ Δ ⊢c ren_cm id id r m : B.
Proof. intros R E. pose proof (rcm_typed _ _ _ _ _ E (fits_valid _ _ _ R)) as Er.
 change (FPL ∣ [] ∣ Δ ⊢c ren_cm id id r m : ren_cty id id B) in Er. now rewrite rinstId'_cty in Er.
Qed.

Lemma fusion_arrow A B : value_fuses A -> computation_fuses B -> computation_fuses (TArr A B).
Proof.
 intros VA CB s mid d Γ m Hpl HT. apply Bool.andb_true_iff in Hpl as H0. destruct H0 as [HA HB].
 set (T := TArr A B).
 pose proof (proj2 adapters_typed T s mid [] Γ m Hpl HT) as K.
 pose proof (proj2 adapters_typed T mid d [] Γ _ Hpl K) as Z.
 pose proof (proj2 adapters_typed T s d [] Γ m Hpl HT) as W.
 rewrite /T viewC_arr in Z W. rewrite viewC_arr. apply shaped_arrow;[exact Z|exact W|].
 intros Δ r x Vr Hx Sx. apply (proj2 (shaped_view A d x)) in Sx.
 rewrite !ren_adapter. set (h:=ren_cm id id r m). set (y:=converted d mid A x).
 set (z:=converted mid s A y). set (u:=converted d s A x).
 pose proof (term_ren_typed _ _ _ _ _ Vr HT) as Hh.
 pose proof (converted_typed d mid A Δ x HA Sx Hx) as Hy.
 pose proof (converted_shape d mid A x Sx) as Sy.
 pose proof (converted_typed mid s A Δ y HA Sy Hy) as Hz.
 pose proof (converted_typed d s A Δ x HA Sx Hx) as Hu.
 pose proof (proj2 adapters_typed T s mid [] Δ h Hpl Hh) as Hinner.
 pose proof (proj2 adapters_typed T mid d [] Δ _ Hpl Hinner) as Houter.
 pose proof (proj2 adapters_typed T s d [] Δ h Hpl Hh) as Hsingle.
 unfold T in Hinner,Houter,Hsingle. rewrite viewC_arr in Hinner. rewrite viewC_arr in Houter. rewrite viewC_arr in Hsingle. rewrite viewC_arr in Hh.
 eapply transitivity_rule with (n:=adaptC mid d B (App (adaptC s mid T h) y)).
 { apply evaluate;[eapply T_App;eassumption|apply test_arrow,Sx]. }
 eapply transitivity_rule with (n:=adaptC mid d B (adaptC s mid B (App h z))).
 { apply adapt_comp_respects;[exact HB|]. apply evaluate;[eapply T_App;eassumption|apply test_arrow,Sy]. }
 eapply transitivity_rule with (n:=adaptC s d B (App h z)).
 { apply CB;[exact HB|eapply T_App;eassumption]. }
 eapply transitivity_rule with (n:=adaptC s d B (App h u)).
 { apply adapt_comp_respects;[exact HB|]. eapply app_value;[apply VA;assumption|exact Hh]. }
 apply symmetry_rule,evaluate;[eapply T_App;eassumption|apply test_arrow,Sx].
Qed.

Lemma fusion_allV B : computation_fuses B -> computation_fuses (TAllV B).
Proof.
 intros IH s mid d Γ m Hpl HT. rewrite all_adapter_type. cbn [adaptC].
 apply (abstract_congruence d Γ (viewC d B)).
 eapply transitivity_rule;[apply adapt_comp_respects;[exact Hpl|apply open_converted;assumption]|].
 apply IH;[exact Hpl|exact (elim_typed d s [] Γ B m HT)].
Qed.
Lemma fusion_allC B : computation_fuses B -> computation_fuses (TAllC B).
Proof.
 intros IH s mid d Γ m Hpl HT. rewrite viewC_allC. cbn [adaptC].
 eapply (context_rule _ _ _ _ (CTLamC CHole));[|apply CT_TLamC,CT_Hole].
 eapply transitivity_rule with (n:=adaptC mid d B (adaptC s mid B (atC m))).
 - apply adapt_comp_respects;[exact Hpl|].
   pose proof (proj2 adapters_typed (TAllC B) s mid [] Γ m Hpl HT) as Hmid. rewrite viewC_allC in Hmid.
   apply evaluate;[apply open_typevar_c,Hmid|apply betaC].
 - apply IH;[exact Hpl|]. rewrite viewC_allC in HT;apply open_typevar_c,HT.
Qed.

Theorem fusion : (forall A, value_fuses A) /\ (forall B, computation_fuses B).
Proof.
 apply vty_cty_ind.
 - intros x s mid d Γ v _ _ HT;apply value_refl;destruct s,d;exact HT.
 - intros s mid d Γ v _ _ HT;apply value_refl;destruct s,d;exact HT.
 - intros;eapply fusion_pair;assumption.
 - intros;eapply fusion_thunk;assumption.
 - intros a _ s mid d Γ v H;discriminate.
 - intros s mid d Γ v H;discriminate.
 - intros x s mid d Γ m _ HT;apply reflexivity_rule;destruct s,d;exact HT.
 - intros s mid d Γ m _ HT;apply reflexivity_rule;destruct s,d;exact HT.
 - intros;eapply fusion_arrow;assumption.
 - intros;eapply fusion_allV;assumption.
 - intros;eapply fusion_allC;assumption.
Qed.

Theorem wrapper_idempotent Γ B m : plC B=true -> FPL ∣ [] ∣ Γ ⊢c m : trC B ->
 equation Γ (trC B) (Wc B (Wc B m)) (Wc B m).
Proof.
 intros Hpl HT. pose proof (proj2 fusion B true true true Γ m Hpl HT) as E.
 now rewrite !(proj2 old_wrapper) in E.
Qed.
Print Assumptions fusion.
Print Assumptions wrapper_idempotent.
