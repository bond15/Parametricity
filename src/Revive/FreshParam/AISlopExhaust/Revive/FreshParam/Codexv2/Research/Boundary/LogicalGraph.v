(* A logical argument carries its public and ordinary presentations.
   This is an explicit witness in the target judgment. Its ordinary
   coordinate supplies the argument to a source predicate at any rank. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Translate.
From Revive.FreshParam.Codex.Bridge Require Import WrapperSubst.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import
 Values NativePatterns PositiveGraph.
Import ListNotations.
Open Scope prop_scope.
Fixpoint public_sort τ := match τ with
| LProp=>LProp
| LArrV A σ=>LArrV (trV A) (LArrV A (public_sort σ))
| LArrL T σ=>LArrL (public_sort T) (LArrL T (public_sort σ)) end.
Definition raisev p := ren_ltm id id (fun i=>S(S i)) id p.
Definition raisel p := ren_ltm id id id (fun i=>S(S i)) p.
Definition hv p := LAppV (raisev p) (var_vl 0).
Definition hvv p := LAppV (LAppV (raisev p) (var_vl 1)) (var_vl 0).
Definition hl p := LAppL (raisel p) (var_ltm 0).
Definition hll p := LAppL (LAppL (raisel p) (var_ltm 1)) (var_ltm 0).
Fixpoint representative τ p := match τ with
| LProp=>p
| LArrV A σ=>LLamV (trV A) (LLamV A (representative σ (hv p)))
| LArrL T σ=>LLamL (public_sort T) (LLamL T (representative σ (hl p))) end.
Fixpoint related τ q p := match τ with
| LProp=>PIff q p
| LArrV A σ=>PAllV (trV A) (PAllV A (graph A (var_vl 1) (var_vl 0) ⇒ related σ (hvv q) (hv p)))
| LArrL T σ=>PAllL (public_sort T) (PAllL T (related T (var_ltm 1) (var_ltm 0) ⇒ related σ (hll q) (hl p))) end.

Definition smart_sub v l := subst_ltm var_vty var_cty v l.
Lemma smart_vbinder A m v l : smart_sub v l (LLamV A m) = LLamV A (smart_sub (up_vl_vl v) (up_vl_ltm l) m).
Proof. unfold smart_sub;cbn [subst_ltm];rewrite instId'_vty;f_equal;apply ext_ltm;intros i;unfold_ups;cbn;reflexivity. Qed.
Lemma smart_lbinder T m v l : smart_sub v l (LLamL T m) = LLamL T (smart_sub v (up_ltm_ltm l) m).
Proof. unfold smart_sub;cbn [subst_ltm];rewrite instId'_lty;f_equal;apply ext_ltm;intros i;unfold_ups;cbn;asimpl;reflexivity. Qed.
Lemma smart_hv v l p : smart_sub (up_vl_vl (up_vl_vl v)) (up_vl_ltm (up_vl_ltm l)) (hv p)=hv (smart_sub v l p).
Proof.
 unfold smart_sub,hv,raisev;cbn [subst_ltm];f_equal;rewrite renSubst_ltm substRen_ltm;
 apply ext_ltm;intros i;unfold_ups;unfold up_vl_ltm,up_ltm_ltm;cbn;unfold funcomp;cbn;rewrite ?renRen_vl ?renRen_ltm;reflexivity.
Qed.
Lemma smart_hl v l p : smart_sub v (up_ltm_ltm (up_ltm_ltm l)) (hl p)=hl (smart_sub v l p).
Proof.
 unfold smart_sub,hl,raisel;cbn [subst_ltm];f_equal;rewrite renSubst_ltm substRen_ltm;
 apply ext_ltm;intros i;unfold_ups;unfold up_vl_ltm,up_ltm_ltm;cbn;unfold funcomp;cbn;asimpl;try reflexivity;rewrite ?renRen_ltm;reflexivity.
Qed.
Lemma representative_sub τ : forall v l p,smart_sub v l (representative τ p)=representative τ (smart_sub v l p).
Proof.
 induction τ;intros g l p;cbn [representative];[reflexivity|rewrite !smart_vbinder IHτ smart_hv|rewrite !smart_lbinder IHτ2 smart_hl];reflexivity.
Qed.
Lemma representative_ren τ p r g : ren_ltm id id r g (representative τ p)=representative τ (ren_ltm id id r g p).
Proof. rewrite !rinstInst'_ltm;apply representative_sub. Qed.

(* Logical conversion also includes ordinary beta for abstraction over a
   predicate. The repository's lstep implements beta for value abstraction. *)
Inductive beta_equal : ltm -> ltm -> Prop :=
| beta_refl p : beta_equal p p
| beta_sym p q : beta_equal p q -> beta_equal q p
| beta_trans p q k : beta_equal p q -> beta_equal q k -> beta_equal p k
| beta_ordinary p q : lconv p q -> beta_equal p q
| beta_predicate τ p q : beta_equal (LAppL (LLamL τ p) q) (instP_ltm p q)
| beta_ren p q r g : beta_equal p q -> beta_equal (ren_ltm id id r g p) (ren_ltm id id r g q)
| beta_imp p q r s : beta_equal p q -> beta_equal r s -> beta_equal (PImp p r) (PImp q s)
| beta_value_app p q x : beta_equal p q -> beta_equal (LAppV p x) (LAppV q x)
| beta_logic_app p q x y : beta_equal p q -> beta_equal x y -> beta_equal (LAppL p x) (LAppL q y)
| beta_value_all A p q : beta_equal p q -> beta_equal (PAllV A p) (PAllV A q)
| beta_logic_all τ p q : beta_equal p q -> beta_equal (PAllL τ p) (PAllL τ q).
Lemma beta_iff p q r s : beta_equal p q -> beta_equal r s -> beta_equal (PIff p r) (PIff q s).
Proof.
 intros E F;unfold PIff,PAnd;apply beta_logic_all,beta_imp;[|constructor];apply beta_imp;[apply beta_ren,beta_imp;assumption|apply beta_imp;[apply beta_ren,beta_imp;assumption|constructor]].
Qed.
Lemma related_conversion τ : forall q q' p p', beta_equal q q' -> beta_equal p p' -> beta_equal (related τ q p) (related τ q' p').
Proof.
 induction τ;intros q q' p p' E F;cbn [related];[apply beta_iff;assumption| |].
 - apply beta_value_all,beta_value_all,beta_imp;[constructor|]. apply IHτ;[apply beta_value_app|];apply beta_value_app,beta_ren;assumption.
 - apply beta_logic_all,beta_logic_all,beta_imp;[constructor|]. apply IHτ2;unfold hll,hl;repeat apply beta_logic_app;first [apply beta_refl|apply beta_ren;assumption].
Qed.
Lemma native_value_beta A p x : beta_equal (LAppV (LLamV A p) x) (instP_vl p x).
Proof. apply beta_ordinary,LC_Step,LS_BetaV. Qed.
Lemma apply_two_values A D p z x : beta_equal (LAppV (LAppV (LLamV A (LLamV D p)) z) x)
 (smart_sub (scons x (scons z var_vl)) var_ltm p).
Proof.
 eapply beta_trans;[apply beta_value_app,native_value_beta|]. unfold instP_vl at 1;cbn [subst_ltm];rewrite instId'_vty.
 eapply beta_trans;[apply native_value_beta|]. apply beta_refl || idtac.
 unfold instP_vl,smart_sub;rewrite substSubst_ltm.
 match goal with |- beta_equal ?m ?n => replace m with n;[constructor|] end.
 apply ext_ltm;intros [|i];unfold_ups;unfold up_vl_ltm,up_ltm_ltm;cbn;unfold funcomp;cbn;try reflexivity;symmetry;apply subst_vl_shift.
Qed.
Lemma apply_two_logical A D p z x : beta_equal (LAppL (LAppL (LLamL A (LLamL D p)) z) x)
 (smart_sub var_vl (scons x (scons z var_ltm)) p).
Proof.
 eapply beta_trans;[apply beta_logic_app;[apply beta_predicate|constructor]|]. unfold instP_ltm at 1;cbn [subst_ltm];rewrite instId'_lty.
 eapply beta_trans;[apply beta_predicate|]. unfold instP_ltm,smart_sub;rewrite substSubst_ltm.
 match goal with |- beta_equal ?m ?n => replace m with n;[constructor|] end.
 apply ext_ltm;intros [|i];unfold_ups;unfold up_vl_ltm,up_ltm_ltm;cbn;unfold funcomp;cbn;try reflexivity;symmetry;apply inst_lift_ltm.
Qed.
Lemma canonical_value_beta A τ p z x :
 beta_equal (LAppV (LAppV (representative (LArrV A τ) p) z) x) (representative τ (LAppV p x)).
Proof.
 eapply beta_trans;[apply apply_two_values|]. rewrite representative_sub.
 assert (E:smart_sub (scons x (scons z var_vl)) var_ltm (hv p)=LAppV p x).
 { unfold hv,raisev,smart_sub;cbn [subst_ltm];f_equal;rewrite renSubst_ltm;apply idSubst_ltm;reflexivity. }
 rewrite E;constructor.
Qed.
Lemma canonical_logic_beta A τ p z x :
 beta_equal (LAppL (LAppL (representative (LArrL A τ) p) z) x) (representative τ (LAppL p x)).
Proof.
 eapply beta_trans;[apply apply_two_logical|]. rewrite representative_sub.
 assert (E:smart_sub var_vl (scons x (scons z var_ltm)) (hl p)=LAppL p x).
 { unfold hl,raisel,smart_sub;cbn [subst_ltm];f_equal;rewrite renSubst_ltm;apply idSubst_ltm;reflexivity. }
 rewrite E;constructor.
Qed.

Definition embeds {X} r (Γ Δ:list X) := forall i T,nth_error Γ i=Some T -> nth_error Δ (r i)=Some T.
Lemma embeds_under {X} r (Γ Δ:list X) T : embeds r Γ Δ -> embeds (up_ren r) (T::Γ) (T::Δ).
Proof. intros H [|i] A E;cbn in E;[exact E|apply H,E]. Qed.
Lemma embeds_map {X Y} (f:X->Y) r Γ Δ : embeds r Γ Δ -> embeds r (map f Γ) (map f Δ).
Proof. intros H i T E;rewrite nth_error_map in E;rewrite nth_error_map;destruct (nth_error Γ i) as [A|] eqn:F;try discriminate;injection E as <-;now rewrite (H i A F). Qed.
Lemma rename_logic_typed Γ Δ p T : Γ ⨾ Δ ⊢ₗF p:T -> forall r Ξ, embeds r Δ Ξ ->
 Γ ⨾ Ξ ⊢ₗF ren_ltm id id id r p:T.
Proof.
 induction 1;intros r Ξ Vr;cbn [ren_ltm];rewrite ?rinstId'_vty ?rinstId'_cty ?rinstId'_lty ?rinstId'_vl.
 - constructor;apply Vr,H.
 - apply FL_LamV;replace (ren_ltm (upRen_vl_vty id) (upRen_vl_cty id) (upRen_vl_vl id) (upRen_vl_ltm r) e) with (ren_ltm id id id r e);[apply IHfltyped,Vr|apply extRen_ltm;intros [|i];reflexivity].
 - eapply FL_AppV;[apply IHfltyped,Vr|exact H0].
 - apply FL_LamL,IHfltyped,embeds_under,Vr.
 - eapply FL_AppL;[apply IHfltyped1,Vr|apply IHfltyped2,Vr].
 - apply FL_Eq;assumption.
 - apply FL_Imp;[apply IHfltyped1,Vr|apply IHfltyped2,Vr].
 - apply FL_AllV;replace (ren_ltm (upRen_vl_vty id) (upRen_vl_cty id) (upRen_vl_vl id) (upRen_vl_ltm r) φ) with (ren_ltm id id id r φ);[apply IHfltyped,Vr|apply extRen_ltm;intros [|i];reflexivity].
 - apply FL_AllL,IHfltyped,embeds_under,Vr.
 - apply FL_AllTV;replace (ren_ltm (upRen_vty_vty id) (upRen_vty_cty id) (upRen_vty_vl id) (upRen_vty_ltm r) φ) with (ren_ltm id id id r φ);[apply IHfltyped,embeds_map,Vr|apply extRen_ltm;intros [|i];reflexivity].
 - apply FL_AllTC;replace (ren_ltm (upRen_cty_vty id) (upRen_cty_cty id) (upRen_cty_vl id) (upRen_cty_ltm r) φ) with (ren_ltm id id id r φ);[apply IHfltyped,embeds_map,Vr|apply extRen_ltm;intros [|i];reflexivity].
 - eapply FL_Adm,IHfltyped,Vr.
Qed.
Lemma typed_raisev Γ Δ p T A D : Γ ⨾ Δ ⊢ₗF p:T -> A::D::Γ ⨾ Δ ⊢ₗF raisev p:T.
Proof. intro H;unfold raisev;rewrite rinstInst'_ltm;eapply (inst_typed_l _ _ _ _ H);intros i X E;constructor;exact E. Qed.
Lemma typed_raisel Γ Δ p T A D : Γ ⨾ Δ ⊢ₗF p:T -> Γ ⨾ A::D::Δ ⊢ₗF raisel p:T.
Proof. intro H;eapply (rename_logic_typed _ _ _ _ H);intros i X E;exact E. Qed.
Lemma typed_hv Γ Δ A T D p : Γ ⨾ Δ ⊢ₗF p:LArrV A T -> A::D::Γ ⨾ Δ ⊢ₗF hv p:T.
Proof. intro H;eapply FL_AppV;[apply typed_raisev,H|constructor;reflexivity]. Qed.
Lemma typed_hvv Γ Δ A T D p : Γ ⨾ Δ ⊢ₗF p:LArrV D (LArrV A T) -> A::D::Γ ⨾ Δ ⊢ₗF hvv p:T.
Proof. intro H;eapply FL_AppV;[eapply FL_AppV;[apply typed_raisev,H|constructor;reflexivity]|constructor;reflexivity]. Qed.
Lemma typed_hl Γ Δ A T D p : Γ ⨾ Δ ⊢ₗF p:LArrL A T -> Γ ⨾ A::D::Δ ⊢ₗF hl p:T.
Proof. intro H;eapply FL_AppL;[apply typed_raisel,H|constructor;reflexivity]. Qed.
Lemma typed_hll Γ Δ A T D p : Γ ⨾ Δ ⊢ₗF p:LArrL D (LArrL A T) -> Γ ⨾ A::D::Δ ⊢ₗF hll p:T.
Proof. intro H;eapply FL_AppL;[eapply FL_AppL;[apply typed_raisel,H|constructor;reflexivity]|constructor;reflexivity]. Qed.
Lemma representative_typed τ : forall Γ Δ p,Γ ⨾ Δ ⊢ₗF p:τ -> Γ ⨾ Δ ⊢ₗF representative τ p:public_sort τ.
Proof. induction τ;intros Γ Δ p T;cbn [representative public_sort];[exact T|apply FL_LamV,FL_LamV,IHτ,typed_hv,T|apply FL_LamL,FL_LamL,IHτ2,typed_hl,T]. Qed.
Definition source_sort := fix F τ : Prop := match τ with LProp=>True | LArrV A σ=>plV A=true /\ F σ | LArrL σ ρ=>F σ /\ F ρ end.
Lemma and_formed Γ Δ p q : Γ ⨾ Δ ⊢ₗF p:LProp -> Γ ⨾ Δ ⊢ₗF q:LProp -> Γ ⨾ Δ ⊢ₗF PAnd p q:LProp.
Proof. intros P Q;apply FL_AllL,FL_Imp;[apply FL_Imp;[eapply rename_logic_typed;[exact P|intros i T E;exact E]|apply FL_Imp;[eapply rename_logic_typed;[exact Q|intros i T E;exact E]|constructor;reflexivity]]|constructor;reflexivity]. Qed.
Lemma related_typed τ : source_sort τ -> forall Γ Δ q p,
 Γ ⨾ Δ ⊢ₗF q:public_sort τ -> Γ ⨾ Δ ⊢ₗF p:τ -> Γ ⨾ Δ ⊢ₗF related τ q p:LProp.
Proof.
 induction τ;intros S Γ Δ q p Q P;cbn [related].
 - apply and_formed;apply FL_Imp;assumption.
 - destruct S as [A S];apply FL_AllV,FL_AllV,FL_Imp;[apply graph_formed;[exact A|constructor;reflexivity|constructor;reflexivity]|apply IHτ;[exact S|apply typed_hvv,Q|apply typed_hv,P]].
 - destruct S as [A S];apply FL_AllL,FL_AllL,FL_Imp;[apply IHτ1;[exact A|constructor;reflexivity|constructor;reflexivity]|apply IHτ2;[exact S|apply typed_hll,Q|apply typed_hl,P]].
Qed.

Inductive ext_theory : axiom_family :=
| native_pair_theory Γ Δ p : pair_theory Γ Δ p -> ext_theory Γ Δ p
| standard_beta Γ Δ p q : Γ ⨾ Δ ⊢ₗF p:LProp -> Γ ⨾ Δ ⊢ₗF q:LProp -> beta_equal p q -> ext_theory Γ Δ (p⇒q).
Lemma use_beta Γ Δ Φ p q : Γ ⨾ Δ ⊢ₗF p:LProp -> Γ ⨾ Δ ⊢ₗF q:LProp -> beta_equal p q ->
 fderiv ext_theory Γ Δ Φ p -> fderiv ext_theory Γ Δ Φ q.
Proof. intros P Q E H;eapply F_ImpE;[apply F_Axiom,standard_beta;[exact P|exact Q|exact E]|exact H]. Qed.
Lemma and_intro ax Γ Δ Φ p q : fderiv ax Γ Δ Φ p -> fderiv ax Γ Δ Φ q -> fderiv ax Γ Δ Φ (PAnd p q).
Proof.
 intros P Q;assert (D:fderiv ax Γ Δ Φ (p⇒q⇒PAnd p q)).
 { apply F_ImpI,F_ImpI,F_AllLI,F_ImpI;eapply F_ImpE;[eapply F_ImpE|];apply F_Hyp;[left|right;right;left|right;left];reflexivity. }
 eapply F_ImpE;[eapply F_ImpE;[exact D|exact P]|exact Q].
Qed.
Lemma canonical_value_germ A τ p : beta_equal (hvv (representative (LArrV A τ) p)) (representative τ (hv p)).
Proof.
 change (beta_equal (LAppV (LAppV (ren_ltm id id (fun i=>S(S i)) id (representative (LArrV A τ) p)) (var_vl 1)) (var_vl 0)) (representative τ (hv p))).
 rewrite representative_ren;apply canonical_value_beta.
Qed.
Lemma canonical_logic_germ A τ p : beta_equal (hll (representative (LArrL A τ) p)) (representative τ (hl p)).
Proof.
 change (beta_equal (LAppL (LAppL (ren_ltm id id id (fun i=>S(S i)) (representative (LArrL A τ) p)) (var_ltm 1)) (var_ltm 0)) (representative τ (hl p))).
 rewrite representative_ren;apply canonical_logic_beta.
Qed.

Theorem logical_representative τ : source_sort τ -> forall Γ Δ Φ p,Γ ⨾ Δ ⊢ₗF p:τ ->
 fderiv ext_theory Γ Δ Φ (related τ (representative τ p) p).
Proof.
 induction τ;intros S Γ Δ Φ p P;cbn [related].
 - apply and_intro;apply F_ImpI,F_Hyp;left;reflexivity.
 - destruct S as [A T];apply F_AllVI,F_AllVI,F_ImpI.
   eapply use_beta with (p:=related τ (representative τ (hv p)) (hv p)).
   + apply related_typed;[exact T|apply representative_typed,typed_hv,P|apply typed_hv,P].
   + apply related_typed;[exact T|apply typed_hvv,representative_typed,P|apply typed_hv,P].
   + apply related_conversion;[apply beta_sym,canonical_value_germ|constructor].
   + apply IHτ;[exact T|apply typed_hv,P].
 - destruct S as [A T];apply F_AllLI,F_AllLI,F_ImpI.
   eapply use_beta with (p:=related τ2 (representative τ2 (hl p)) (hl p)).
   + apply related_typed;[exact T|apply representative_typed,typed_hl,P|apply typed_hl,P].
   + apply related_typed;[exact T|apply typed_hll,representative_typed,P|apply typed_hl,P].
   + apply related_conversion;[apply beta_sym,canonical_logic_germ|constructor].
   + apply IHτ2;[exact T|apply typed_hl,P].
Qed.
Print Assumptions logical_representative.

Lemma smart_allv A m v l : smart_sub v l (PAllV A m) = PAllV A (smart_sub (up_vl_vl v) (up_vl_ltm l) m).
Proof. unfold smart_sub;cbn [subst_ltm];rewrite instId'_vty;f_equal;apply ext_ltm;intros i;unfold_ups;cbn;reflexivity. Qed.
Lemma smart_alll T m v l : smart_sub v l (PAllL T m) = PAllL T (smart_sub v (up_ltm_ltm l) m).
Proof. unfold smart_sub;cbn [subst_ltm];rewrite instId'_lty;f_equal;apply ext_ltm;intros i;unfold_ups;cbn;asimpl;reflexivity. Qed.
Lemma smart_imp p q v l : smart_sub v l (p⇒q)=PImp (smart_sub v l p) (smart_sub v l q).
Proof. reflexivity. Qed.
Lemma smart_weaken v l p : smart_sub v (up_ltm_ltm l) (lift_ltm p)=lift_ltm (smart_sub v l p).
Proof. unfold smart_sub,lift_ltm;rewrite renSubst_ltm substRen_ltm;apply ext_ltm;intros i;unfold up_ltm_ltm,funcomp;cbn;asimpl;reflexivity. Qed.
Lemma smart_and p q v l : smart_sub v l (PAnd p q)=PAnd (smart_sub v l p) (smart_sub v l q).
Proof. unfold PAnd;rewrite smart_alll !smart_imp !smart_weaken;reflexivity. Qed.
Lemma smart_graph A x y v l : smart_sub v l (graph A x y)=graph A (subst_vl var_vty var_cty v x) (subst_vl var_vty var_cty v y).
Proof. replace (smart_sub v l (graph A x y)) with (observe_formula v (graph A x y));[apply graph_sub|reflexivity]. Qed.
Lemma smart_hvv v l p : smart_sub (up_vl_vl (up_vl_vl v)) (up_vl_ltm (up_vl_ltm l)) (hvv p)=hvv (smart_sub v l p).
Proof.
 unfold smart_sub,hvv,raisev;cbn [subst_ltm];f_equal;f_equal;rewrite renSubst_ltm substRen_ltm;
 apply ext_ltm;intros i;unfold_ups;unfold up_vl_ltm;cbn;unfold funcomp;cbn;rewrite ?renRen_vl ?renRen_ltm;reflexivity.
Qed.
Lemma smart_hll v l p : smart_sub v (up_ltm_ltm (up_ltm_ltm l)) (hll p)=hll (smart_sub v l p).
Proof.
 unfold smart_sub,hll,raisel;cbn [subst_ltm];f_equal;f_equal;rewrite renSubst_ltm substRen_ltm;
 apply ext_ltm;intros i;unfold_ups;unfold up_ltm_ltm;cbn;unfold funcomp;cbn;asimpl;try reflexivity;rewrite ?renRen_ltm;reflexivity.
Qed.
Lemma related_sub τ : forall v l q p, smart_sub v l (related τ q p)=related τ (smart_sub v l q) (smart_sub v l p).
Proof.
 induction τ;intros g l q p;cbn [related].
 - unfold PIff;rewrite smart_and !smart_imp;reflexivity.
 - rewrite !smart_allv smart_imp smart_graph IHτ smart_hvv smart_hv;reflexivity.
 - rewrite !smart_alll smart_imp IHτ1 IHτ2 smart_hll smart_hl;reflexivity.
Qed.
Lemma related_ren τ q p r l : ren_ltm id id r l (related τ q p)=related τ (ren_ltm id id r l q) (ren_ltm id id r l p).
Proof. rewrite !rinstInst'_ltm;apply related_sub. Qed.
Definition protect_log τ p := PAllL (public_sort τ) (PAllL τ
  (related τ (var_ltm 1) (var_ltm 0) ⇒ ren_ltm id id id (up_ren unscoped.shift) p)).
Lemma protect_log_ren r τ p : ren_ltm id id id r (protect_log τ p) = protect_log τ (ren_ltm id id id (up_ren r) p).
Proof. unfold protect_log;cbn [ren_ltm];rewrite !rinstId'_lty related_ren !renRen_ltm;f_equal;f_equal;f_equal;apply extRen_ltm;intros [|i];reflexivity. Qed.
Lemma two_logical ax Γ Δ Φ A D p z x : fderiv ax Γ Δ Φ (PAllL A (PAllL D p)) -> Γ ⨾ Δ ⊢ₗF z:A -> Γ ⨾ Δ ⊢ₗF x:D ->
 fderiv ax Γ Δ Φ (smart_sub var_vl (scons x (scons z var_ltm)) p).
Proof.
 intros H Z X;pose proof (F_AllLE _ _ _ _ _ _ _ H Z) as O;unfold instP_ltm in O;cbn [subst_ltm] in O;rewrite instId'_lty in O.
 pose proof (F_AllLE _ _ _ _ _ _ _ O X) as R;unfold instP_ltm in R;rewrite substSubst_ltm in R.
 match type of R with fderiv _ _ _ _ ?q => replace (smart_sub var_vl (scons x (scons z var_ltm)) p) with q;[exact R|] end.
 apply ext_ltm;intros [|i];unfold_ups;unfold up_ltm_ltm;cbn;unfold funcomp;cbn;try reflexivity;apply inst_lift_ltm.
Qed.
Lemma public_logical_elim ax Γ Δ Φ τ p x z : fderiv ax Γ Δ Φ (protect_log τ p) -> Γ ⨾ Δ ⊢ₗF z:public_sort τ -> Γ ⨾ Δ ⊢ₗF x:τ ->
 fderiv ax Γ Δ Φ (related τ z x) -> fderiv ax Γ Δ Φ (instP_ltm p x).
Proof.
 intros H Z X G;pose proof (two_logical _ _ _ _ _ _ _ _ _ H Z X) as R.
 rewrite smart_imp related_sub in R. unfold smart_sub in R;rewrite renSubst_ltm in R.
 unfold instP_ltm;match type of R with fderiv _ _ _ _ (PImp _ ?q) => replace (subst_ltm var_vty var_cty var_vl (scons x var_ltm) p) with q;
 [eapply F_ImpE;[exact R|exact G]|apply ext_ltm;intros [|i];reflexivity] end.
Qed.
Lemma logical_from_private ax Γ Δ Φ τ p : fderiv ax Γ Δ Φ ((PAllL τ p) ⇒ protect_log τ p).
Proof.
 apply F_ImpI,F_AllLI,F_AllLI,F_ImpI.
 set (Δ':=τ::public_sort τ::Δ). set (F:=related τ (var_ltm 1) (var_ltm 0)::map lift_ltm (map lift_ltm (PAllL τ p::Φ))).
 assert (D:fderiv ax Γ Δ' F (PAllL τ (ren_ltm id id id (up_ren (fun i=>S(S i))) p))).
 { apply F_Hyp;right;left;unfold lift_ltm;cbn [ren_ltm];rewrite !rinstId'_lty renRen_ltm;f_equal;apply extRen_ltm;intros [|i];reflexivity. }
 pose proof (F_AllLE _ _ _ _ _ _ _ D (FL_Var Γ Δ' 0 τ eq_refl)) as H;unfold instP_ltm in H;rewrite renSubst_ltm in H;rewrite rinstInst'_ltm.
 match type of H with fderiv _ _ _ _ ?q => match goal with |- fderiv _ _ _ _ ?z => replace z with q;[exact H|] end end.
 apply ext_ltm;intros [|i];reflexivity.
Qed.
Lemma logical_to_private Γ Δ Φ τ p : source_sort τ -> fderiv ext_theory Γ Δ Φ (protect_log τ p ⇒ PAllL τ p).
Proof.
 intro S;apply F_ImpI,F_AllLI. set (Δ':=τ::Δ). set (F:=map lift_ltm (protect_log τ p::Φ)).
 assert (T:Γ ⨾ Δ' ⊢ₗF var_ltm 0:τ) by (constructor;reflexivity).
 assert (D:fderiv ext_theory Γ Δ' F (protect_log τ (ren_ltm id id id (up_ren unscoped.shift) p))).
 { apply F_Hyp;left;apply protect_log_ren. }
 pose proof (public_logical_elim _ _ _ _ τ _ (var_ltm 0) (representative τ (var_ltm 0)) D (representative_typed _ _ _ _ T) T (logical_representative τ S _ _ _ _ T)) as H.
 unfold instP_ltm in H;rewrite renSubst_ltm in H.
 match type of H with fderiv _ _ _ _ ?q => replace p with q;[exact H|] end.
 apply idSubst_ltm;intros [|i];reflexivity.
Qed.
Theorem logical_quantification Γ Δ Φ τ p : source_sort τ ->
 fderiv ext_theory Γ Δ Φ (PAllL τ p ⇒ protect_log τ p) /\ fderiv ext_theory Γ Δ Φ (protect_log τ p ⇒ PAllL τ p).
Proof. intros S;split;[apply logical_from_private|apply logical_to_private,S]. Qed.
Print Assumptions logical_quantification.
