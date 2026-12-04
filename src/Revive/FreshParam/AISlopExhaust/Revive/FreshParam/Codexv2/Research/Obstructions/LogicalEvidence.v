(* Logical type arguments chosen by their equality relation. The binders
   below contain no Case X witness. A specific source type can be supplied
   together with any internally proved symmetric and transitive relation.
   We construct such evidence from arbitrary native FPL observations. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Translate Derived.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
Import ListNotations.
Open Scope prop_scope.

Definition symmetric A R := PAllV A (PAllV A
  (app2 (lift_vl (lift_vl R)) (var_vl 1) (var_vl 0) ⇒
   app2 (lift_vl (lift_vl R)) (var_vl 0) (var_vl 1))).
Definition transitive A R := PAllV A (PAllV A (PAllV A
  (app2 (lift_vl (lift_vl (lift_vl R))) (var_vl 2) (var_vl 1) ⇒
   app2 (lift_vl (lift_vl (lift_vl R))) (var_vl 1) (var_vl 0) ⇒
   app2 (lift_vl (lift_vl (lift_vl R))) (var_vl 2) (var_vl 0)))).
Definition all_with_per A body :=
  PAllL (Rel A A)
   (symmetric A (var_ltm 0) ⇒ transitive A (var_ltm 0) ⇒ body).
Definition all_vtype body := PAllTV (all_with_per (var_vty 0) body).
Definition all_ctype body := PAllTC (all_with_per (TU (var_cty 0)) body).

Lemma instantiate_per Γ Δ Φ A body R :
  Γ ⨾ Δ ⨾ Φ ⊩₀ all_with_per A body ->
  Γ ⨾ Δ ⊢ₗF R : Rel A A ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ symmetric A R ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ transitive A R ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ instP_ltm body R.
Proof.
  intros D T S Tr.
  pose proof (F_AllLE _ _ _ _ _ _ _ D T) as U.
  unfold all_with_per, symmetric, transitive, instP_ltm, app2, lift_vln in U.
  cbn [subst_ltm ren_ltm subst_lty subst_vty subst_vl] in U.
  repeat rewrite instId'_vty in U.
  change (Γ ⨾ Δ ⨾ Φ ⊩₀ symmetric A R ⇒ transitive A R ⇒ instP_ltm body R) in U.
  exact (F_ImpE _ _ _ _ _ _ (F_ImpE _ _ _ _ _ _ U S) Tr).
Qed.

Ltac binder_inst :=
  unfold all_with_per, symmetric, transitive, instP_vty, instP_cty, app2,
         lift_vl, Rel; cbn;
  unfold up_ltm_vty, up_ltm_cty, up_vl_vty, up_vl_cty, funcomp, scons; cbn;
  repeat rewrite ?rinstId'_vty, ?rinstId'_cty;
  repeat first [reflexivity | solve [apply ext_ltm; intros [|i]; unfold_ups; cbn;
    rewrite ?rinstId'_vty, ?rinstId'_cty; reflexivity] | progress f_equal].

Lemma specialize_value_binder body A :
  instP_vty (all_with_per (var_vty 0) body) A = all_with_per A (instP_vty body A).
Proof. binder_inst. Qed.
Lemma specialize_comp_binder body B :
  instP_cty (all_with_per (TU (var_cty 0)) body) B =
  all_with_per (TU B) (instP_cty body B).
Proof. binder_inst. Qed.
Lemma logical_value_type_elimination Γ Δ Φ body A R :
  Γ ⨾ Δ ⨾ Φ ⊩₀ all_vtype body ->
  Γ ⨾ Δ ⊢ₗF R : Rel A A ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ symmetric A R ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ transitive A R ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ instP_ltm (instP_vty body A) R.
Proof.
  intros D Fr S Tr. eapply instantiate_per; [|exact Fr|exact S|exact Tr].
  pose proof (F_AllTVE _ _ _ _ _ A D) as U.
  rewrite specialize_value_binder in U. exact U.
Qed.
Lemma logical_comp_type_elimination Γ Δ Φ body B R :
  Γ ⨾ Δ ⨾ Φ ⊩₀ all_ctype body ->
  Γ ⨾ Δ ⊢ₗF R : CRel B B ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ symmetric (TU B) R ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ transitive (TU B) R ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ instP_ltm (instP_cty body B) R.
Proof.
  intros D Fr S Tr. eapply instantiate_per; [|exact Fr|exact S|exact Tr].
  pose proof (F_AllTCE _ _ _ _ _ B D) as U.
  rewrite specialize_comp_binder in U. exact U.
Qed.

(* A computation-valued observer is usable at any actual FPL value type.
   Its observations are compared as thunks, so effects and divergence
   remain under the target's ordinary value equality. *)
Definition observe f v := VThunk (App (Force f) v).
Definition lift_val n v := ren_vl id id (fun i => n + i) v.
Definition kernel A C f :=
  LLamV A (LLamV A (PEq (TU C)
    (observe (lift_val 2 f) (var_vl 1)) (observe (lift_val 2 f) (var_vl 0)))).

Lemma logical_value_type_intro Γ Δ Φ body :
  shiftV Γ ⨾ Rel (var_vty 0) (var_vty 0)::shiftLV Δ ⨾
  transitive (var_vty 0) (var_ltm 0)::symmetric (var_vty 0) (var_ltm 0)::
     map lift_ltm (map lift_vty Φ) ⊩₀ body ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ all_vtype body.
Proof. intros D; apply F_AllTVI, F_AllLI, F_ImpI, F_ImpI, D. Qed.
Lemma logical_comp_type_intro Γ Δ Φ body :
  shiftC Γ ⨾ CRel (var_cty 0) (var_cty 0)::shiftLC Δ ⨾
  transitive (TU (var_cty 0)) (var_ltm 0)::symmetric (TU (var_cty 0)) (var_ltm 0)::
     map lift_ltm (map lift_cty Φ) ⊩₀ body ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ all_ctype body.
Proof. intros D; apply F_AllTCI, F_AllLI, F_ImpI, F_ImpI, D. Qed.

Definition sub2 body v w := subst_ltm var_vty var_cty (scons w (scons v var_vl)) var_ltm body.
Lemma two_elimination Γ Δ Φ A B body v w :
  Γ ⨾ Δ ⨾ Φ ⊩₀ ∀ᵥ A, ∀ᵥ B, body -> Γ ⊢Fv v:A -> Γ ⊢Fv w:B ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ sub2 body v w.
Proof.
  intros H Tv Tw. pose proof (F_AllVE _ _ _ _ _ _ _ H Tv) as U.
  unfold instP_vl in U. cbn [subst_ltm] in U. rewrite instId'_vty in U.
  pose proof (F_AllVE _ _ _ _ _ _ _ U Tw) as V.
  unfold instP_vl in V. unfold sub2.
  rewrite substSubst_ltm in V.
  match type of V with fderiv _ _ _ _ ?e =>
    replace (subst_ltm var_vty var_cty (scons w (scons v var_vl)) var_ltm body) with e; [exact V|]
  end.
  apply ext_ltm; intros [|i]; unfold_ups; cbn; unfold funcomp; cbn; try reflexivity.
  apply subst_vl_shift.
Qed.

Definition respects A R P := (∀ᵥ A, ∀ᵥ A,
  app2 (lift_vl (lift_vl R)) (var_vl 1) (var_vl 0) ⇒
  LAppV (lift_vl (lift_vl P)) (var_vl 1) ⇒ LAppV (lift_vl (lift_vl P)) (var_vl 0)).
Lemma sub2_weak R v w : sub2 (lift_vl (lift_vl R)) v w = R.
Proof.
  unfold sub2, lift_vl. rewrite !renSubst_ltm.
  apply idSubst_ltm; intros i; reflexivity.
Qed.
Lemma respects_apply Γ Δ Φ A R P v w :
  Γ ⨾ Δ ⨾ Φ ⊩₀ respects A R P ->
  Γ ⊢Fv v:A -> Γ ⊢Fv w:A ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ app2 R v w -> Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV P v ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV P w.
Proof.
  intros D Tv Tw Relates Pv. pose proof (two_elimination _ _ _ _ _ _ _ _ D Tv Tw) as E.
  unfold respects, app2 in E. cbn [sub2 subst_ltm subst_vl] in E.
  change (Γ ⨾ Δ ⨾ Φ ⊩₀ app2 (sub2 (lift_vl (lift_vl R)) v w) v w ⇒
    LAppV (sub2 (lift_vl (lift_vl P)) v w) v ⇒ LAppV (sub2 (lift_vl (lift_vl P)) v w) w) in E.
  rewrite !sub2_weak in E. exact (F_ImpE _ _ _ _ _ _ (F_ImpE _ _ _ _ _ _ E Relates) Pv).
Qed.

(* Higher-order predicates quantified by the translated logic are required
   to respect the relation. This is a proof binder, not an assumption about
   all predicates of the underlying target language. *)
Definition all_predicates A R body := PAllL (LArrV A LProp)
  (respects A (lift_ltm R) (var_ltm 0) ⇒ body).

Lemma all_predicates_intro Γ Δ Φ A R body :
  Γ ⨾ LArrV A LProp :: Δ ⨾ respects A (lift_ltm R) (var_ltm 0)::map lift_ltm Φ ⊩₀ body ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ all_predicates A R body.
Proof. intros D; apply F_AllLI, F_ImpI, D. Qed.

Lemma respect_sub_ltm A R P :
  instP_ltm (respects A (lift_ltm R) (var_ltm 0)) P = respects A R P.
Proof.
  unfold respects, app2, lift_vl, lift_ltm, instP_ltm. cbn.
  rewrite !instId'_vty. unfold up_vl_ltm, funcomp at 1; cbn.
  repeat first [reflexivity | rewrite renSubst_ltm | rewrite renRen_ltm
    | solve [symmetry; apply idSubst_ltm; intros; reflexivity]
    | solve [rewrite rinstInst'_ltm; apply ext_ltm; intros [|i]; reflexivity]
    | progress f_equal].
Qed.

Lemma all_predicates_elim Γ Δ Φ A R body P :
  Γ ⨾ Δ ⨾ Φ ⊩₀ all_predicates A R body ->
  Γ ⨾ Δ ⊢ₗF P : LArrV A LProp ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ respects A R P ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ instP_ltm body P.
Proof.
  intros H T E. pose proof (F_AllLE _ _ _ _ _ _ _ H T) as D.
  change (Γ ⨾ Δ ⨾ Φ ⊩₀ instP_ltm (respects A (lift_ltm R) (var_ltm 0)) P ⇒ instP_ltm body P) in D.
  rewrite respect_sub_ltm in D. exact (F_ImpE _ _ _ _ _ _ D E).
Qed.

Lemma kernel_beta A C f v w :
  lconv (app2 (kernel A C f) v w) (PEq (TU C) (observe f v) (observe f w)).
Proof.
  unfold app2, kernel, observe, lift_val.
  eapply LC_Trans; [apply LC_Step, LS_AppV, LS_BetaV|].
  eapply LC_Trans; [apply LC_Step, LS_BetaV|].
  assert (from_eq : forall p q, p=q -> lconv p q) by (intros p q ->;apply LC_Refl). apply from_eq.
  unfold instP_vl. cbn [subst_ltm subst_vty subst_vl subst_cm].
  rewrite !instId'_cty. repeat rewrite substSubst_vl. rewrite renSubst_vl.
  repeat first [reflexivity | solve [apply idSubst_vl; intros; reflexivity] | progress f_equal].
  apply subst_vl_shift.
Qed.

Lemma observe_typed Γ A C f v :
  Γ ⊢Fv f : TU (TArr A C) -> Γ ⊢Fv v : A -> Γ ⊢Fv observe f v : TU C.
Proof. intros F V; apply T_Thunk; eapply T_App; [apply T_Force, F|exact V]. Qed.

Lemma kernel_formation Γ Δ A C f :
  Γ ⊢Fv f : TU (TArr A C) -> Γ ⨾ Δ ⊢ₗF kernel A C f : Rel A A.
Proof.
  intros F. apply FL_LamV, FL_LamV, FL_Eq.
  all: eapply observe_typed; [|apply T_Var; reflexivity].
  all: unfold lift_val; pose proof (proj1 (typed_ren FPL) _ _ _ _ F id id (fun n=>2+n) (A::A::Γ)) as W;
       rewrite rinstId'_vty in W; apply W; intros i; cbn; destruct (nth_error Γ i); cbn;
       rewrite ?rinstId'_vty; reflexivity.
Qed.

Lemma weaken_value Γ A V B : Γ ⊢Fv V : B -> A::Γ ⊢Fv ren_vl id id shift V : B.
Proof.
  intros T. pose proof (proj1 (typed_ren FPL) _ _ _ _ T id id shift (A :: Γ)) as H.
  rewrite rinstId'_vty in H. apply H. intros i. cbn.
  destruct (nth_error Γ i); cbn; [rewrite rinstId'_vty|]; reflexivity.
Qed.

Lemma native_symmetry Γ Δ Φ A v w :
  Γ ⊢Fv v:A -> Γ ⨾ Δ ⨾ Φ ⊩₀ v =[A] w -> Γ ⨾ Δ ⨾ Φ ⊩₀ w =[A] v.
Proof.
  intros T E.
  pose proof (F_Subst _ _ _ _ _ _ _ (PEq A (var_vl 0) (ren_vl id id shift v))
    ltac:(apply FL_Eq;[apply T_Var;reflexivity|apply weaken_value,T]) E) as Sym.
  unfold instP_vl in Sym. cbn [subst_ltm subst_vl] in Sym.
  rewrite !instId'_vty, !subst_vl_shift in Sym. apply Sym,F_Refl,T.
Qed.

Lemma native_transitivity Γ Δ Φ A u v w :
  Γ ⊢Fv u:A -> Γ ⨾ Δ ⨾ Φ ⊩₀ u =[A] v -> Γ ⨾ Δ ⨾ Φ ⊩₀ v =[A] w ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ u =[A] w.
Proof.
  intros T E E'.
  pose proof (F_Subst _ _ _ _ _ _ _ (PEq A (ren_vl id id shift u) (var_vl 0))
    ltac:(apply FL_Eq;[apply weaken_value,T|apply T_Var;reflexivity]) E') as Trans.
  unfold instP_vl in Trans. cbn [subst_ltm subst_vl] in Trans.
  rewrite !instId'_vty, !subst_vl_shift in Trans. apply Trans,E.
Qed.

Lemma kernel_shift A C f :
  lift_vl (kernel A C f) = kernel A C (ren_vl id id shift f).
Proof.
  unfold lift_vl, kernel, observe, lift_val. cbn [ren_ltm ren_vty ren_vl ren_cm].
  rewrite !rinstId'_vty, !rinstId'_cty. rewrite !renRen_vl.
  repeat first [reflexivity | solve [apply extRen_vl; intros; reflexivity] | progress f_equal].
Qed.

Lemma kernel_symmetric Γ Δ Φ A C f :
  Γ ⊢Fv f : TU (TArr A C) -> Γ ⨾ Δ ⨾ Φ ⊩₀ symmetric A (kernel A C f).
Proof.
  intros F. unfold symmetric. rewrite !kernel_shift.
  apply F_AllVI,F_AllVI,F_ImpI. eapply F_Conv; [|apply LC_Sym,kernel_beta].
  apply native_symmetry.
  - eapply observe_typed; [apply weaken_value,weaken_value,F|constructor;reflexivity].
  - eapply F_Conv; [apply F_Hyp;left;reflexivity|apply kernel_beta].
Qed.

Lemma kernel_transitive Γ Δ Φ A C f :
  Γ ⊢Fv f : TU (TArr A C) -> Γ ⨾ Δ ⨾ Φ ⊩₀ transitive A (kernel A C f).
Proof.
  intros F. unfold transitive. rewrite !kernel_shift.
  apply F_AllVI,F_AllVI,F_AllVI,F_ImpI,F_ImpI. eapply F_Conv; [|apply LC_Sym,kernel_beta].
  eapply native_transitivity.
  - eapply observe_typed; [apply weaken_value,weaken_value,weaken_value,F|constructor;reflexivity].
  - eapply F_Conv; [apply F_Hyp;right;left;reflexivity|apply kernel_beta].
  - eapply F_Conv; [apply F_Hyp;left;reflexivity|apply kernel_beta].
Qed.

Theorem instantiate_observed_type Γ Δ Φ body A C f :
  Γ ⨾ Δ ⨾ Φ ⊩₀ all_vtype body -> Γ ⊢Fv f : TU (TArr A C) ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ instP_ltm (instP_vty body A) (kernel A C f).
Proof.
  intros H T. eapply logical_value_type_elimination; [exact H|apply kernel_formation,T
    |apply kernel_symmetric,T|apply kernel_transitive,T].
Qed.

Lemma kernel_leibniz Γ Δ Φ A C f v w φ :
  TU C :: Γ ⨾ Δ ⊢ₗF φ : LProp ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ app2 (kernel A C f) v w ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ instP_vl φ (observe f v) ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ instP_vl φ (observe f w).
Proof.
  intros Form Eq At. eapply F_Subst; [exact Form| |exact At].
  eapply F_Conv; [exact Eq|apply kernel_beta].
Qed.

Definition value_observer A :=
  VThunk (Lam (trV A) (Wv A (var_vl 0) (ret (trV A) (var_vl 0)))).
Definition computation_observer B :=
  VThunk (Lam (TU (trC B)) (Wc B (Force (var_vl 0)))).

Lemma value_observer_typed Γ A :
  Γ ⊢Fv value_observer A : TU (TArr (trV A) (FTy (trV A))).
Proof.
  apply T_Thunk,T_Lam; [exact I|].
  apply (proj1 W_typed); [constructor;reflexivity|].
  apply T_Ret; [exact I|constructor;reflexivity].
Qed.
Lemma computation_observer_typed Γ B :
  Γ ⊢Fv computation_observer B : TU (TArr (TU (trC B)) (trC B)).
Proof.
  apply T_Thunk,T_Lam; [exact I|].
  apply (proj2 W_typed),T_Force,T_Var;reflexivity.
Qed.
Definition value_kernel A := kernel (trV A) (FTy (trV A)) (value_observer A).
Definition computation_kernel B := kernel (TU (trC B)) (trC B) (computation_observer B).

Theorem value_wrapper_certificate Γ Δ Φ body A :
  Γ ⨾ Δ ⨾ Φ ⊩₀ all_vtype body ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ instP_ltm (instP_vty body (trV A)) (value_kernel A).
Proof. intros D; eapply instantiate_observed_type;[exact D|apply value_observer_typed]. Qed.
Theorem computation_wrapper_per_certificate Γ Δ Φ body B :
  Γ ⨾ Δ ⨾ Φ ⊩₀ all_ctype body ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ instP_ltm (instP_cty body (trC B)) (computation_kernel B).
Proof.
  intros D. eapply logical_comp_type_elimination; [exact D|apply kernel_formation,computation_observer_typed
     |apply kernel_symmetric,computation_observer_typed|apply kernel_transitive,computation_observer_typed].
Qed.
Print Assumptions value_wrapper_certificate.
Print Assumptions computation_wrapper_per_certificate.
Print Assumptions kernel_leibniz.

(* Higher-order equality cannot be relaxed while leaving every predicate
   unrestricted: the target predicate "equal to v" recovers raw equality. *)
Definition pred A := LArrV A LProp.
Definition unrestricted_leibniz A v w :=
  PAllL (pred A) (LAppV (var_ltm 0) v ⇒ LAppV (var_ltm 0) w).

Lemma raw_leibniz_to_equality Γ Δ Φ A v w :
  Γ ⊢Fv v:A -> Γ ⨾ Δ ⨾ Φ ⊩₀ unrestricted_leibniz A v w ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ v =[A] w.
Proof.
  intros Tv L. set (p := LLamV A (PEq A (ren_vl id id shift v) (var_vl 0))).
  assert (Tp : Γ ⨾ Δ ⊢ₗF p : pred A) by
    (apply FL_LamV,FL_Eq;[apply weaken_value,Tv|apply T_Var;reflexivity]).
  pose proof (F_AllLE _ _ _ _ _ _ _ L Tp) as Step.
  change (Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV p (subst_vl var_vty var_cty var_vl v) ⇒
                      LAppV p (subst_vl var_vty var_cty var_vl w)) in Step.
  rewrite !instId'_vl in Step.
  assert (beta : forall u, lconv (LAppV p u) (v =[A] u)).
  { intro u. unfold p. eapply LC_Trans; [apply LC_Step,LS_BetaV|].
    unfold instP_vl;cbn. rewrite instId'_vty,subst_vl_shift. apply LC_Refl. }
  eapply F_Conv; [|apply beta]. eapply F_ImpE;[exact Step|].
  eapply F_Conv;[apply F_Refl,Tv|apply LC_Sym,beta].
Qed.

(* The very same statement is derivable in the source PL: it is the
   rule-by-rule obligation that forces respect guards on target predicates. *)
Lemma source_predicate_substitution A v w Γ Δ :
  Γ ⊢PLv v:A -> Γ ⊢PLv w:A ->
  Γ ⨾ Δ ⨾ [] ⊩ (v =[A] w ⇒ unrestricted_leibniz A v w).
Proof.
  intros Tv Tw. apply D_ImpI,D_AllLI,D_ImpI.
  set (body := LAppV (var_ltm 0) (var_vl 0)).
  match goal with |- deriv _ _ ?hyps _ => pose proof (D_Subst Γ (pred A::Δ) hyps A v w body
    ltac:(eapply L_AppV;[apply L_Var;reflexivity|apply T_Var;reflexivity])) as E end.
  unfold body,instP_vl in E;cbn in E.
  apply E;apply D_Hyp; cbn; [right;left|left]; try rewrite rinstId'_vty, !rinstId'_vl;reflexivity.
Qed.
Print Assumptions raw_leibniz_to_equality.
Print Assumptions source_predicate_substitution.

Definition guarded_leibniz A R v w := all_predicates A R
  (LAppV (var_ltm 0) v ⇒ LAppV (var_ltm 0) w).

Lemma relation_to_guarded_leibniz Γ Δ Φ A R v w :
  Γ ⊢Fv v:A -> Γ ⊢Fv w:A ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ app2 R v w ⇒ guarded_leibniz A R v w.
Proof.
  intros Tv Tw. apply F_ImpI,all_predicates_intro,F_ImpI.
  eapply (respects_apply _ _ _ A (lift_ltm R) (var_ltm 0)).
  - apply F_Hyp;right;left;reflexivity.
  - exact Tv.
  - exact Tw.
  - apply F_Hyp; right;right;left. unfold lift_ltm,app2. cbn [ren_ltm].
    now rewrite !rinstId'_vl.
  - apply F_Hyp;left;reflexivity.
Qed.

Definition same_observation A C f v :=
  LLamV A (PEq (TU C) (ren_vl id id shift (observe f v))
               (observe (ren_vl id id shift f) (var_vl 0))).
Lemma same_observation_beta A C f v u :
  lconv (LAppV (same_observation A C f v) u) (PEq (TU C) (observe f v) (observe f u)).
Proof.
  unfold same_observation. eapply LC_Trans; [apply LC_Step,LS_BetaV|].
  unfold instP_vl; cbn [subst_ltm]. rewrite !subst_vl_shift. unfold observe at 2.
  cbn [subst_vl subst_cm]. rewrite subst_vl_shift, instId'_vty. apply LC_Refl.
Qed.

Lemma same_observation_shift A C f v :
  lift_vl (same_observation A C f v) =
  same_observation A C (ren_vl id id shift f) (ren_vl id id shift v).
Proof.
  unfold lift_vl, same_observation, observe. cbn [ren_ltm ren_vty ren_cm ren_vl].
  rewrite rinstId'_vty,rinstId'_cty. rewrite !renRen_vl.
  repeat first [reflexivity|solve [apply extRen_vl;intros;reflexivity]|progress f_equal].
Qed.

Lemma same_observation_typed Γ Δ A C f v :
  Γ ⊢Fv f:TU (TArr A C) -> Γ ⊢Fv v:A ->
  Γ ⨾ Δ ⊢ₗF same_observation A C f v : pred A.
Proof.
  intros F V. apply FL_LamV,FL_Eq.
  - apply weaken_value. eapply observe_typed;eassumption.
  - eapply observe_typed;[apply weaken_value,F|apply T_Var;reflexivity].
Qed.

Lemma same_observation_respects Γ Δ Φ A C f v :
  Γ ⊢Fv f:TU (TArr A C) -> Γ ⊢Fv v:A ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ respects A (kernel A C f) (same_observation A C f v).
Proof.
  intros F V. unfold respects. rewrite !kernel_shift,!same_observation_shift.
  apply F_AllVI,F_AllVI,F_ImpI,F_ImpI.
  eapply F_Conv; [|apply LC_Sym,same_observation_beta].
  eapply native_transitivity.
  - eapply observe_typed;apply weaken_value,weaken_value;[exact F|exact V].
  - eapply F_Conv;[apply F_Hyp;left;reflexivity|apply same_observation_beta].
  - eapply F_Conv;[apply F_Hyp;right;left;reflexivity|apply kernel_beta].
Qed.

Lemma guarded_leibniz_to_kernel Γ Δ Φ A C f v w :
  Γ ⊢Fv f:TU (TArr A C) -> Γ ⊢Fv v:A ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ guarded_leibniz A (kernel A C f) v w ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ app2 (kernel A C f) v w.
Proof.
  intros F V H.
  pose proof (all_predicates_elim _ _ _ _ _ _ _ H
    (same_observation_typed _ _ _ _ _ _ F V) (same_observation_respects _ _ _ _ _ _ _ F V)) as E.
  unfold instP_ltm in E. cbn [subst_ltm] in E. rewrite !instId'_vl in E.
  eapply F_Conv; [|apply LC_Sym,kernel_beta].
  eapply F_Conv; [|apply same_observation_beta].
  eapply F_ImpE; [exact E|]. eapply F_Conv; [|apply LC_Sym,same_observation_beta].
  apply F_Refl. eapply observe_typed; eassumption.
Qed.

Theorem observer_kernel_is_guarded_leibniz Γ Δ Φ A C f v w :
  Γ ⊢Fv f:TU (TArr A C) -> Γ ⊢Fv v:A -> Γ ⊢Fv w:A ->
  (Γ ⨾ Δ ⨾ Φ ⊩₀ app2 (kernel A C f) v w) <->
   (Γ ⨾ Δ ⨾ Φ ⊩₀ guarded_leibniz A (kernel A C f) v w).
Proof.
  intros F V W. split.
  - intros H. exact (F_ImpE _ _ _ _ _ _ (relation_to_guarded_leibniz _ _ _ _ _ _ _ V W) H).
  - intros H. eapply guarded_leibniz_to_kernel; eassumption.
Qed.
Print Assumptions observer_kernel_is_guarded_leibniz.
