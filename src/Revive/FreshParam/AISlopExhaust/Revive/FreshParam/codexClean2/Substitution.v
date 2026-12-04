(* A closing substitution after an open substitution is another closing
   substitution. CIU turns this fact into substitutivity of FPL contextual
   equivalence, including type substitution and substitution under binders. *)
From Stdlib Require Import List.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.ClaudeTT Require Import Compat CIU.
Import ListNotations.

(* TT tests contain well-typed stacks on both sides. Run M against a related
   pair of tests, then use CIU on the right stack in its current store. *)
Local Lemma ciu_related Γ B M N :
  [] ∣ Γ ⊢FPLc M : B -> [] ∣ Γ ⊢FPLc N : B ->
  ciu Γ M N B -> sem_c Γ M N B.
Proof.
  intros HM HN eq. split; [exact HM | split; [exact HN |]].
  intros ρ Hρ k w Hw γ δ HΓ.
  destruct (proj2 fundamental _ _ _ HM) as (_ & _ & self).
  destruct (self ρ Hρ k w Hw γ δ HΓ) as (left & _ & test).
  split; [exact left | split; [eapply close_typedR; eassumption |]].
  intros j u future Hu K K' HK HK' related o run.
  apply (proj1 (eq (wR u) _ _ δ K'
    (G_okR _ _ _ _ _ _ (G_mono _ _ _ _ _ _ _ _ Hρ future HΓ)) HK' o)).
  exact (test j u future Hu K K' HK HK' related o run).
Qed.

Local Lemma context_related Γ B M N :
  sem_c Γ M N B ->
  (forall C Δ D, FPL ∣ Γ ⊢ B ⇝c C : Δ ⊢ D ->
     sem_c Δ (cplug C M) (cplug C N) D) /\
  (forall C Δ A, FPL ∣ Γ ⊢ B ⇝v C : Δ ⊢ A ->
     sem_v Δ (vplug C M) (vplug C N) A).
Proof.
  intro eq. destruct fundamental as [values computations].
  apply ctx_typed_ind; intros; cbn [cplug vplug];
    eauto using compat_force,
      compat_lam, compat_app, compat_tlamV, compat_tappV, compat_tlamC,
      compat_tappC, compat_recb, compat_recprod, compat_halt, compat_fix,
      compat_new, compat_recosum, compat_pair, compat_thunk, compat_inj.
Qed.

Local Lemma finite_run s p t q :
  steps s p t q -> exists k, nsteps k s p t q.
Proof.
  induction 1 as [| ? ? ? ? ? ? step _ [i rest]].
  - exists 0; constructor.
  - exists (S i); econstructor; eassumption.
Qed.

Local Lemma related_observe P Q :
  sem_c [] P Q TObs -> forall o, reaches [] P o -> reaches [] Q o.
Proof.
  intros (_ & _ & related) o (heap & run).
  destruct (finite_run _ _ _ _ run) as [k bounded].
  pose (ρ := Env
    (fun i => EV (var_vty i) (var_vty i) (fun _ _ _ _ => True))
    (fun i => EC (var_cty i) (var_cty i) (fun _ _ _ _ => True))).
  assert (Hρ : env_ok ρ) by (split; intros i; cbn; unfold umono, tmono; auto).
  destruct (related ρ Hρ k (wempty k) (wf_wempty k) var_vl var_vl
    ltac:(intros [|i] A impossible; discriminate)) as (_ & _ & test).
  unfold closeL, closeR in test. cbn [σL τL σR τR ρ ρV ρC eL eR cL cR] in test.
  rewrite !instId'_cm in test.
  apply (test k (wempty k) (future_refl _ _) (wf_wempty k) [] []
    (ST_Nil _) (ST_Nil _)).
  - intros n u _ _ t t' (_ & _ & b & -> & -> & _) result (i & s & _ & hit).
    pose proof (nsteps_outcome_unique _ _ _ _ _ hit (wL u) (OHalt b)
      (St_refl _ _)) as ->. exists (wR u); constructor.
  - exists k, heap; auto.
Qed.

Theorem contextual_iff_ciu Γ B M N :
  [] ∣ Γ ⊢FPLc M : B -> [] ∣ Γ ⊢FPLc N : B ->
  (Γ ⊢FPL M ≅ N : B <-> ciu Γ M N B).
Proof.
  intros HM HN. split; [apply ctx_equiv_ciu |]. intro eq.
  split; [exact HM | split; [exact HN |]]. intros C HC.
  assert (forward := ciu_related _ _ _ _ HM HN eq).
  assert (back : ciu Γ N M B).
  { intros h a b γ K Hγ HK o. symmetry; apply eq; assumption. }
  pose proof (ciu_related _ _ _ _ HN HM back) as reverse.
  pose proof (proj1 (context_related _ _ _ _ forward) C [] TObs HC) as L.
  pose proof (proj1 (context_related _ _ _ _ reverse) C [] TObs HC) as R.
  split; [intro b; split | split].
  - exact (related_observe _ _ L (OHalt b)).
  - exact (related_observe _ _ R (OHalt b)).
  - exact (related_observe _ _ L OErr).
  - exact (related_observe _ _ R OErr).
Qed.

Theorem contextual_subst Γ Δ B M N a b γ :
  subst_ok FPL a b γ [] Γ Δ -> Γ ⊢FPL M ≅ N : B ->
  Δ ⊢FPL subst_cm a b γ M ≅ subst_cm a b γ N : subst_cty a b B.
Proof.
  intros Hγ equal. apply contextual_iff_ciu.
  - eapply (proj2 typed_close); [exact (proj1 equal) | reflexivity | exact Hγ].
  - eapply (proj2 typed_close); [exact (proj1 (proj2 equal)) | reflexivity | exact Hγ].
  - intros heap av ac δ K Hδ HK o.
    rewrite !substSubst_cm. rewrite substSubst_cty in HK.
    apply (ctx_equiv_ciu _ _ _ _ equal); [| exact HK].
    intros i A Hi. rewrite <- substSubst_vty.
    eapply (proj1 typed_close); [apply Hγ, Hi | reflexivity | exact Hδ].
Qed.

Corollary contextual_ren Γ Δ B M N rv rc rt :
  ren_ok rv rc rt Γ Δ -> Γ ⊢FPL M ≅ N : B ->
  Δ ⊢FPL ren_cm rv rc rt M ≅ ren_cm rv rc rt N : ren_cty rv rc B.
Proof.
  intros rename eq. rewrite !rinstInst'_cm, rinstInst'_cty.
  eapply contextual_subst; [| exact eq].
  intros i A Hi. apply T_Var. rewrite (rename i), Hi. cbn.
  now rewrite rinstInst'_vty.
Qed.

Corollary contextual_values Γ Δ B M N γ :
  (forall i A, nth_error Γ i = Some A -> [] ∣ Δ ⊢FPLv γ i : A) ->
  Γ ⊢FPL M ≅ N : B ->
  Δ ⊢FPL subst_cm var_vty var_cty γ M ≅ subst_cm var_vty var_cty γ N : B.
Proof.
  intros H eq. rewrite <- (subst_id_cty B) at 1.
  eapply contextual_subst; [| exact eq].
  intros i A Hi. rewrite subst_id_vty. apply H, Hi.
Qed.

Corollary contextual_head Γ A B M N V :
  [] ∣ Γ ⊢FPLv V : A -> A :: Γ ⊢FPL M ≅ N : B ->
  Γ ⊢FPL vsubst1 M V ≅ vsubst1 N V : B.
Proof.
  intros HV eq. eapply contextual_values; [| exact eq].
  intros [|i] X Hi; cbn in Hi.
  - injection Hi as <-; exact HV.
  - apply T_Var, Hi.
Qed.

Corollary contextual_variables Γ Δ B M N r :
  (forall i A, nth_error Γ i = Some A -> nth_error Δ (r i) = Some A) ->
  Γ ⊢FPL M ≅ N : B -> Δ ⊢FPL ren_cm id id r M ≅ ren_cm id id r N : B.
Proof.
  intros H eq. rewrite !rinstInst'_cm.
  eapply contextual_values; [| exact eq]. intros i A Hi. apply T_Var, H, Hi.
Qed.
