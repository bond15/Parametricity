(* Layer 4: the PL model M* over the step-indexed Kripke ⊤⊤ relation.

     terms:      a PL term t means W⟦t⟧  (WG Γ B (trc t))
     equality:   t =_B u  means  W⟦t⟧ ≅ctx W⟦u⟧  at the translated interface
     soundness:  a PL derivation of t =_B u gives W⟦t⟧ ≅ctx W⟦u⟧  ([Mstar_soundness],
                 which is the parent project's [wrapped_transfer])

   The route through the logical relation:
     1. [adequacy]       related in both directions at every level  ⇒  ≅ctx
     2. [completeness]   ≅ctx  ⇒  related at every level (the point of ⊤⊤)
     3. [wrapped_related] a PL derivation of t = u relates W⟦t⟧ and W⟦u⟧ in both directions.
        This is the crux of the outline. PL's ∀X ranges over Prop-level relations, while
        the logical relation's ∀ ranges over step-indexed Kripke relations, so the
        relational interpretation of PL formulas must be matched with "related at every
        level" in V⟦⟦A⟧⟧ρ. That holds at the identity environment ([identity_extension]);
        at general ρ it needs both directions at →, and the ⟸ direction at ∀ is not
        automatic.
   Proved here: [adequacy] (from [fundamental] lifted through contexts, [sem_cong]),
   [completeness] (from [fundamental] and [ctx_equiv_ciu], proved in CIU.v), and
   [Mstar_soundness] (from [adequacy] and [wrapped_related]). Admitted:
   [identity_extension], [wrapped_related].

   The relation is typed (see LogRel). Completeness needs this: an untyped test stack is
   not something a context can express, so ≅ctx says nothing about it.

   Candidate A of the outline restricts both ∀'s to ≅ctx-closed Prop relations, embedded
   as relations that are constant in level and world ([crel]). These are trivially
   monotone ([crel_mono]), so they are admissible instantiations of the T⟦∀X.B̲⟧ clause. *)

From Stdlib Require Import List Lia.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.ClaudeTT Require Import PLLogic Compat CIU.
Import ListNotations.

(* ---------- Adequacy and completeness ---------- *)

(* related in both directions, at every level and every world *)
Definition rel2 (Γ : list vty) (M M' : cm) (B : cty) : Prop :=
  sem_c Γ M M' B /\ sem_c Γ M' M B.

(* ---------- Congruence: sem_c is preserved by typed contexts ---------- *)

Lemma fund_v Γ V0 A : FPL ∣ [] ∣ Γ ⊢v V0 : A -> sem_v Γ V0 V0 A.
Proof. apply (proj1 fundamental). Qed.
Lemma fund_c Γ M B : FPL ∣ [] ∣ Γ ⊢c M : B -> sem_c Γ M M B.
Proof. apply (proj2 fundamental). Qed.

Lemma sem_cong Γ B M M' : sem_c Γ M M' B ->
  (forall C Γ' B', FPL ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B' -> sem_c Γ' (cplug C M) (cplug C M') B') /\
  (forall C Γ' A', FPL ∣ Γ ⊢ B ⇝v C : Γ' ⊢ A' -> sem_v Γ' (vplug C M) (vplug C M') A').
Proof.
  intros HM. apply ctx_typed_ind; intros; cbn [cplug vplug].
  all: first
    [ exact HM
    | solve [eapply compat_force; eauto using fund_v, fund_c]
    | solve [eapply compat_lam; eauto using fund_v, fund_c]
    | solve [eapply compat_app; eauto using fund_v, fund_c]
    | solve [eapply compat_tlamV; eauto using fund_v, fund_c]
    | solve [eapply compat_tappV; eauto using fund_v, fund_c]
    | solve [eapply compat_tlamC; eauto using fund_v, fund_c]
    | solve [eapply compat_tappC; eauto using fund_v, fund_c]
    | solve [eapply compat_recb; eauto using fund_v, fund_c]
    | solve [eapply compat_recprod; eauto using fund_v, fund_c]
    | solve [eapply compat_halt; eauto using fund_v, fund_c]
    | solve [eapply compat_fix; eauto using fund_v, fund_c]
    | solve [eapply compat_new; eauto using fund_v, fund_c]
    | solve [eapply compat_recosum; eauto using fund_v, fund_c]
    | solve [eapply compat_pair; eauto using fund_v, fund_c]
    | solve [eapply compat_thunk; eauto using fund_v, fund_c]
    | solve [eapply compat_inj; eauto using fund_v, fund_c] ].
Qed.

(* ---------- Adequacy ---------- *)

Lemma steps_nsteps Σ M Σ' M' : ⟨Σ ∣ M⟩ ↦* ⟨Σ' ∣ M'⟩ -> exists n, nsteps n Σ M Σ' M'.
Proof. induction 1 as [| ? ? ? ? ? ? Hs _ [n Hn]]; [exists 0; constructor | exists (S n); econstructor; eauto]. Qed.

(* the identity environment: type variables stand for themselves *)
Definition ρid : env :=
  Env (fun n => EV (var_vty n) (var_vty n) (fun _ _ _ _ => True))
      (fun n => EC (var_cty n) (var_cty n) (fun _ _ _ _ => True)).

Lemma env_ok_id : env_ok ρid.
Proof. split; intros n; cbn; intros ? ? ? ? ? ? ? ?; exact I. Qed.

(* related closed programs: every outcome of the left is an outcome of the right *)
Lemma sem_obs P Q : sem_c [] P Q TObs -> forall o, reaches [] P o -> reaches [] Q o.
Proof.
  intros (_ & _ & H) o [Σ Hr]. destruct (steps_nsteps _ _ _ _ Hr) as [n Hn].
  assert (HG : G [] ρid n (wempty n) var_vl var_vl) by (intros [|m] A Hm; discriminate).
  destruct (H ρid env_ok_id n (wempty n) (wf_wempty n) var_vl var_vl HG) as (_ & _ & HO).
  assert (EL : closeL ρid var_vl P = P) by (apply idSubst_cm; intros; reflexivity).
  assert (ER : closeR ρid var_vl Q = Q) by (apply idSubst_cm; intros; reflexivity).
  rewrite EL, ER in HO.
  refine (HO n (wempty n) (future_refl _ _) (wf_wempty n) [] [] (ST_Nil _) (ST_Nil _) _ o _).
  - intros j u _ _ T0 T0' (_ & _ & b & -> & -> & _) o0 (i & Σ1 & _ & Hi).
    pose proof (nsteps_outcome_unique _ _ _ _ _ Hi (wL u) (OHalt b) (St_refl _ _)) as ->.
    exists (wR u). constructor.
  - exists n, Σ. split; [lia | exact Hn].
Qed.

(* plug both sides into a context C, lift the relation through C ([sem_cong]), and
   observe at Obs, in both directions *)
Theorem adequacy Γ M M' B :
  FPL ∣ [] ∣ Γ ⊢c M : B -> FPL ∣ [] ∣ Γ ⊢c M' : B ->
  rel2 Γ M M' B -> Γ ⊢FPL M ≅ M' : B.
Proof.
  intros HM HM' [H12 H21]. split; [exact HM |]. split; [exact HM' |].
  intros C HC.
  pose proof (proj1 (sem_cong _ _ _ _ H12) C [] TObs HC) as P12.
  pose proof (proj1 (sem_cong _ _ _ _ H21) C [] TObs HC) as P21.
  split; [intros b; split | split].
  - exact (sem_obs _ _ P12 (OHalt b)).
  - exact (sem_obs _ _ P21 (OHalt b)).
  - exact (sem_obs _ _ P12 OErr).
  - exact (sem_obs _ _ P21 OErr).
Qed.

(* ---------- Completeness ---------- *)

(* [ctx_equiv_ciu] and [ciu] are in CIU.v. *)

(* (M, M) ∈ C by [fundamental]. A typed test (K, K') then gives O_k(K[M], K'[M]), and
   CIU at the right-hand store turns K'[M] into K'[M']. *)
Theorem completeness Γ M M' B :
  Γ ⊢FPL M ≅ M' : B -> sem_c Γ M M' B.
Proof.
  intros Heq. pose proof Heq as (HtM & HtM' & _).
  pose proof (proj2 fundamental _ _ _ HtM) as (_ & _ & HF).
  pose proof (ctx_equiv_ciu _ _ _ _ Heq) as Hciu.
  split; [exact HtM |]. split; [exact HtM' |].
  intros ρ Hρ k w Hw γ γ' HG.
  destruct (HF ρ Hρ k w Hw γ γ' HG) as (HL & _ & H).
  split; [exact HL |]. split; [exact (close_typedR _ _ _ _ _ _ _ _ HtM' HG) |].
  intros j w' Hf Hw' K K' HK HK' HKK o Ho.
  pose proof (H j w' Hf Hw' K K' HK HK' HKK o Ho) as Hr.
  apply (proj1 (Hciu (wR w') (σR ρ) (τR ρ) γ' K' (G_okR _ _ _ _ _ _ (G_mono _ _ _ _ _ _ _ _ Hρ Hf HG)) HK' o)).
  exact Hr.
Qed.

(* related at every level is exactly ≅ctx *)
Corollary ctx_equiv_iff_rel2 Γ M M' B :
  FPL ∣ [] ∣ Γ ⊢c M : B -> FPL ∣ [] ∣ Γ ⊢c M' : B ->
  (Γ ⊢FPL M ≅ M' : B <-> rel2 Γ M M' B).
Proof.
  intros HM HM'. split.
  - intros H. split; apply completeness; [exact H | apply ctx_equiv_sym, H].
  - apply adequacy; assumption.
Qed.

(* ---------- Identity extension ---------- *)

(* V⟦A⟧ at the identity environment is ≅ctx on values *)
Theorem identity_extension V0 V0' A :
  FPL ∣ [] ∣ [] ⊢v V0 : A -> FPL ∣ [] ∣ [] ⊢v V0' : A ->
  (ctx_equiv_v FPL [] V0 V0' A <-> sem_v [] V0 V0' A /\ sem_v [] V0' V0 A).
Proof.
Admitted.

(* ---------- Candidate A: constant Prop-level relations ---------- *)

Definition crel (R : vl -> vl -> Prop) : URel := fun _ _ => R.

Lemma crel_mono R : umono (crel R).
Proof. intros k j w w' v v' _ H. exact H. Qed.

(* ---------- The model M* ---------- *)

(* PL equality in M* *)
Definition Mstar_eq (Γ : list vty) (B : cty) (M N : cm) : Prop :=
  map trV Γ ⊢FPL WG Γ B (trc M) ≅ WG Γ B (trc N) : trC B.

(* the crux: PL-provable equations relate the wrapped translations *)
Theorem wrapped_related Γ B M N :
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  Γ ⊢PLc M : B -> Γ ⊢PLc N : B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B M N ->
  rel2 (map trV Γ) (WG Γ B (trc M)) (WG Γ B (trc N)) (trC B).
Proof.
Admitted.

(* soundness of PL in M*: the parent project's [wrapped_transfer] *)
Theorem Mstar_soundness Γ B M N :
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  Γ ⊢PLc M : B -> Γ ⊢PLc N : B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B M N ->
  Mstar_eq Γ B M N.
Proof.
  intros HΓ HB HM HN Hd. unfold Mstar_eq.
  apply adequacy; [apply trW_typed, HM | apply trW_typed, HN |].
  exact (wrapped_related Γ B M N HΓ HB HM HN Hd).
Qed.
