(* Semantic renaming and substitution for the logical relation.

     V_T_ren:  V⟦A[ξ]⟧ρ ⟺ V⟦A⟧ρ'   when ρ'(n) = ρ(ξ n)                    (env_ren)
     V_T_sub:  V⟦A[ξ]⟧ρ ⟺ V⟦A⟧ρ'   when ρ'(n) interprets ξ n under ρ       (env_sub)

   Only the type index changes; the related terms are the same on both sides. Renaming
   comes first because lifting env_sub under a ∀ needs weakening at the types ξ n, which
   are not structurally smaller. [env_sub_instV]/[env_sub_instC] are the instances used
   by type application: B̲[A/X] at ρ is B̲ at (ρ, X ↦ (A[σL ρ], A[σR ρ], V⟦A⟧ρ)). *)

From Stdlib Require Import List PeanoNat Lia Setoid.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Typing OpSem.
From Revive.FreshParam.ClaudeTT Require Export LogRel.
Import ListNotations.

(* ---------- Congruence of the closures ---------- *)

Lemma perp_impl R R' k (w : World k) K K' :
  (forall k (w : World k) M M', R' k w M M' -> R k w M M') -> perp R k w K K' -> perp R' k w K K'.
Proof. intros HRR HK j w' Hf Hw T T' HT. apply HK; auto. Qed.

Lemma tt_impl BL BR R R' :
  (forall k (w : World k) M M', R k w M M' <-> R' k w M M') ->
  forall k (w : World k) M M', tt BL BR R k w M M' -> tt BL BR R' k w M M'.
Proof.
  intros HRR k w M M' (HL & HR & H). split; [exact HL |]. split; [exact HR |].
  intros j w' Hf Hw K K' HK HK' HKK. apply (H j w' Hf Hw K K' HK HK').
  eapply perp_impl; [| exact HKK]. intros; apply HRR; assumption.
Qed.

Lemma conj3_iff (P Q X Y : Prop) : (X <-> Y) -> (P /\ Q /\ X <-> P /\ Q /\ Y).
Proof. tauto. Qed.

Ltac iffIH IH Hr := first [apply IH; exact Hr | symmetry; apply IH; exact Hr].

(* ---------- Renaming ---------- *)

Definition env_ren (ξv ξc : nat -> nat) (ρ ρ' : env) : Prop :=
  (forall n, ρV ρ' n = ρV ρ (ξv n)) /\ (forall n, ρC ρ' n = ρC ρ (ξc n)).

Lemma sLv_ren ξv ξc ρ ρ' : env_ren ξv ξc ρ ρ' -> forall A, sLv ρ (ren_vty ξv ξc A) = sLv ρ' A.
Proof.
  intros [HV HC] A. unfold sLv. rewrite renSubst_vty.
  apply ext_vty; intros n; unfold funcomp, σL, τL; rewrite ?HV, ?HC; reflexivity.
Qed.
Lemma sRv_ren ξv ξc ρ ρ' : env_ren ξv ξc ρ ρ' -> forall A, sRv ρ (ren_vty ξv ξc A) = sRv ρ' A.
Proof.
  intros [HV HC] A. unfold sRv. rewrite renSubst_vty.
  apply ext_vty; intros n; unfold funcomp, σR, τR; rewrite ?HV, ?HC; reflexivity.
Qed.
Lemma sLc_ren ξv ξc ρ ρ' : env_ren ξv ξc ρ ρ' -> forall B, sLc ρ (ren_cty ξv ξc B) = sLc ρ' B.
Proof.
  intros [HV HC] B. unfold sLc. rewrite renSubst_cty.
  apply ext_cty; intros n; unfold funcomp, σL, τL; rewrite ?HV, ?HC; reflexivity.
Qed.
Lemma sRc_ren ξv ξc ρ ρ' : env_ren ξv ξc ρ ρ' -> forall B, sRc ρ (ren_cty ξv ξc B) = sRc ρ' B.
Proof.
  intros [HV HC] B. unfold sRc. rewrite renSubst_cty.
  apply ext_cty; intros n; unfold funcomp, σR, τR; rewrite ?HV, ?HC; reflexivity.
Qed.

Lemma env_ren_upV ξv ξc ρ ρ' A A' R :
  env_ren ξv ξc ρ ρ' ->
  env_ren (upRen_vty_vty ξv) (upRen_vty_cty ξc) (extV ρ A A' R) (extV ρ' A A' R).
Proof. intros [HV HC]. split; [intros [| n] | intros n]; cbn; auto. Qed.

Lemma env_ren_upC ξv ξc ρ ρ' B B' R :
  env_ren ξv ξc ρ ρ' ->
  env_ren (upRen_cty_vty ξv) (upRen_cty_cty ξc) (extC ρ B B' R) (extC ρ' B B' R).
Proof. intros [HV HC]. split; [intros n | intros [| n]]; cbn; auto. Qed.

Lemma env_ren_shiftV ρ A A' R : env_ren shift id (extV ρ A A' R) ρ.
Proof. split; intros n; reflexivity. Qed.

Lemma env_ren_shiftC ρ B B' R : env_ren id shift (extC ρ B B' R) ρ.
Proof. split; intros n; reflexivity. Qed.

Ltac prep_typing lv rv Hr X :=
  pose proof (lv _ _ _ _ Hr X) as EL; pose proof (rv _ _ _ _ Hr X) as ER;
  cbn [V T ren_vty ren_cty subst_vty subst_cty] in EL, ER |- *;
  rewrite EL, ER; apply conj3_iff.

Lemma V_T_ren :
  (forall A ξv ξc ρ ρ', env_ren ξv ξc ρ ρ' ->
     forall k (w : World k) v v', V (ren_vty ξv ξc A) ρ k w v v' <-> V A ρ' k w v v') /\
  (forall B ξv ξc ρ ρ', env_ren ξv ξc ρ ρ' ->
     forall k (w : World k) M M', T (ren_cty ξv ξc B) ρ k w M M' <-> T B ρ' k w M M').
Proof.
  apply vty_cty_ind.
  - intros n ξv ξc ρ ρ' Hr k w v v'. prep_typing sLv_ren sRv_ren Hr (var_vty n).
    rewrite (proj1 Hr n). reflexivity.
  - intros ξv ξc ρ ρ' Hr k w v v'. prep_typing sLv_ren sRv_ren Hr TBool. reflexivity.
  - intros A1 IH1 A2 IH2 ξv ξc ρ ρ' Hr k w v v'. prep_typing sLv_ren sRv_ren Hr (TProd A1 A2).
    split; intros (v1 & v2 & v1' & v2' & E & E' & H1 & H2); exists v1, v2, v1', v2';
      refine (conj E (conj E' (conj _ _))); first [eapply IH1 | eapply IH2]; eauto.
  - intros B IH ξv ξc ρ ρ' Hr k w v v'. prep_typing sLv_ren sRv_ren Hr (TU B).
    rewrite (sLc_ren _ _ _ _ Hr B), (sRc_ren _ _ _ _ Hr B).
    split; intros (M & M' & E & E' & H); exists M, M'; refine (conj E (conj E' _));
      (eapply tt_impl; [| exact H]); intros; iffIH IH Hr.
  - intros A IH ξv ξc ρ ρ' Hr k w v v'. prep_typing sLv_ren sRv_ren Hr (TCase A).
    split; intros (c & d & R & E & E' & Hin & Ha); exists c, d, R;
      refine (conj E (conj E' (conj Hin _))); intros j Hj u x x';
      (etransitivity; [exact (Ha j Hj u x x') |]); iffIH IH Hr.
  - intros ξv ξc ρ ρ' Hr k w v v'. prep_typing sLv_ren sRv_ren Hr TOSum. reflexivity.
  - intros n ξv ξc ρ ρ' Hr k w M M'. prep_typing sLc_ren sRc_ren Hr (var_cty n).
    rewrite (proj2 Hr n). reflexivity.
  - intros ξv ξc ρ ρ' Hr k w M M'. prep_typing sLc_ren sRc_ren Hr TObs. reflexivity.
  - intros A IHA B IHB ξv ξc ρ ρ' Hr k w M M'. prep_typing sLc_ren sRc_ren Hr (TArr A B).
    rewrite (sLc_ren _ _ _ _ Hr B), (sRc_ren _ _ _ _ Hr B).
    split; intros (A0 & A0' & N & N' & E & E' & H); exists A0, A0', N, N';
      refine (conj E (conj E' _)); intros j w' Hf Hw' v0 v0' Hv;
      pose proof (H j w' Hf Hw' v0 v0') as H';
      (eapply tt_impl; [| apply H'; first [apply (proj1 (IHA _ _ _ _ Hr _ _ _ _)) | apply (proj2 (IHA _ _ _ _ Hr _ _ _ _))]; exact Hv]);
      intros; iffIH IHB Hr.
  - intros B IH ξv ξc ρ ρ' Hr k w M M'. prep_typing sLc_ren sRc_ren Hr (TAllV B).
    split; intros (N & N' & E & E' & H); exists N, N'; refine (conj E (conj E' _));
      intros A0 A0' R HR; pose proof (env_ren_upV _ _ _ _ A0 A0' R Hr) as Hr';
      specialize (H A0 A0' R HR);
      rewrite ?(sLc_ren _ _ _ _ Hr' B), ?(sRc_ren _ _ _ _ Hr' B) in H;
      rewrite ?(sLc_ren _ _ _ _ Hr' B), ?(sRc_ren _ _ _ _ Hr' B);
      (eapply tt_impl; [| exact H]); intros; iffIH IH Hr'.
  - intros B IH ξv ξc ρ ρ' Hr k w M M'. prep_typing sLc_ren sRc_ren Hr (TAllC B).
    split; intros (N & N' & E & E' & H); exists N, N'; refine (conj E (conj E' _));
      intros B0 B0' R HR; pose proof (env_ren_upC _ _ _ _ B0 B0' R Hr) as Hr';
      specialize (H B0 B0' R HR);
      rewrite ?(sLc_ren _ _ _ _ Hr' B), ?(sRc_ren _ _ _ _ Hr' B) in H;
      rewrite ?(sLc_ren _ _ _ _ Hr' B), ?(sRc_ren _ _ _ _ Hr' B);
      (eapply tt_impl; [| exact H]); intros; iffIH IH Hr'.
Qed.

(* ---------- Substitution ---------- *)

Definition env_sub (ξv : nat -> vty) (ξc : nat -> cty) (ρ ρ' : env) : Prop :=
  (forall n, σL ρ' n = sLv ρ (ξv n) /\ σR ρ' n = sRv ρ (ξv n) /\
     forall k (w : World k) v v', V (var_vty n) ρ' k w v v' <-> V (ξv n) ρ k w v v') /\
  (forall n, τL ρ' n = sLc ρ (ξc n) /\ τR ρ' n = sRc ρ (ξc n) /\
     forall k (w : World k) M M', T (var_cty n) ρ' k w M M' <-> T (ξc n) ρ k w M M').

Lemma sLv_sub ξv ξc ρ ρ' : env_sub ξv ξc ρ ρ' -> forall A, sLv ρ (subst_vty ξv ξc A) = sLv ρ' A.
Proof.
  intros [HV HC] A. unfold sLv. rewrite substSubst_vty.
  apply ext_vty; intros n; unfold funcomp.
  - exact (eq_sym (proj1 (HV n))).
  - exact (eq_sym (proj1 (HC n))).
Qed.
Lemma sRv_sub ξv ξc ρ ρ' : env_sub ξv ξc ρ ρ' -> forall A, sRv ρ (subst_vty ξv ξc A) = sRv ρ' A.
Proof.
  intros [HV HC] A. unfold sRv. rewrite substSubst_vty.
  apply ext_vty; intros n; unfold funcomp.
  - exact (eq_sym (proj1 (proj2 (HV n)))).
  - exact (eq_sym (proj1 (proj2 (HC n)))).
Qed.
Lemma sLc_sub ξv ξc ρ ρ' : env_sub ξv ξc ρ ρ' -> forall B, sLc ρ (subst_cty ξv ξc B) = sLc ρ' B.
Proof.
  intros [HV HC] B. unfold sLc. rewrite substSubst_cty.
  apply ext_cty; intros n; unfold funcomp.
  - exact (eq_sym (proj1 (HV n))).
  - exact (eq_sym (proj1 (HC n))).
Qed.
Lemma sRc_sub ξv ξc ρ ρ' : env_sub ξv ξc ρ ρ' -> forall B, sRc ρ (subst_cty ξv ξc B) = sRc ρ' B.
Proof.
  intros [HV HC] B. unfold sRc. rewrite substSubst_cty.
  apply ext_cty; intros n; unfold funcomp.
  - exact (eq_sym (proj1 (proj2 (HV n)))).
  - exact (eq_sym (proj1 (proj2 (HC n)))).
Qed.

Lemma env_sub_upV ξv ξc ρ ρ' A A' R :
  env_sub ξv ξc ρ ρ' ->
  env_sub (up_vty_vty ξv) (up_vty_cty ξc) (extV ρ A A' R) (extV ρ' A A' R).
Proof.
  intros [HV HC]. pose proof (env_ren_shiftV ρ A A' R) as Hs. split.
  - intros [| n].
    + split; [reflexivity |]. split; [reflexivity |]. intros; reflexivity.
    + destruct (HV n) as (EL & ER & H).
      change (σL ρ' n = sLv (extV ρ A A' R) (ren_vty shift id (ξv n)) /\
              σR ρ' n = sRv (extV ρ A A' R) (ren_vty shift id (ξv n)) /\
              forall k (w : World k) v v', V (var_vty n) ρ' k w v v' <->
                V (ren_vty shift id (ξv n)) (extV ρ A A' R) k w v v').
      rewrite (sLv_ren _ _ _ _ Hs), (sRv_ren _ _ _ _ Hs).
      split; [exact EL |]. split; [exact ER |].
      intros k w v v'. rewrite H. symmetry. apply (proj1 V_T_ren _ _ _ _ _ Hs).
  - intros n. destruct (HC n) as (EL & ER & H).
    change (τL ρ' n = sLc (extV ρ A A' R) (ren_cty shift id (ξc n)) /\
            τR ρ' n = sRc (extV ρ A A' R) (ren_cty shift id (ξc n)) /\
            forall k (w : World k) M M', T (var_cty n) ρ' k w M M' <->
              T (ren_cty shift id (ξc n)) (extV ρ A A' R) k w M M').
    rewrite (sLc_ren _ _ _ _ Hs), (sRc_ren _ _ _ _ Hs).
    split; [exact EL |]. split; [exact ER |].
    intros k w M M'. rewrite H. symmetry. apply (proj2 V_T_ren _ _ _ _ _ Hs).
Qed.

Lemma env_sub_upC ξv ξc ρ ρ' B B' R :
  env_sub ξv ξc ρ ρ' ->
  env_sub (up_cty_vty ξv) (up_cty_cty ξc) (extC ρ B B' R) (extC ρ' B B' R).
Proof.
  intros [HV HC]. pose proof (env_ren_shiftC ρ B B' R) as Hs. split.
  - intros n. destruct (HV n) as (EL & ER & H).
    change (σL ρ' n = sLv (extC ρ B B' R) (ren_vty id shift (ξv n)) /\
            σR ρ' n = sRv (extC ρ B B' R) (ren_vty id shift (ξv n)) /\
            forall k (w : World k) v v', V (var_vty n) ρ' k w v v' <->
              V (ren_vty id shift (ξv n)) (extC ρ B B' R) k w v v').
    rewrite (sLv_ren _ _ _ _ Hs), (sRv_ren _ _ _ _ Hs).
    split; [exact EL |]. split; [exact ER |].
    intros k w v v'. rewrite H. symmetry. apply (proj1 V_T_ren _ _ _ _ _ Hs).
  - intros [| n].
    + split; [reflexivity |]. split; [reflexivity |]. intros; reflexivity.
    + destruct (HC n) as (EL & ER & H).
      change (τL ρ' n = sLc (extC ρ B B' R) (ren_cty id shift (ξc n)) /\
              τR ρ' n = sRc (extC ρ B B' R) (ren_cty id shift (ξc n)) /\
              forall k (w : World k) M M', T (var_cty n) ρ' k w M M' <->
                T (ren_cty id shift (ξc n)) (extC ρ B B' R) k w M M').
      rewrite (sLc_ren _ _ _ _ Hs), (sRc_ren _ _ _ _ Hs).
      split; [exact EL |]. split; [exact ER |].
      intros k w M M'. rewrite H. symmetry. apply (proj2 V_T_ren _ _ _ _ _ Hs).
Qed.

Lemma V_T_sub :
  (forall A ξv ξc ρ ρ', env_sub ξv ξc ρ ρ' ->
     forall k (w : World k) v v', V (subst_vty ξv ξc A) ρ k w v v' <-> V A ρ' k w v v') /\
  (forall B ξv ξc ρ ρ', env_sub ξv ξc ρ ρ' ->
     forall k (w : World k) M M', T (subst_cty ξv ξc B) ρ k w M M' <-> T B ρ' k w M M').
Proof.
  apply vty_cty_ind.
  - intros n ξv ξc ρ ρ' Hr k w v v'. cbn [subst_vty]. symmetry. apply (proj1 Hr n).
  - intros ξv ξc ρ ρ' Hr k w v v'. prep_typing sLv_sub sRv_sub Hr TBool. reflexivity.
  - intros A1 IH1 A2 IH2 ξv ξc ρ ρ' Hr k w v v'. prep_typing sLv_sub sRv_sub Hr (TProd A1 A2).
    split; intros (v1 & v2 & v1' & v2' & E & E' & H1 & H2); exists v1, v2, v1', v2';
      refine (conj E (conj E' (conj _ _))); first [eapply IH1 | eapply IH2]; eauto.
  - intros B IH ξv ξc ρ ρ' Hr k w v v'. prep_typing sLv_sub sRv_sub Hr (TU B).
    rewrite (sLc_sub _ _ _ _ Hr B), (sRc_sub _ _ _ _ Hr B).
    split; intros (M & M' & E & E' & H); exists M, M'; refine (conj E (conj E' _));
      (eapply tt_impl; [| exact H]); intros; iffIH IH Hr.
  - intros A IH ξv ξc ρ ρ' Hr k w v v'. prep_typing sLv_sub sRv_sub Hr (TCase A).
    split; intros (c & d & R & E & E' & Hin & Ha); exists c, d, R;
      refine (conj E (conj E' (conj Hin _))); intros j Hj u x x';
      (etransitivity; [exact (Ha j Hj u x x') |]); iffIH IH Hr.
  - intros ξv ξc ρ ρ' Hr k w v v'. prep_typing sLv_sub sRv_sub Hr TOSum. reflexivity.
  - intros n ξv ξc ρ ρ' Hr k w M M'. cbn [subst_cty]. symmetry. apply (proj2 Hr n).
  - intros ξv ξc ρ ρ' Hr k w M M'. prep_typing sLc_sub sRc_sub Hr TObs. reflexivity.
  - intros A IHA B IHB ξv ξc ρ ρ' Hr k w M M'. prep_typing sLc_sub sRc_sub Hr (TArr A B).
    rewrite (sLc_sub _ _ _ _ Hr B), (sRc_sub _ _ _ _ Hr B).
    split; intros (A0 & A0' & N & N' & E & E' & H); exists A0, A0', N, N';
      refine (conj E (conj E' _)); intros j w' Hf Hw' v0 v0' Hv;
      pose proof (H j w' Hf Hw' v0 v0') as H';
      (eapply tt_impl; [| apply H'; first [apply (proj1 (IHA _ _ _ _ Hr _ _ _ _)) | apply (proj2 (IHA _ _ _ _ Hr _ _ _ _))]; exact Hv]);
      intros; iffIH IHB Hr.
  - intros B IH ξv ξc ρ ρ' Hr k w M M'. prep_typing sLc_sub sRc_sub Hr (TAllV B).
    split; intros (N & N' & E & E' & H); exists N, N'; refine (conj E (conj E' _));
      intros A0 A0' R HR; pose proof (env_sub_upV _ _ _ _ A0 A0' R Hr) as Hr';
      specialize (H A0 A0' R HR);
      rewrite ?(sLc_sub _ _ _ _ Hr' B), ?(sRc_sub _ _ _ _ Hr' B) in H;
      rewrite ?(sLc_sub _ _ _ _ Hr' B), ?(sRc_sub _ _ _ _ Hr' B);
      (eapply tt_impl; [| exact H]); intros; iffIH IH Hr'.
  - intros B IH ξv ξc ρ ρ' Hr k w M M'. prep_typing sLc_sub sRc_sub Hr (TAllC B).
    split; intros (N & N' & E & E' & H); exists N, N'; refine (conj E (conj E' _));
      intros B0 B0' R HR; pose proof (env_sub_upC _ _ _ _ B0 B0' R Hr) as Hr';
      specialize (H B0 B0' R HR);
      rewrite ?(sLc_sub _ _ _ _ Hr' B), ?(sRc_sub _ _ _ _ Hr' B) in H;
      rewrite ?(sLc_sub _ _ _ _ Hr' B), ?(sRc_sub _ _ _ _ Hr' B);
      (eapply tt_impl; [| exact H]); intros; iffIH IH Hr'.
Qed.

(* ---------- The instances used by type application ---------- *)

Lemma env_sub_instV ρ A :
  env_sub (scons A var_vty) var_cty ρ (extV ρ (sLv ρ A) (sRv ρ A) (V A ρ)).
Proof.
  split.
  - intros [| n].
    + split; [reflexivity |]. split; [reflexivity |].
      intros k w v v'. split; [intros (_ & _ & H); exact H |].
      intros H. destruct (V_typed _ _ _ _ _ _ H) as [HL HR]. exact (conj HL (conj HR H)).
    + split; [reflexivity |]. split; [reflexivity |]. intros; reflexivity.
  - intros n. split; [reflexivity |]. split; [reflexivity |]. intros; reflexivity.
Qed.

Lemma env_sub_instC ρ B :
  env_sub var_vty (scons B var_cty) ρ (extC ρ (sLc ρ B) (sRc ρ B) (T B ρ)).
Proof.
  split.
  - intros n. split; [reflexivity |]. split; [reflexivity |]. intros; reflexivity.
  - intros [| n].
    + split; [reflexivity |]. split; [reflexivity |].
      intros k w M M'. split; [intros (_ & _ & H); exact H |].
      intros H. destruct (T_typed _ _ _ _ _ _ H) as [HL HR]. exact (conj HL (conj HR H)).
    + split; [reflexivity |]. split; [reflexivity |]. intros; reflexivity.
Qed.
