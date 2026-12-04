(* Structural substitution for the current translation. Adapted from the
   frozen TrSubst.v, replacing its binary-logic dependency by Translate. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export Translate.
From Revive.FreshParam Require Import Derived.
Import ListNotations.

Scheme vl_ind' := Induction for vl Sort Prop
  with cm_ind' := Induction for cm Sort Prop.
Combined Scheme vl_cm_ind from vl_ind', cm_ind'.

Local Arguments exTy : simpl nomatch.
Local Arguments FTy : simpl nomatch.

Lemma ret_ren ξv ξc ξx A V : ren_cm ξv ξc ξx (ret A V) = ret (ren_vty ξv ξc A) (ren_vl ξv ξc ξx V).
Proof.
  unfold ret. cbn. f_equal. f_equal.
  - do 2 f_equal. rewrite !renRen_vty. apply extRen_vty; reflexivity.
  - f_equal. rewrite !renRen_vl. apply extRen_vl; reflexivity.
Qed.

Lemma ret_subst τv τc σ A V : subst_cm τv τc σ (ret A V) = ret (subst_vty τv τc A) (subst_vl τv τc σ V).
Proof. unfold ret. asimpl. reflexivity. Qed.

(* the ∃ cases, given the induction hypotheses *)
Lemma trt_ren_pack A A' V :
  (forall ξv ξc ξx, trv (ren_vl ξv ξc ξx V) = ren_vl ξv ξc ξx (trv V)) ->
  forall ξv ξc ξx, trv (ren_vl ξv ξc ξx (VPack A A' V)) = ren_vl ξv ξc ξx (trv (VPack A A' V)).
Proof.
  intros IH ξv ξc ξx. cbn [trv ren_vl ren_cm ren_vty]. rewrite IH, !(proj1 tr_ren).
  rewrite exTy_ren by reflexivity. rewrite ret_ren, ren_einst. unfold_ups. do 4 f_equal.
  rewrite !renRen_vl. apply extRen_vl; reflexivity.
Qed.

Lemma trt_ren_unpack A B V M :
  (forall ξv ξc ξx, trv (ren_vl ξv ξc ξx V) = ren_vl ξv ξc ξx (trv V)) ->
  (forall ξv ξc ξx, trc (ren_cm ξv ξc ξx M) = ren_cm ξv ξc ξx (trc M)) ->
  forall ξv ξc ξx, trc (ren_cm ξv ξc ξx (Unpack A B V M)) = ren_cm ξv ξc ξx (trc (Unpack A B V M)).
Proof.
  intros IHV IHM ξv ξc ξx. cbn [trc ren_cm ren_vl ren_vty]. rewrite IHV, IHM, (proj1 tr_ren), (proj2 tr_ren).
  rewrite exTy_ren by reflexivity. f_equal. unfold bind. asimpl. reflexivity.
Qed.

Lemma trt_ren :
  (forall V ξv ξc ξx, trv (ren_vl ξv ξc ξx V) = ren_vl ξv ξc ξx (trv V)) /\
  (forall M ξv ξc ξx, trc (ren_cm ξv ξc ξx M) = ren_cm ξv ξc ξx (trc M)).
Proof.
  apply vl_cm_ind; intros;
    try solve [apply trt_ren_pack; assumption | apply trt_ren_unpack; assumption];
    cbn [trv trc ren_vl ren_cm]; rewrite ?(proj1 tr_ren), ?(proj2 tr_ren);
    rewrite ?H, ?H0, ?H1, ?H2; try reflexivity.
  - (* TLamV *) cbn [ren_cm ren_vty]. f_equal. f_equal. rewrite !renRen_cm. apply extRen_cm; reflexivity.
  - (* TAppV *) cbn [ren_cm ren_vl ren_vty]. f_equal. f_equal. f_equal. rewrite !renRen_cm. apply extRen_cm; reflexivity.
Qed.

(* binding a term variable does not touch type variables *)
Lemma svty_upvl τv τc X : subst_vty (up_vl_vty τv) (up_vl_cty τc) X = subst_vty τv τc X.
Proof. apply ext_vty; intros n; unfold up_vl_vty, up_vl_cty, funcomp; [apply rinstId'_vty | apply rinstId'_cty]. Qed.
Lemma scty_upvl τv τc X : subst_cty (up_vl_vty τv) (up_vl_cty τc) X = subst_cty τv τc X.
Proof. apply ext_cty; intros n; unfold up_vl_vty, up_vl_cty, funcomp; [apply rinstId'_vty | apply rinstId'_cty]. Qed.
Lemma svty_upvl_up τv τc X :
  subst_vty (up_vty_vty (up_vl_vty τv)) (up_vty_cty (up_vl_cty τc)) X = subst_vty (up_vty_vty τv) (up_vty_cty τc) X.
Proof.
  apply ext_vty; [intros [|n] | intros n]; unfold up_vty_vty, up_vty_cty, up_vl_vty, up_vl_cty, funcomp; cbn;
    rewrite ?rinstId'_vty, ?rinstId'_cty; reflexivity.
Qed.

Lemma tr_up τv τc X :
  trV (subst_vty (up_vty_vty τv) (up_vty_cty τc) X) =
  subst_vty (up_vty_vty (funcomp trV τv)) (up_vty_cty (funcomp trC τc)) (trV X).
Proof.
  rewrite (proj1 tr_subst). apply ext_vty.
  - intros [|n]; unfold up_vty_vty, funcomp; cbn; [reflexivity | apply (proj1 tr_ren)].
  - intros n. unfold up_vty_cty, funcomp. apply (proj2 tr_ren).
Qed.

Lemma trt_subst_pack A A' V :
  (forall τv τc σ, trv (subst_vl τv τc σ V) = subst_vl (funcomp trV τv) (funcomp trC τc) (funcomp trv σ) (trv V)) ->
  forall τv τc σ, trv (subst_vl τv τc σ (VPack A A' V)) =
    subst_vl (funcomp trV τv) (funcomp trC τc) (funcomp trv σ) (trv (VPack A A' V)).
Proof.
  intros IH τv τc σ. cbn [trv subst_vl subst_cm subst_vty]. rewrite IH, tr_up, (proj1 tr_subst).
  rewrite exTy_subst by reflexivity. rewrite ret_subst, subst_einst, svty_upvl, svty_upvl_up.
  do 4 f_equal. timeout 60 (asimpl; reflexivity).
Qed.

Lemma trt_subst_unpack A B V M :
  (forall τv τc σ, trv (subst_vl τv τc σ V) = subst_vl (funcomp trV τv) (funcomp trC τc) (funcomp trv σ) (trv V)) ->
  (forall τv τc σ, trc (subst_cm τv τc σ M) = subst_cm (funcomp trV τv) (funcomp trC τc) (funcomp trv σ) (trc M)) ->
  forall τv τc σ, trc (subst_cm τv τc σ (Unpack A B V M)) =
    subst_cm (funcomp trV τv) (funcomp trC τc) (funcomp trv σ) (trc (Unpack A B V M)).
Proof.
  intros IHV IHM τv τc σ. cbn [trc subst_cm subst_vl subst_vty]. rewrite IHV, IHM, tr_up, (proj2 tr_subst).
  rewrite exTy_subst by reflexivity. f_equal. f_equal. unfold bind. cbn [subst_cm subst_vl subst_vty subst_cty].
  rewrite ?svty_upvl, ?scty_upvl.
  f_equal; f_equal; try reflexivity.
  - timeout 60 (asimpl; reflexivity).
  - do 2 f_equal. rewrite substRen_cm, renSubst_cm. apply ext_cm.
    + intros n. unfold funcomp, up_vl_vty, up_vty_vty. cbn. rewrite ?rinstId'_vty.
      destruct n; cbn; [reflexivity |]. unfold funcomp. rewrite ?rinstId'_vty, ?(proj1 tr_ren). reflexivity.
    + intros n. unfold funcomp, up_vl_cty, up_vty_cty. cbn. unfold funcomp. rewrite ?rinstId'_cty, ?(proj2 tr_ren). reflexivity.
    + intros [|n]; [reflexivity |]. unfold funcomp, up_vl_vl, up_vty_vl. cbn.
      unfold funcomp. rewrite ?(proj1 trt_ren), ?renRen_vl. apply extRen_vl; reflexivity.
Qed.

Ltac trpw := intros [|?]; cbn; unfold funcomp, up_vl_vty, up_vl_cty, up_vl_vl, up_vty_vty, up_vty_cty, up_vty_vl,
  up_cty_vty, up_cty_cty, up_cty_vl, var_zero, shift; cbn;
  rewrite ?(proj1 tr_ren), ?(proj2 tr_ren), ?(proj1 trt_ren); try reflexivity;
  unfold funcomp; rewrite ?(proj1 tr_ren), ?(proj2 tr_ren), ?(proj1 trt_ren); try reflexivity;
  rewrite ?renRen_vl, ?renRen_vty, ?renRen_cty; rewrite ?rinstInst'_vl, ?rinstInst'_vty, ?rinstInst'_cty;
  repeat rewrite substSubst_vl; repeat rewrite substSubst_vty; repeat rewrite substSubst_cty;
  try (first [ apply ext_vl | apply ext_vty | apply ext_cty ]; intros ?; cbn; unfold funcomp; reflexivity).

Lemma trt_subst :
  (forall V τv τc σ, trv (subst_vl τv τc σ V) = subst_vl (funcomp trV τv) (funcomp trC τc) (funcomp trv σ) (trv V)) /\
  (forall M τv τc σ, trc (subst_cm τv τc σ M) = subst_cm (funcomp trV τv) (funcomp trC τc) (funcomp trv σ) (trc M)).
Proof.
  apply vl_cm_ind; intros;
    try solve [apply trt_subst_pack; assumption | apply trt_subst_unpack; assumption];
    cbn [trv trc subst_vl subst_cm]; rewrite ?(proj1 tr_subst), ?(proj2 tr_subst);
    rewrite ?H, ?H0, ?H1, ?H2; try reflexivity.
  all: repeat (lazymatch goal with
               | |- subst_cm _ _ _ _ = _ => fail | |- ren_cm _ _ _ _ = _ => fail
               | |- subst_vty _ _ _ = _ => fail | |- @eq vl _ _ => fail
               | _ => f_equal end).
  all: try reflexivity.
  all: rewrite ?rinstInst'_cm; repeat rewrite substSubst_cm; repeat rewrite renSubst_cm;
       first [apply ext_cm | apply ext_vty]; trpw.
  all: try (symmetry; first [apply idSubst_vty | apply idSubst_cty | apply idSubst_vl]; intros; reflexivity).
  all: f_equal; match goal with n : nat |- _ => destruct n end; cbn; rewrite ?(proj1 trt_ren); reflexivity.
Qed.

Lemma tr_vsub1 M v : trc (vsubst1 M v) = vsubst1 (trc M) (trv v).
Proof. unfold vsubst1. rewrite (proj2 trt_subst). apply ext_cm; intros [|n]; reflexivity. Qed.
Lemma tr_vsub2 M v w : trc (vsubst2 M v w) = vsubst2 (trc M) (trv v) (trv w).
Proof. unfold vsubst2. rewrite (proj2 trt_subst). apply ext_cm; try (intros n; reflexivity). intros [|[|n]]; reflexivity. Qed.
Lemma tr_tsubV M A : trc (tsubstV M A) = tsubstV (trc M) (trV A).
Proof. unfold tsubstV. rewrite (proj2 trt_subst). apply ext_cm; intros [|n]; reflexivity. Qed.
Lemma tr_tsubC M B : trc (tsubstC M B) = tsubstC (trc M) (trC B).
Proof. unfold tsubstC. rewrite (proj2 trt_subst). apply ext_cm; intros [|n]; reflexivity. Qed.
