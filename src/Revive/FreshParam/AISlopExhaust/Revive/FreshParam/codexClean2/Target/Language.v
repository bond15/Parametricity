(* W is the type shared by the two methods of a key. It may mention
   type variables. Weakening it at both quantifiers makes the same type
   interpretation available to clients with a closed or an open wire. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived Erase.
Import ListNotations.

Definition opt A :=
  TAllC (TArr (TU (TArr (ren_vty id shift A) (var_cty 0)))
              (TArr (TU (var_cty 0)) (var_cty 0))).
Lemma opt_ren X a b : ren_cty a b (opt X) = opt (ren_vty a b X).
Proof. unfold opt;cbn;f_equal;f_equal;f_equal;f_equal;rewrite !renRen_vty;apply extRen_vty;reflexivity. Qed.
Lemma opt_sub X a b : subst_cty a b (opt X) = opt (subst_vty a b X).
Proof. unfold opt;cbn;f_equal;f_equal;f_equal;f_equal;rewrite renSubst_vty,substRen_vty;apply ext_vty;reflexivity. Qed.

Lemma Fsub e f A : subst_cty e f (FTy A) = FTy (subst_vty e f A).
Proof.
  unfold FTy; cbn [subst_cty subst_vty]. f_equal;f_equal;f_equal;f_equal.
  rewrite renSubst_vty,substRen_vty; apply ext_vty; reflexivity.
Qed.
Lemma Fren e f A : ren_cty e f (FTy A) = FTy (ren_vty e f A).
Proof.
  unfold FTy; cbn [ren_cty ren_vty]. f_equal;f_equal;f_equal;f_equal.
  rewrite !renRen_vty; apply extRen_vty; reflexivity.
Qed.

Definition dictionary W A := TProd (TU (TArr A (FTy W))) (TU (TArr W (opt A))).
Definition dynamic W := TU (FTy W).
Definition upV W := ren_vty shift id W.
Definition upC W := ren_vty id shift W.
Definition generator W := TU (TAllV (FTy (dictionary (upV W) (var_vty 0)))).

Fixpoint hV P A := match A with
 | var_vty i => var_vty i | TBool => TBool | TProd a b => TProd (hV P a) (hV P b)
 | TU b => TU (hC P b) | TCase a => dictionary P (hV P a) | TOSum => dynamic P end
with hC P B := match B with
 | var_cty i => var_cty i | TObs => TObs | TArr a b => TArr (hV P a) (hC P b)
 | TAllV b => TAllV (hC (upV P) b) | TAllC b => TAllC (hC (upC P) b) end.
Definition hG P := map (hV P).

Lemma dictionary_ren a b W A : ren_vty a b (dictionary W A) = dictionary (ren_vty a b W) (ren_vty a b A).
Proof. unfold dictionary;cbn [ren_vty ren_cty];now rewrite Fren,opt_ren. Qed.
Lemma dictionary_sub a b W A : subst_vty a b (dictionary W A) = dictionary (subst_vty a b W) (subst_vty a b A).
Proof. unfold dictionary;cbn [subst_vty subst_cty];now rewrite Fsub,opt_sub. Qed.

Lemma upV_ren P a b : upV (ren_vty a b P)=ren_vty (up_ren a) b (upV P).
Proof. unfold upV;rewrite !renRen_vty;apply extRen_vty;reflexivity. Qed.
Lemma upC_ren P a b : upC (ren_vty a b P)=ren_vty a (up_ren b) (upC P).
Proof. unfold upC;rewrite !renRen_vty;apply extRen_vty;reflexivity. Qed.
Lemma upV_sub P a b : upV (subst_vty a b P)=subst_vty (up_vty_vty a) (up_vty_cty b) (upV P).
Proof. unfold upV;rewrite renSubst_vty,substRen_vty;apply ext_vty;reflexivity. Qed.
Lemma upC_sub P a b : upC (subst_vty a b P)=subst_vty (up_cty_vty a) (up_cty_cty b) (upC P).
Proof. unfold upC;rewrite renSubst_vty,substRen_vty;apply ext_vty;reflexivity. Qed.
Lemma dynamic_ren P a b : ren_vty a b (dynamic P)=dynamic (ren_vty a b P).
Proof. unfold dynamic;cbn [ren_vty];rewrite Fren;reflexivity. Qed.
Lemma dynamic_sub P a b : subst_vty a b (dynamic P)=dynamic (subst_vty a b P).
Proof. unfold dynamic;cbn [subst_vty];rewrite Fsub;reflexivity. Qed.

Lemma h_ren :
 (forall A P a b,hV (ren_vty a b P) (ren_vty a b A)=ren_vty a b (hV P A)) /\
 (forall B P a b,hC (ren_vty a b P) (ren_cty a b B)=ren_cty a b (hC P B)).
Proof.
  apply vty_cty_ind;intros;cbn [hV hC ren_cty ren_vty];rewrite ?dictionary_ren,?dynamic_ren,?upV_ren,?upC_ren;
   first [reflexivity|f_equal;eauto].
Qed.

Lemma h_sub :
 (forall A P a b σ τ,
  (forall i, hV (subst_vty σ τ P) (a i)=σ i) ->
  (forall i, hC (subst_vty σ τ P) (b i)=τ i) ->
    hV (subst_vty σ τ P) (subst_vty a b A)=subst_vty σ τ (hV P A)) /\
 (forall B P a b σ τ,
  (forall i, hV (subst_vty σ τ P) (a i)=σ i) ->
  (forall i, hC (subst_vty σ τ P) (b i)=τ i) ->
    hC (subst_vty σ τ P) (subst_cty a b B)=subst_cty σ τ (hC P B)).
Proof.
  apply vty_cty_ind;intros;cbn [hV hC subst_vty subst_cty];rewrite ?dictionary_sub,?dynamic_sub;
     try solve [reflexivity|congruence|f_equal;eauto].
  - f_equal;rewrite upV_sub;eapply H;rewrite <-upV_sub;[intros [|i]|intro i];
    cbn;unfold up_vty_vty,up_vty_cty,funcomp,upV;cbn;rewrite ?(proj1 h_ren),?(proj2 h_ren);congruence.
  - f_equal;rewrite upC_sub;eapply H;rewrite <-upC_sub;[intro i|intros [|i]];
    cbn;unfold up_cty_vty,up_cty_cty,funcomp,upC;cbn;rewrite ?(proj1 h_ren),?(proj2 h_ren);congruence.
Qed.
Lemma dropV P A : subst_vty (scons A var_vty) var_cty (upV P)=P.
Proof. unfold upV; rewrite renSubst_vty;apply idSubst_vty;reflexivity. Qed.
Lemma dropC P B : subst_vty var_vty (scons B var_cty) (upC P)=P.
Proof. unfold upC;rewrite renSubst_vty;apply idSubst_vty;reflexivity. Qed.
Lemma hvi P B A : hC P (vinst B A)=vinst (hC (upV P) B) (hV P A).
Proof. unfold vinst. rewrite <-(dropV P (hV P A)) at 1. apply (proj2 h_sub);
  rewrite dropV;intros [|i];reflexivity. Qed.
Lemma hci P B D : hC P (cinst B D)=cinst (hC (upC P) B) (hC P D).
Proof. unfold cinst. rewrite <-(dropC P (hC P D)) at 1. apply (proj2 h_sub);
  rewrite dropC;intros [|i];reflexivity. Qed.
Lemma hgV P G : hG (upV P) (shiftV G)=shiftV (hG P G).
Proof. unfold hG,shiftV,upV;rewrite !map_map;apply map_ext;intros;apply h_ren. Qed.
Lemma hgC P G : hG (upC P) (shiftC G)=shiftC (hG P G).
Proof. unfold hG,shiftC,upC;rewrite !map_map;apply map_ext;intros;apply h_ren. Qed.
Lemma hpure :
  (forall A P,plV A=true -> hV P A=A) /\ (forall B P,plC B=true -> hC P B=B).
Proof. apply vty_cty_ind;intros;cbn in *;try discriminate;rewrite ?Bool.andb_true_iff in *;f_equal;firstorder. Qed.
Lemma hGpure P G : Forall (fun A=>plV A=true) G -> hG P G=G.
Proof. induction 1;cbn;[reflexivity|f_equal;auto;apply hpure;assumption]. Qed.

Lemma generator_inst W A : vinst (FTy (dictionary (upV W) (var_vty 0))) A = FTy (dictionary W A).
Proof. unfold vinst;rewrite Fsub,dictionary_sub,dropV;reflexivity. Qed.
