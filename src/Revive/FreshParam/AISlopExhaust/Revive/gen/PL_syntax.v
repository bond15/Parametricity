Require Import Revive.gen.core Revive.gen.unscoped.

Require Import Setoid Morphisms Relation_Definitions.


Module Core.

Inductive vty : Type :=
  | var_vty : nat -> vty
  | TZero : vty
  | TBool : vty
  | TNat : vty
  | TU : cty -> vty
  | TProd : vty -> vty -> vty
with cty : Type :=
  | var_cty : nat -> cty
  | TObs : cty
  | TArr : vty -> cty -> cty
  | TAll : cty -> cty
  | TCAll : cty -> cty.

Lemma congr_TZero : TZero = TZero.
Proof.
exact (eq_refl).
Qed.

Lemma congr_TBool : TBool = TBool.
Proof.
exact (eq_refl).
Qed.

Lemma congr_TNat : TNat = TNat.
Proof.
exact (eq_refl).
Qed.

Lemma congr_TU {s0 : cty} {t0 : cty} (H0 : s0 = t0) : TU s0 = TU t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TU x) H0)).
Qed.

Lemma congr_TProd {s0 : vty} {s1 : vty} {t0 : vty} {t1 : vty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TProd s0 s1 = TProd t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TProd x s1) H0))
         (ap (fun x => TProd t0 x) H1)).
Qed.

Lemma congr_TObs : TObs = TObs.
Proof.
exact (eq_refl).
Qed.

Lemma congr_TArr {s0 : vty} {s1 : cty} {t0 : vty} {t1 : cty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TArr s0 s1 = TArr t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TArr x s1) H0))
         (ap (fun x => TArr t0 x) H1)).
Qed.

Lemma congr_TAll {s0 : cty} {t0 : cty} (H0 : s0 = t0) : TAll s0 = TAll t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TAll x) H0)).
Qed.

Lemma congr_TCAll {s0 : cty} {t0 : cty} (H0 : s0 = t0) : TCAll s0 = TCAll t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TCAll x) H0)).
Qed.

Lemma upRen_vty_vty (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Lemma upRen_vty_cty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_cty_vty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_cty_cty (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat) (s : vty)
{struct s} : vty :=
  match s with
  | var_vty s0 => var_vty (xi_vty s0)
  | TZero => TZero
  | TBool => TBool
  | TNat => TNat
  | TU s0 => TU (ren_cty xi_vty xi_cty s0)
  | TProd s0 s1 =>
      TProd (ren_vty xi_vty xi_cty s0) (ren_vty xi_vty xi_cty s1)
  end
with ren_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat) (s : cty) {struct s}
   : cty :=
  match s with
  | var_cty s0 => var_cty (xi_cty s0)
  | TObs => TObs
  | TArr s0 s1 => TArr (ren_vty xi_vty xi_cty s0) (ren_cty xi_vty xi_cty s1)
  | TAll s0 =>
      TAll (ren_cty (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty) s0)
  | TCAll s0 =>
      TCAll (ren_cty (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty) s0)
  end.

Lemma up_vty_vty (sigma : nat -> vty) : nat -> vty.
Proof.
exact (scons (var_vty var_zero) (funcomp (ren_vty shift id) sigma)).
Defined.

Lemma up_vty_cty (sigma : nat -> cty) : nat -> cty.
Proof.
exact (funcomp (ren_cty shift id) sigma).
Defined.

Lemma up_cty_vty (sigma : nat -> vty) : nat -> vty.
Proof.
exact (funcomp (ren_vty id shift) sigma).
Defined.

Lemma up_cty_cty (sigma : nat -> cty) : nat -> cty.
Proof.
exact (scons (var_cty var_zero) (funcomp (ren_cty id shift) sigma)).
Defined.

Fixpoint subst_vty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(s : vty) {struct s} : vty :=
  match s with
  | var_vty s0 => sigma_vty s0
  | TZero => TZero
  | TBool => TBool
  | TNat => TNat
  | TU s0 => TU (subst_cty sigma_vty sigma_cty s0)
  | TProd s0 s1 =>
      TProd (subst_vty sigma_vty sigma_cty s0)
        (subst_vty sigma_vty sigma_cty s1)
  end
with subst_cty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty) (s : cty)
{struct s} : cty :=
  match s with
  | var_cty s0 => sigma_cty s0
  | TObs => TObs
  | TArr s0 s1 =>
      TArr (subst_vty sigma_vty sigma_cty s0)
        (subst_cty sigma_vty sigma_cty s1)
  | TAll s0 =>
      TAll (subst_cty (up_vty_vty sigma_vty) (up_vty_cty sigma_cty) s0)
  | TCAll s0 =>
      TCAll (subst_cty (up_cty_vty sigma_vty) (up_cty_cty sigma_cty) s0)
  end.

Lemma upId_vty_vty (sigma : nat -> vty) (Eq : forall x, sigma x = var_vty x)
  : forall x, up_vty_vty sigma x = var_vty x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_vty shift id) (Eq n')
       | O => eq_refl
       end).
Qed.

Lemma upId_vty_cty (sigma : nat -> cty) (Eq : forall x, sigma x = var_cty x)
  : forall x, up_vty_cty sigma x = var_cty x.
Proof.
exact (fun n => ap (ren_cty shift id) (Eq n)).
Qed.

Lemma upId_cty_vty (sigma : nat -> vty) (Eq : forall x, sigma x = var_vty x)
  : forall x, up_cty_vty sigma x = var_vty x.
Proof.
exact (fun n => ap (ren_vty id shift) (Eq n)).
Qed.

Lemma upId_cty_cty (sigma : nat -> cty) (Eq : forall x, sigma x = var_cty x)
  : forall x, up_cty_cty sigma x = var_cty x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_cty id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_vty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(Eq_vty : forall x, sigma_vty x = var_vty x)
(Eq_cty : forall x, sigma_cty x = var_cty x) (s : vty) {struct s} :
subst_vty sigma_vty sigma_cty s = s :=
  match s with
  | var_vty s0 => Eq_vty s0
  | TZero => congr_TZero
  | TBool => congr_TBool
  | TNat => congr_TNat
  | TU s0 => congr_TU (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
  | TProd s0 s1 =>
      congr_TProd (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  end
with idSubst_cty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(Eq_vty : forall x, sigma_vty x = var_vty x)
(Eq_cty : forall x, sigma_cty x = var_cty x) (s : cty) {struct s} :
subst_cty sigma_vty sigma_cty s = s :=
  match s with
  | var_cty s0 => Eq_cty s0
  | TObs => congr_TObs
  | TArr s0 s1 =>
      congr_TArr (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  | TAll s0 =>
      congr_TAll
        (idSubst_cty (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (upId_vty_vty _ Eq_vty) (upId_vty_cty _ Eq_cty) s0)
  | TCAll s0 =>
      congr_TCAll
        (idSubst_cty (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (upId_cty_vty _ Eq_vty) (upId_cty_cty _ Eq_cty) s0)
  end.

Lemma upExtRen_vty_vty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vty_vty xi x = upRen_vty_vty zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Lemma upExtRen_vty_cty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vty_cty xi x = upRen_vty_cty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_cty_vty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_cty_vty xi x = upRen_cty_vty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_cty_cty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_cty_cty xi x = upRen_cty_cty zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(Eq_vty : forall x, xi_vty x = zeta_vty x)
(Eq_cty : forall x, xi_cty x = zeta_cty x) (s : vty) {struct s} :
ren_vty xi_vty xi_cty s = ren_vty zeta_vty zeta_cty s :=
  match s with
  | var_vty s0 => ap (var_vty) (Eq_vty s0)
  | TZero => congr_TZero
  | TBool => congr_TBool
  | TNat => congr_TNat
  | TU s0 =>
      congr_TU (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
  | TProd s0 s1 =>
      congr_TProd
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
  end
with extRen_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(Eq_vty : forall x, xi_vty x = zeta_vty x)
(Eq_cty : forall x, xi_cty x = zeta_cty x) (s : cty) {struct s} :
ren_cty xi_vty xi_cty s = ren_cty zeta_vty zeta_cty s :=
  match s with
  | var_cty s0 => ap (var_cty) (Eq_cty s0)
  | TObs => congr_TObs
  | TArr s0 s1 =>
      congr_TArr
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
  | TAll s0 =>
      congr_TAll
        (extRen_cty (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty)
           (upExtRen_vty_vty _ _ Eq_vty) (upExtRen_vty_cty _ _ Eq_cty) s0)
  | TCAll s0 =>
      congr_TCAll
        (extRen_cty (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty)
           (upExtRen_cty_vty _ _ Eq_vty) (upExtRen_cty_cty _ _ Eq_cty) s0)
  end.

Lemma upExt_vty_vty (sigma : nat -> vty) (tau : nat -> vty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vty_vty sigma x = up_vty_vty tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_vty shift id) (Eq n')
       | O => eq_refl
       end).
Qed.

Lemma upExt_vty_cty (sigma : nat -> cty) (tau : nat -> cty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vty_cty sigma x = up_vty_cty tau x.
Proof.
exact (fun n => ap (ren_cty shift id) (Eq n)).
Qed.

Lemma upExt_cty_vty (sigma : nat -> vty) (tau : nat -> vty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_cty_vty sigma x = up_cty_vty tau x.
Proof.
exact (fun n => ap (ren_vty id shift) (Eq n)).
Qed.

Lemma upExt_cty_cty (sigma : nat -> cty) (tau : nat -> cty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_cty_cty sigma x = up_cty_cty tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_cty id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_vty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(tau_vty : nat -> vty) (tau_cty : nat -> cty)
(Eq_vty : forall x, sigma_vty x = tau_vty x)
(Eq_cty : forall x, sigma_cty x = tau_cty x) (s : vty) {struct s} :
subst_vty sigma_vty sigma_cty s = subst_vty tau_vty tau_cty s :=
  match s with
  | var_vty s0 => Eq_vty s0
  | TZero => congr_TZero
  | TBool => congr_TBool
  | TNat => congr_TNat
  | TU s0 =>
      congr_TU (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
  | TProd s0 s1 =>
      congr_TProd
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
  end
with ext_cty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(tau_vty : nat -> vty) (tau_cty : nat -> cty)
(Eq_vty : forall x, sigma_vty x = tau_vty x)
(Eq_cty : forall x, sigma_cty x = tau_cty x) (s : cty) {struct s} :
subst_cty sigma_vty sigma_cty s = subst_cty tau_vty tau_cty s :=
  match s with
  | var_cty s0 => Eq_cty s0
  | TObs => congr_TObs
  | TArr s0 s1 =>
      congr_TArr
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
  | TAll s0 =>
      congr_TAll
        (ext_cty (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_vty tau_vty) (up_vty_cty tau_cty)
           (upExt_vty_vty _ _ Eq_vty) (upExt_vty_cty _ _ Eq_cty) s0)
  | TCAll s0 =>
      congr_TCAll
        (ext_cty (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_vty tau_vty) (up_cty_cty tau_cty)
           (upExt_cty_vty _ _ Eq_vty) (upExt_cty_cty _ _ Eq_cty) s0)
  end.

Lemma up_ren_ren_vty_vty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vty_vty zeta) (upRen_vty_vty xi) x = upRen_vty_vty rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Lemma up_ren_ren_vty_cty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vty_cty zeta) (upRen_vty_cty xi) x = upRen_vty_cty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_cty_vty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_cty_vty zeta) (upRen_cty_vty xi) x = upRen_cty_vty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_cty_cty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_cty_cty zeta) (upRen_cty_cty xi) x = upRen_cty_cty rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (rho_vty : nat -> nat)
(rho_cty : nat -> nat)
(Eq_vty : forall x, funcomp zeta_vty xi_vty x = rho_vty x)
(Eq_cty : forall x, funcomp zeta_cty xi_cty x = rho_cty x) (s : vty) {struct
 s} :
ren_vty zeta_vty zeta_cty (ren_vty xi_vty xi_cty s) =
ren_vty rho_vty rho_cty s :=
  match s with
  | var_vty s0 => ap (var_vty) (Eq_vty s0)
  | TZero => congr_TZero
  | TBool => congr_TBool
  | TNat => congr_TNat
  | TU s0 =>
      congr_TU
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
  | TProd s0 s1 =>
      congr_TProd
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
  end
with compRenRen_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (rho_vty : nat -> nat)
(rho_cty : nat -> nat)
(Eq_vty : forall x, funcomp zeta_vty xi_vty x = rho_vty x)
(Eq_cty : forall x, funcomp zeta_cty xi_cty x = rho_cty x) (s : cty) {struct
 s} :
ren_cty zeta_vty zeta_cty (ren_cty xi_vty xi_cty s) =
ren_cty rho_vty rho_cty s :=
  match s with
  | var_cty s0 => ap (var_cty) (Eq_cty s0)
  | TObs => congr_TObs
  | TArr s0 s1 =>
      congr_TArr
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
  | TAll s0 =>
      congr_TAll
        (compRenRen_cty (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty)
           (upRen_vty_vty rho_vty) (upRen_vty_cty rho_cty)
           (up_ren_ren _ _ _ Eq_vty) Eq_cty s0)
  | TCAll s0 =>
      congr_TCAll
        (compRenRen_cty (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty)
           (upRen_cty_vty rho_vty) (upRen_cty_cty rho_cty) Eq_vty
           (up_ren_ren _ _ _ Eq_cty) s0)
  end.

Lemma up_ren_subst_vty_vty (xi : nat -> nat) (tau : nat -> vty)
  (theta : nat -> vty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_vty_vty tau) (upRen_vty_vty xi) x = up_vty_vty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_vty shift id) (Eq n')
       | O => eq_refl
       end).
Qed.

Lemma up_ren_subst_vty_cty (xi : nat -> nat) (tau : nat -> cty)
  (theta : nat -> cty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_vty_cty tau) (upRen_vty_cty xi) x = up_vty_cty theta x.
Proof.
exact (fun n => ap (ren_cty shift id) (Eq n)).
Qed.

Lemma up_ren_subst_cty_vty (xi : nat -> nat) (tau : nat -> vty)
  (theta : nat -> vty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_cty_vty tau) (upRen_cty_vty xi) x = up_cty_vty theta x.
Proof.
exact (fun n => ap (ren_vty id shift) (Eq n)).
Qed.

Lemma up_ren_subst_cty_cty (xi : nat -> nat) (tau : nat -> cty)
  (theta : nat -> cty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_cty_cty tau) (upRen_cty_cty xi) x = up_cty_cty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_cty id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(tau_vty : nat -> vty) (tau_cty : nat -> cty) (theta_vty : nat -> vty)
(theta_cty : nat -> cty)
(Eq_vty : forall x, funcomp tau_vty xi_vty x = theta_vty x)
(Eq_cty : forall x, funcomp tau_cty xi_cty x = theta_cty x) (s : vty) {struct
 s} :
subst_vty tau_vty tau_cty (ren_vty xi_vty xi_cty s) =
subst_vty theta_vty theta_cty s :=
  match s with
  | var_vty s0 => Eq_vty s0
  | TZero => congr_TZero
  | TBool => congr_TBool
  | TNat => congr_TNat
  | TU s0 =>
      congr_TU
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
  | TProd s0 s1 =>
      congr_TProd
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
  end
with compRenSubst_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(tau_vty : nat -> vty) (tau_cty : nat -> cty) (theta_vty : nat -> vty)
(theta_cty : nat -> cty)
(Eq_vty : forall x, funcomp tau_vty xi_vty x = theta_vty x)
(Eq_cty : forall x, funcomp tau_cty xi_cty x = theta_cty x) (s : cty) {struct
 s} :
subst_cty tau_vty tau_cty (ren_cty xi_vty xi_cty s) =
subst_cty theta_vty theta_cty s :=
  match s with
  | var_cty s0 => Eq_cty s0
  | TObs => congr_TObs
  | TArr s0 s1 =>
      congr_TArr
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
  | TAll s0 =>
      congr_TAll
        (compRenSubst_cty (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (up_vty_vty tau_vty) (up_vty_cty tau_cty) (up_vty_vty theta_vty)
           (up_vty_cty theta_cty) (up_ren_subst_vty_vty _ _ _ Eq_vty)
           (up_ren_subst_vty_cty _ _ _ Eq_cty) s0)
  | TCAll s0 =>
      congr_TCAll
        (compRenSubst_cty (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (up_cty_vty tau_vty) (up_cty_cty tau_cty) (up_cty_vty theta_vty)
           (up_cty_cty theta_cty) (up_ren_subst_cty_vty _ _ _ Eq_vty)
           (up_ren_subst_cty_cty _ _ _ Eq_cty) s0)
  end.

Lemma up_subst_ren_vty_vty (sigma : nat -> vty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> vty)
  (Eq : forall x, funcomp (ren_vty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_vty (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty))
    (up_vty_vty sigma) x = up_vty_vty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_vty shift id (upRen_vty_vty zeta_vty)
                (upRen_vty_cty zeta_cty) (funcomp shift zeta_vty)
                (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_vty zeta_vty zeta_cty shift id
                      (funcomp shift zeta_vty) (funcomp id zeta_cty)
                      (fun x => eq_refl) (fun x => eq_refl) (sigma n')))
                (ap (ren_vty shift id) (Eq n')))
       | O => eq_refl
       end).
Qed.

Lemma up_subst_ren_vty_cty (sigma : nat -> cty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> cty)
  (Eq : forall x, funcomp (ren_cty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_cty (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty))
    (up_vty_cty sigma) x = up_vty_cty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_cty shift id (upRen_vty_vty zeta_vty)
            (upRen_vty_cty zeta_cty) (funcomp shift zeta_vty)
            (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_cty zeta_vty zeta_cty shift id
                  (funcomp shift zeta_vty) (funcomp id zeta_cty)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_cty shift id) (Eq n)))).
Qed.

Lemma up_subst_ren_cty_vty (sigma : nat -> vty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> vty)
  (Eq : forall x, funcomp (ren_vty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_vty (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty))
    (up_cty_vty sigma) x = up_cty_vty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_vty id shift (upRen_cty_vty zeta_vty)
            (upRen_cty_cty zeta_cty) (funcomp id zeta_vty)
            (funcomp shift zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_vty zeta_vty zeta_cty id shift
                  (funcomp id zeta_vty) (funcomp shift zeta_cty)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_vty id shift) (Eq n)))).
Qed.

Lemma up_subst_ren_cty_cty (sigma : nat -> cty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> cty)
  (Eq : forall x, funcomp (ren_cty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_cty (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty))
    (up_cty_cty sigma) x = up_cty_cty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_cty id shift (upRen_cty_vty zeta_vty)
                (upRen_cty_cty zeta_cty) (funcomp id zeta_vty)
                (funcomp shift zeta_cty) (fun x => eq_refl)
                (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_cty zeta_vty zeta_cty id shift
                      (funcomp id zeta_vty) (funcomp shift zeta_cty)
                      (fun x => eq_refl) (fun x => eq_refl) (sigma n')))
                (ap (ren_cty id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_vty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (theta_vty : nat -> vty)
(theta_cty : nat -> cty)
(Eq_vty : forall x,
          funcomp (ren_vty zeta_vty zeta_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (ren_cty zeta_vty zeta_cty) sigma_cty x = theta_cty x)
(s : vty) {struct s} :
ren_vty zeta_vty zeta_cty (subst_vty sigma_vty sigma_cty s) =
subst_vty theta_vty theta_cty s :=
  match s with
  | var_vty s0 => Eq_vty s0
  | TZero => congr_TZero
  | TBool => congr_TBool
  | TNat => congr_TNat
  | TU s0 =>
      congr_TU
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
  | TProd s0 s1 =>
      congr_TProd
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  end
with compSubstRen_cty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (theta_vty : nat -> vty)
(theta_cty : nat -> cty)
(Eq_vty : forall x,
          funcomp (ren_vty zeta_vty zeta_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (ren_cty zeta_vty zeta_cty) sigma_cty x = theta_cty x)
(s : cty) {struct s} :
ren_cty zeta_vty zeta_cty (subst_cty sigma_vty sigma_cty s) =
subst_cty theta_vty theta_cty s :=
  match s with
  | var_cty s0 => Eq_cty s0
  | TObs => congr_TObs
  | TArr s0 s1 =>
      congr_TArr
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  | TAll s0 =>
      congr_TAll
        (compSubstRen_cty (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty)
           (up_vty_vty theta_vty) (up_vty_cty theta_cty)
           (up_subst_ren_vty_vty _ _ _ _ Eq_vty)
           (up_subst_ren_vty_cty _ _ _ _ Eq_cty) s0)
  | TCAll s0 =>
      congr_TCAll
        (compSubstRen_cty (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty)
           (up_cty_vty theta_vty) (up_cty_cty theta_cty)
           (up_subst_ren_cty_vty _ _ _ _ Eq_vty)
           (up_subst_ren_cty_cty _ _ _ _ Eq_cty) s0)
  end.

Lemma up_subst_subst_vty_vty (sigma : nat -> vty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> vty)
  (Eq : forall x, funcomp (subst_vty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_vty (up_vty_vty tau_vty) (up_vty_cty tau_cty))
    (up_vty_vty sigma) x = up_vty_vty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_vty shift id (up_vty_vty tau_vty)
                (up_vty_cty tau_cty) (funcomp (up_vty_vty tau_vty) shift)
                (funcomp (up_vty_cty tau_cty) id) (fun x => eq_refl)
                (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_vty tau_vty tau_cty shift id
                      (funcomp (ren_vty shift id) tau_vty)
                      (funcomp (ren_cty shift id) tau_cty) (fun x => eq_refl)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_vty shift id) (Eq n')))
       | O => eq_refl
       end).
Qed.

Lemma up_subst_subst_vty_cty (sigma : nat -> cty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> cty)
  (Eq : forall x, funcomp (subst_cty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_cty (up_vty_vty tau_vty) (up_vty_cty tau_cty))
    (up_vty_cty sigma) x = up_vty_cty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_cty shift id (up_vty_vty tau_vty) (up_vty_cty tau_cty)
            (funcomp (up_vty_vty tau_vty) shift)
            (funcomp (up_vty_cty tau_cty) id) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_cty tau_vty tau_cty shift id
                  (funcomp (ren_vty shift id) tau_vty)
                  (funcomp (ren_cty shift id) tau_cty) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_cty shift id) (Eq n)))).
Qed.

Lemma up_subst_subst_cty_vty (sigma : nat -> vty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> vty)
  (Eq : forall x, funcomp (subst_vty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_vty (up_cty_vty tau_vty) (up_cty_cty tau_cty))
    (up_cty_vty sigma) x = up_cty_vty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_vty id shift (up_cty_vty tau_vty) (up_cty_cty tau_cty)
            (funcomp (up_cty_vty tau_vty) id)
            (funcomp (up_cty_cty tau_cty) shift) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_vty tau_vty tau_cty id shift
                  (funcomp (ren_vty id shift) tau_vty)
                  (funcomp (ren_cty id shift) tau_cty) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_vty id shift) (Eq n)))).
Qed.

Lemma up_subst_subst_cty_cty (sigma : nat -> cty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> cty)
  (Eq : forall x, funcomp (subst_cty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_cty (up_cty_vty tau_vty) (up_cty_cty tau_cty))
    (up_cty_cty sigma) x = up_cty_cty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_cty id shift (up_cty_vty tau_vty)
                (up_cty_cty tau_cty) (funcomp (up_cty_vty tau_vty) id)
                (funcomp (up_cty_cty tau_cty) shift) (fun x => eq_refl)
                (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_cty tau_vty tau_cty id shift
                      (funcomp (ren_vty id shift) tau_vty)
                      (funcomp (ren_cty id shift) tau_cty) (fun x => eq_refl)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_cty id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_vty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(tau_vty : nat -> vty) (tau_cty : nat -> cty) (theta_vty : nat -> vty)
(theta_cty : nat -> cty)
(Eq_vty : forall x,
          funcomp (subst_vty tau_vty tau_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (subst_cty tau_vty tau_cty) sigma_cty x = theta_cty x)
(s : vty) {struct s} :
subst_vty tau_vty tau_cty (subst_vty sigma_vty sigma_cty s) =
subst_vty theta_vty theta_cty s :=
  match s with
  | var_vty s0 => Eq_vty s0
  | TZero => congr_TZero
  | TBool => congr_TBool
  | TNat => congr_TNat
  | TU s0 =>
      congr_TU
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
  | TProd s0 s1 =>
      congr_TProd
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  end
with compSubstSubst_cty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(tau_vty : nat -> vty) (tau_cty : nat -> cty) (theta_vty : nat -> vty)
(theta_cty : nat -> cty)
(Eq_vty : forall x,
          funcomp (subst_vty tau_vty tau_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (subst_cty tau_vty tau_cty) sigma_cty x = theta_cty x)
(s : cty) {struct s} :
subst_cty tau_vty tau_cty (subst_cty sigma_vty sigma_cty s) =
subst_cty theta_vty theta_cty s :=
  match s with
  | var_cty s0 => Eq_cty s0
  | TObs => congr_TObs
  | TArr s0 s1 =>
      congr_TArr
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  | TAll s0 =>
      congr_TAll
        (compSubstSubst_cty (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_vty tau_vty) (up_vty_cty tau_cty) (up_vty_vty theta_vty)
           (up_vty_cty theta_cty) (up_subst_subst_vty_vty _ _ _ _ Eq_vty)
           (up_subst_subst_vty_cty _ _ _ _ Eq_cty) s0)
  | TCAll s0 =>
      congr_TCAll
        (compSubstSubst_cty (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_vty tau_vty) (up_cty_cty tau_cty) (up_cty_vty theta_vty)
           (up_cty_cty theta_cty) (up_subst_subst_cty_vty _ _ _ _ Eq_vty)
           (up_subst_subst_cty_cty _ _ _ _ Eq_cty) s0)
  end.

Lemma renRen_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (s : vty) :
  ren_vty zeta_vty zeta_cty (ren_vty xi_vty xi_cty s) =
  ren_vty (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty) s.
Proof.
exact (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen'_vty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_vty zeta_vty zeta_cty) (ren_vty xi_vty xi_cty))
    (ren_vty (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)).
Proof.
exact (fun s =>
       compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (s : cty) :
  ren_cty zeta_vty zeta_cty (ren_cty xi_vty xi_cty s) =
  ren_cty (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty) s.
Proof.
exact (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen'_cty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_cty zeta_vty zeta_cty) (ren_cty xi_vty xi_cty))
    (ren_cty (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)).
Proof.
exact (fun s =>
       compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (s : vty) :
  subst_vty tau_vty tau_cty (ren_vty xi_vty xi_cty s) =
  subst_vty (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty) s.
Proof.
exact (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_vty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) :
  pointwise_relation _ eq
    (funcomp (subst_vty tau_vty tau_cty) (ren_vty xi_vty xi_cty))
    (subst_vty (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)).
Proof.
exact (fun s =>
       compRenSubst_vty xi_vty xi_cty tau_vty tau_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (s : cty) :
  subst_cty tau_vty tau_cty (ren_cty xi_vty xi_cty s) =
  subst_cty (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty) s.
Proof.
exact (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_cty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) :
  pointwise_relation _ eq
    (funcomp (subst_cty tau_vty tau_cty) (ren_cty xi_vty xi_cty))
    (subst_cty (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)).
Proof.
exact (fun s =>
       compRenSubst_cty xi_vty xi_cty tau_vty tau_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma substRen_vty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (s : vty) :
  ren_vty zeta_vty zeta_cty (subst_vty sigma_vty sigma_cty s) =
  subst_vty (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
    (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty) s.
Proof.
exact (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_vty_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_vty zeta_vty zeta_cty) (subst_vty sigma_vty sigma_cty))
    (subst_vty (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
       (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)).
Proof.
exact (fun s =>
       compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_cty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (s : cty) :
  ren_cty zeta_vty zeta_cty (subst_cty sigma_vty sigma_cty s) =
  subst_cty (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
    (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty) s.
Proof.
exact (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_cty_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_cty zeta_vty zeta_cty) (subst_cty sigma_vty sigma_cty))
    (subst_cty (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
       (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)).
Proof.
exact (fun s =>
       compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_vty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (s : vty) :
  subst_vty tau_vty tau_cty (subst_vty sigma_vty sigma_cty s) =
  subst_vty (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
    (funcomp (subst_cty tau_vty tau_cty) sigma_cty) s.
Proof.
exact (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_vty_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (tau_vty : nat -> vty) (tau_cty : nat -> cty) :
  pointwise_relation _ eq
    (funcomp (subst_vty tau_vty tau_cty) (subst_vty sigma_vty sigma_cty))
    (subst_vty (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
       (funcomp (subst_cty tau_vty tau_cty) sigma_cty)).
Proof.
exact (fun s =>
       compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_cty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (s : cty) :
  subst_cty tau_vty tau_cty (subst_cty sigma_vty sigma_cty s) =
  subst_cty (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
    (funcomp (subst_cty tau_vty tau_cty) sigma_cty) s.
Proof.
exact (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_cty_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (tau_vty : nat -> vty) (tau_cty : nat -> cty) :
  pointwise_relation _ eq
    (funcomp (subst_cty tau_vty tau_cty) (subst_cty sigma_vty sigma_cty))
    (subst_cty (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
       (funcomp (subst_cty tau_vty tau_cty) sigma_cty)).
Proof.
exact (fun s =>
       compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_vty_vty (xi : nat -> nat) (sigma : nat -> vty)
  (Eq : forall x, funcomp (var_vty) xi x = sigma x) :
  forall x, funcomp (var_vty) (upRen_vty_vty xi) x = up_vty_vty sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_vty shift id) (Eq n')
       | O => eq_refl
       end).
Qed.

Lemma rinstInst_up_vty_cty (xi : nat -> nat) (sigma : nat -> cty)
  (Eq : forall x, funcomp (var_cty) xi x = sigma x) :
  forall x, funcomp (var_cty) (upRen_vty_cty xi) x = up_vty_cty sigma x.
Proof.
exact (fun n => ap (ren_cty shift id) (Eq n)).
Qed.

Lemma rinstInst_up_cty_vty (xi : nat -> nat) (sigma : nat -> vty)
  (Eq : forall x, funcomp (var_vty) xi x = sigma x) :
  forall x, funcomp (var_vty) (upRen_cty_vty xi) x = up_cty_vty sigma x.
Proof.
exact (fun n => ap (ren_vty id shift) (Eq n)).
Qed.

Lemma rinstInst_up_cty_cty (xi : nat -> nat) (sigma : nat -> cty)
  (Eq : forall x, funcomp (var_cty) xi x = sigma x) :
  forall x, funcomp (var_cty) (upRen_cty_cty xi) x = up_cty_cty sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_cty id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(Eq_vty : forall x, funcomp (var_vty) xi_vty x = sigma_vty x)
(Eq_cty : forall x, funcomp (var_cty) xi_cty x = sigma_cty x) (s : vty)
{struct s} : ren_vty xi_vty xi_cty s = subst_vty sigma_vty sigma_cty s :=
  match s with
  | var_vty s0 => Eq_vty s0
  | TZero => congr_TZero
  | TBool => congr_TBool
  | TNat => congr_TNat
  | TU s0 =>
      congr_TU
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
  | TProd s0 s1 =>
      congr_TProd
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  end
with rinst_inst_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(Eq_vty : forall x, funcomp (var_vty) xi_vty x = sigma_vty x)
(Eq_cty : forall x, funcomp (var_cty) xi_cty x = sigma_cty x) (s : cty)
{struct s} : ren_cty xi_vty xi_cty s = subst_cty sigma_vty sigma_cty s :=
  match s with
  | var_cty s0 => Eq_cty s0
  | TObs => congr_TObs
  | TArr s0 s1 =>
      congr_TArr
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  | TAll s0 =>
      congr_TAll
        (rinst_inst_cty (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (rinstInst_up_vty_vty _ _ Eq_vty)
           (rinstInst_up_vty_cty _ _ Eq_cty) s0)
  | TCAll s0 =>
      congr_TCAll
        (rinst_inst_cty (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (rinstInst_up_cty_vty _ _ Eq_vty)
           (rinstInst_up_cty_cty _ _ Eq_cty) s0)
  end.

Lemma rinstInst'_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat) (s : vty) :
  ren_vty xi_vty xi_cty s =
  subst_vty (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty) s.
Proof.
exact (rinst_inst_vty xi_vty xi_cty _ _ (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma rinstInst'_vty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat) :
  pointwise_relation _ eq (ren_vty xi_vty xi_cty)
    (subst_vty (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)).
Proof.
exact (fun s =>
       rinst_inst_vty xi_vty xi_cty _ _ (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma rinstInst'_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat) (s : cty) :
  ren_cty xi_vty xi_cty s =
  subst_cty (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty) s.
Proof.
exact (rinst_inst_cty xi_vty xi_cty _ _ (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma rinstInst'_cty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat) :
  pointwise_relation _ eq (ren_cty xi_vty xi_cty)
    (subst_cty (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)).
Proof.
exact (fun s =>
       rinst_inst_cty xi_vty xi_cty _ _ (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma instId'_vty (s : vty) : subst_vty (var_vty) (var_cty) s = s.
Proof.
exact (idSubst_vty (var_vty) (var_cty) (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma instId'_vty_pointwise :
  pointwise_relation _ eq (subst_vty (var_vty) (var_cty)) id.
Proof.
exact (fun s =>
       idSubst_vty (var_vty) (var_cty) (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma instId'_cty (s : cty) : subst_cty (var_vty) (var_cty) s = s.
Proof.
exact (idSubst_cty (var_vty) (var_cty) (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma instId'_cty_pointwise :
  pointwise_relation _ eq (subst_cty (var_vty) (var_cty)) id.
Proof.
exact (fun s =>
       idSubst_cty (var_vty) (var_cty) (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma rinstId'_vty (s : vty) : ren_vty id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_vty s) (rinstInst'_vty id id s)).
Qed.

Lemma rinstId'_vty_pointwise : pointwise_relation _ eq (@ren_vty id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_vty s) (rinstInst'_vty id id s)).
Qed.

Lemma rinstId'_cty (s : cty) : ren_cty id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_cty s) (rinstInst'_cty id id s)).
Qed.

Lemma rinstId'_cty_pointwise : pointwise_relation _ eq (@ren_cty id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_cty s) (rinstInst'_cty id id s)).
Qed.

Lemma varL'_vty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty) (x : nat) :
  subst_vty sigma_vty sigma_cty (var_vty x) = sigma_vty x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_vty_pointwise (sigma_vty : nat -> vty) (sigma_cty : nat -> cty) :
  pointwise_relation _ eq (funcomp (subst_vty sigma_vty sigma_cty) (var_vty))
    sigma_vty.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varL'_cty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty) (x : nat) :
  subst_cty sigma_vty sigma_cty (var_cty x) = sigma_cty x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_cty_pointwise (sigma_vty : nat -> vty) (sigma_cty : nat -> cty) :
  pointwise_relation _ eq (funcomp (subst_cty sigma_vty sigma_cty) (var_cty))
    sigma_cty.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat) (x : nat) :
  ren_vty xi_vty xi_cty (var_vty x) = var_vty (xi_vty x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_vty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_vty xi_vty xi_cty) (var_vty))
    (funcomp (var_vty) xi_vty).
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat) (x : nat) :
  ren_cty xi_vty xi_cty (var_cty x) = var_cty (xi_cty x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_cty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_cty xi_vty xi_cty) (var_cty))
    (funcomp (var_cty) xi_cty).
Proof.
exact (fun x => eq_refl).
Qed.

Inductive val : Type :=
  | var_val : nat -> val
  | VTrue : val
  | VFalse : val
  | VZ : val
  | VS : val -> val
  | Pair : val -> val -> val
  | Thunk : comp -> val
with comp : Type :=
  | Hole : comp
  | Absurd : cty -> comp
  | RecBool : val -> comp -> comp -> comp
  | RecNat : val -> comp -> comp -> comp
  | RecProd : val -> comp -> comp
  | Force : val -> comp
  | Hault : val -> comp
  | Err : cty -> comp
  | Lam : vty -> comp -> comp
  | App : comp -> val -> comp
  | TLam : comp -> comp
  | TApp : comp -> vty -> comp
  | CLam : comp -> comp
  | CApp : comp -> cty -> comp.

Lemma congr_VTrue : VTrue = VTrue.
Proof.
exact (eq_refl).
Qed.

Lemma congr_VFalse : VFalse = VFalse.
Proof.
exact (eq_refl).
Qed.

Lemma congr_VZ : VZ = VZ.
Proof.
exact (eq_refl).
Qed.

Lemma congr_VS {s0 : val} {t0 : val} (H0 : s0 = t0) : VS s0 = VS t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => VS x) H0)).
Qed.

Lemma congr_Pair {s0 : val} {s1 : val} {t0 : val} {t1 : val} (H0 : s0 = t0)
  (H1 : s1 = t1) : Pair s0 s1 = Pair t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => Pair x s1) H0))
         (ap (fun x => Pair t0 x) H1)).
Qed.

Lemma congr_Thunk {s0 : comp} {t0 : comp} (H0 : s0 = t0) :
  Thunk s0 = Thunk t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => Thunk x) H0)).
Qed.

Lemma congr_Hole : Hole = Hole.
Proof.
exact (eq_refl).
Qed.

Lemma congr_Absurd {s0 : cty} {t0 : cty} (H0 : s0 = t0) :
  Absurd s0 = Absurd t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => Absurd x) H0)).
Qed.

Lemma congr_RecBool {s0 : val} {s1 : comp} {s2 : comp} {t0 : val} {t1 : comp}
  {t2 : comp} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  RecBool s0 s1 s2 = RecBool t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => RecBool x s1 s2) H0))
            (ap (fun x => RecBool t0 x s2) H1))
         (ap (fun x => RecBool t0 t1 x) H2)).
Qed.

Lemma congr_RecNat {s0 : val} {s1 : comp} {s2 : comp} {t0 : val} {t1 : comp}
  {t2 : comp} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  RecNat s0 s1 s2 = RecNat t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => RecNat x s1 s2) H0))
            (ap (fun x => RecNat t0 x s2) H1))
         (ap (fun x => RecNat t0 t1 x) H2)).
Qed.

Lemma congr_RecProd {s0 : val} {s1 : comp} {t0 : val} {t1 : comp}
  (H0 : s0 = t0) (H1 : s1 = t1) : RecProd s0 s1 = RecProd t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => RecProd x s1) H0))
         (ap (fun x => RecProd t0 x) H1)).
Qed.

Lemma congr_Force {s0 : val} {t0 : val} (H0 : s0 = t0) : Force s0 = Force t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => Force x) H0)).
Qed.

Lemma congr_Hault {s0 : val} {t0 : val} (H0 : s0 = t0) : Hault s0 = Hault t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => Hault x) H0)).
Qed.

Lemma congr_Err {s0 : cty} {t0 : cty} (H0 : s0 = t0) : Err s0 = Err t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => Err x) H0)).
Qed.

Lemma congr_Lam {s0 : vty} {s1 : comp} {t0 : vty} {t1 : comp} (H0 : s0 = t0)
  (H1 : s1 = t1) : Lam s0 s1 = Lam t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => Lam x s1) H0))
         (ap (fun x => Lam t0 x) H1)).
Qed.

Lemma congr_App {s0 : comp} {s1 : val} {t0 : comp} {t1 : val} (H0 : s0 = t0)
  (H1 : s1 = t1) : App s0 s1 = App t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => App x s1) H0))
         (ap (fun x => App t0 x) H1)).
Qed.

Lemma congr_TLam {s0 : comp} {t0 : comp} (H0 : s0 = t0) : TLam s0 = TLam t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TLam x) H0)).
Qed.

Lemma congr_TApp {s0 : comp} {s1 : vty} {t0 : comp} {t1 : vty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TApp s0 s1 = TApp t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TApp x s1) H0))
         (ap (fun x => TApp t0 x) H1)).
Qed.

Lemma congr_CLam {s0 : comp} {t0 : comp} (H0 : s0 = t0) : CLam s0 = CLam t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => CLam x) H0)).
Qed.

Lemma congr_CApp {s0 : comp} {s1 : cty} {t0 : comp} {t1 : cty} (H0 : s0 = t0)
  (H1 : s1 = t1) : CApp s0 s1 = CApp t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => CApp x s1) H0))
         (ap (fun x => CApp t0 x) H1)).
Qed.

Lemma upRen_vty_val (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_cty_val (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_val_vty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_val_cty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_val_val (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_val (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (s : val) {struct s} : val :=
  match s with
  | var_val s0 => var_val (xi_val s0)
  | VTrue => VTrue
  | VFalse => VFalse
  | VZ => VZ
  | VS s0 => VS (ren_val xi_vty xi_cty xi_val s0)
  | Pair s0 s1 =>
      Pair (ren_val xi_vty xi_cty xi_val s0)
        (ren_val xi_vty xi_cty xi_val s1)
  | Thunk s0 => Thunk (ren_comp xi_vty xi_cty xi_val s0)
  end
with ren_comp (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (s : comp) {struct s} : comp :=
  match s with
  | Hole => Hole
  | Absurd s0 => Absurd (ren_cty xi_vty xi_cty s0)
  | RecBool s0 s1 s2 =>
      RecBool (ren_val xi_vty xi_cty xi_val s0)
        (ren_comp xi_vty xi_cty xi_val s1) (ren_comp xi_vty xi_cty xi_val s2)
  | RecNat s0 s1 s2 =>
      RecNat (ren_val xi_vty xi_cty xi_val s0)
        (ren_comp xi_vty xi_cty xi_val s1)
        (ren_comp (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) s2)
  | RecProd s0 s1 =>
      RecProd (ren_val xi_vty xi_cty xi_val s0)
        (ren_comp (upRen_val_vty (upRen_val_vty xi_vty))
           (upRen_val_cty (upRen_val_cty xi_cty))
           (upRen_val_val (upRen_val_val xi_val)) s1)
  | Force s0 => Force (ren_val xi_vty xi_cty xi_val s0)
  | Hault s0 => Hault (ren_val xi_vty xi_cty xi_val s0)
  | Err s0 => Err (ren_cty xi_vty xi_cty s0)
  | Lam s0 s1 =>
      Lam (ren_vty xi_vty xi_cty s0)
        (ren_comp (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) s1)
  | App s0 s1 =>
      App (ren_comp xi_vty xi_cty xi_val s0)
        (ren_val xi_vty xi_cty xi_val s1)
  | TLam s0 =>
      TLam
        (ren_comp (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_val xi_val) s0)
  | TApp s0 s1 =>
      TApp (ren_comp xi_vty xi_cty xi_val s0) (ren_vty xi_vty xi_cty s1)
  | CLam s0 =>
      CLam
        (ren_comp (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_val xi_val) s0)
  | CApp s0 s1 =>
      CApp (ren_comp xi_vty xi_cty xi_val s0) (ren_cty xi_vty xi_cty s1)
  end.

Lemma up_vty_val (sigma : nat -> val) : nat -> val.
Proof.
exact (funcomp (ren_val shift id id) sigma).
Defined.

Lemma up_cty_val (sigma : nat -> val) : nat -> val.
Proof.
exact (funcomp (ren_val id shift id) sigma).
Defined.

Lemma up_val_vty (sigma : nat -> vty) : nat -> vty.
Proof.
exact (funcomp (ren_vty id id) sigma).
Defined.

Lemma up_val_cty (sigma : nat -> cty) : nat -> cty.
Proof.
exact (funcomp (ren_cty id id) sigma).
Defined.

Lemma up_val_val (sigma : nat -> val) : nat -> val.
Proof.
exact (scons (var_val var_zero) (funcomp (ren_val id id shift) sigma)).
Defined.

Fixpoint subst_val (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (s : val) {struct s} : val :=
  match s with
  | var_val s0 => sigma_val s0
  | VTrue => VTrue
  | VFalse => VFalse
  | VZ => VZ
  | VS s0 => VS (subst_val sigma_vty sigma_cty sigma_val s0)
  | Pair s0 s1 =>
      Pair (subst_val sigma_vty sigma_cty sigma_val s0)
        (subst_val sigma_vty sigma_cty sigma_val s1)
  | Thunk s0 => Thunk (subst_comp sigma_vty sigma_cty sigma_val s0)
  end
with subst_comp (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (s : comp) {struct s} : comp :=
  match s with
  | Hole => Hole
  | Absurd s0 => Absurd (subst_cty sigma_vty sigma_cty s0)
  | RecBool s0 s1 s2 =>
      RecBool (subst_val sigma_vty sigma_cty sigma_val s0)
        (subst_comp sigma_vty sigma_cty sigma_val s1)
        (subst_comp sigma_vty sigma_cty sigma_val s2)
  | RecNat s0 s1 s2 =>
      RecNat (subst_val sigma_vty sigma_cty sigma_val s0)
        (subst_comp sigma_vty sigma_cty sigma_val s1)
        (subst_comp (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) s2)
  | RecProd s0 s1 =>
      RecProd (subst_val sigma_vty sigma_cty sigma_val s0)
        (subst_comp (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val)) s1)
  | Force s0 => Force (subst_val sigma_vty sigma_cty sigma_val s0)
  | Hault s0 => Hault (subst_val sigma_vty sigma_cty sigma_val s0)
  | Err s0 => Err (subst_cty sigma_vty sigma_cty s0)
  | Lam s0 s1 =>
      Lam (subst_vty sigma_vty sigma_cty s0)
        (subst_comp (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) s1)
  | App s0 s1 =>
      App (subst_comp sigma_vty sigma_cty sigma_val s0)
        (subst_val sigma_vty sigma_cty sigma_val s1)
  | TLam s0 =>
      TLam
        (subst_comp (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_val sigma_val) s0)
  | TApp s0 s1 =>
      TApp (subst_comp sigma_vty sigma_cty sigma_val s0)
        (subst_vty sigma_vty sigma_cty s1)
  | CLam s0 =>
      CLam
        (subst_comp (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_val sigma_val) s0)
  | CApp s0 s1 =>
      CApp (subst_comp sigma_vty sigma_cty sigma_val s0)
        (subst_cty sigma_vty sigma_cty s1)
  end.

Lemma upId_vty_val (sigma : nat -> val) (Eq : forall x, sigma x = var_val x)
  : forall x, up_vty_val sigma x = var_val x.
Proof.
exact (fun n => ap (ren_val shift id id) (Eq n)).
Qed.

Lemma upId_cty_val (sigma : nat -> val) (Eq : forall x, sigma x = var_val x)
  : forall x, up_cty_val sigma x = var_val x.
Proof.
exact (fun n => ap (ren_val id shift id) (Eq n)).
Qed.

Lemma upId_val_vty (sigma : nat -> vty) (Eq : forall x, sigma x = var_vty x)
  : forall x, up_val_vty sigma x = var_vty x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma upId_val_cty (sigma : nat -> cty) (Eq : forall x, sigma x = var_cty x)
  : forall x, up_val_cty sigma x = var_cty x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma upId_val_val (sigma : nat -> val) (Eq : forall x, sigma x = var_val x)
  : forall x, up_val_val sigma x = var_val x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_val id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_val (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (Eq_vty : forall x, sigma_vty x = var_vty x)
(Eq_cty : forall x, sigma_cty x = var_cty x)
(Eq_val : forall x, sigma_val x = var_val x) (s : val) {struct s} :
subst_val sigma_vty sigma_cty sigma_val s = s :=
  match s with
  | var_val s0 => Eq_val s0
  | VTrue => congr_VTrue
  | VFalse => congr_VFalse
  | VZ => congr_VZ
  | VS s0 =>
      congr_VS
        (idSubst_val sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s0)
  | Pair s0 s1 =>
      congr_Pair
        (idSubst_val sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s0)
        (idSubst_val sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s1)
  | Thunk s0 =>
      congr_Thunk
        (idSubst_comp sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s0)
  end
with idSubst_comp (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (Eq_vty : forall x, sigma_vty x = var_vty x)
(Eq_cty : forall x, sigma_cty x = var_cty x)
(Eq_val : forall x, sigma_val x = var_val x) (s : comp) {struct s} :
subst_comp sigma_vty sigma_cty sigma_val s = s :=
  match s with
  | Hole => congr_Hole
  | Absurd s0 =>
      congr_Absurd (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
  | RecBool s0 s1 s2 =>
      congr_RecBool
        (idSubst_val sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s0)
        (idSubst_comp sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s1)
        (idSubst_comp sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s2)
  | RecNat s0 s1 s2 =>
      congr_RecNat
        (idSubst_val sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s0)
        (idSubst_comp sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s1)
        (idSubst_comp (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (upId_val_vty _ Eq_vty)
           (upId_val_cty _ Eq_cty) (upId_val_val _ Eq_val) s2)
  | RecProd s0 s1 =>
      congr_RecProd
        (idSubst_val sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s0)
        (idSubst_comp (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (upId_val_vty _ (upId_val_vty _ Eq_vty))
           (upId_val_cty _ (upId_val_cty _ Eq_cty))
           (upId_val_val _ (upId_val_val _ Eq_val)) s1)
  | Force s0 =>
      congr_Force
        (idSubst_val sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s0)
  | Hault s0 =>
      congr_Hault
        (idSubst_val sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s0)
  | Err s0 => congr_Err (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
  | Lam s0 s1 =>
      congr_Lam (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_comp (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (upId_val_vty _ Eq_vty)
           (upId_val_cty _ Eq_cty) (upId_val_val _ Eq_val) s1)
  | App s0 s1 =>
      congr_App
        (idSubst_comp sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s0)
        (idSubst_val sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s1)
  | TLam s0 =>
      congr_TLam
        (idSubst_comp (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_val sigma_val) (upId_vty_vty _ Eq_vty)
           (upId_vty_cty _ Eq_cty) (upId_vty_val _ Eq_val) s0)
  | TApp s0 s1 =>
      congr_TApp
        (idSubst_comp sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s0)
        (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  | CLam s0 =>
      congr_CLam
        (idSubst_comp (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_val sigma_val) (upId_cty_vty _ Eq_vty)
           (upId_cty_cty _ Eq_cty) (upId_cty_val _ Eq_val) s0)
  | CApp s0 s1 =>
      congr_CApp
        (idSubst_comp sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s0)
        (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  end.

Lemma upExtRen_vty_val (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vty_val xi x = upRen_vty_val zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_cty_val (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_cty_val xi x = upRen_cty_val zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_val_vty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_val_vty xi x = upRen_val_vty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_val_cty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_val_cty xi x = upRen_val_cty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_val_val (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_val_val xi x = upRen_val_val zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_val (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(zeta_val : nat -> nat) (Eq_vty : forall x, xi_vty x = zeta_vty x)
(Eq_cty : forall x, xi_cty x = zeta_cty x)
(Eq_val : forall x, xi_val x = zeta_val x) (s : val) {struct s} :
ren_val xi_vty xi_cty xi_val s = ren_val zeta_vty zeta_cty zeta_val s :=
  match s with
  | var_val s0 => ap (var_val) (Eq_val s0)
  | VTrue => congr_VTrue
  | VFalse => congr_VFalse
  | VZ => congr_VZ
  | VS s0 =>
      congr_VS
        (extRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s0)
  | Pair s0 s1 =>
      congr_Pair
        (extRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s0)
        (extRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s1)
  | Thunk s0 =>
      congr_Thunk
        (extRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s0)
  end
with extRen_comp (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(zeta_val : nat -> nat) (Eq_vty : forall x, xi_vty x = zeta_vty x)
(Eq_cty : forall x, xi_cty x = zeta_cty x)
(Eq_val : forall x, xi_val x = zeta_val x) (s : comp) {struct s} :
ren_comp xi_vty xi_cty xi_val s = ren_comp zeta_vty zeta_cty zeta_val s :=
  match s with
  | Hole => congr_Hole
  | Absurd s0 =>
      congr_Absurd
        (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
  | RecBool s0 s1 s2 =>
      congr_RecBool
        (extRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s0)
        (extRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s1)
        (extRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s2)
  | RecNat s0 s1 s2 =>
      congr_RecNat
        (extRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s0)
        (extRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s1)
        (extRen_comp (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (upRen_val_vty zeta_vty)
           (upRen_val_cty zeta_cty) (upRen_val_val zeta_val)
           (upExtRen_val_vty _ _ Eq_vty) (upExtRen_val_cty _ _ Eq_cty)
           (upExtRen_val_val _ _ Eq_val) s2)
  | RecProd s0 s1 =>
      congr_RecProd
        (extRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s0)
        (extRen_comp (upRen_val_vty (upRen_val_vty xi_vty))
           (upRen_val_cty (upRen_val_cty xi_cty))
           (upRen_val_val (upRen_val_val xi_val))
           (upRen_val_vty (upRen_val_vty zeta_vty))
           (upRen_val_cty (upRen_val_cty zeta_cty))
           (upRen_val_val (upRen_val_val zeta_val))
           (upExtRen_val_vty _ _ (upExtRen_val_vty _ _ Eq_vty))
           (upExtRen_val_cty _ _ (upExtRen_val_cty _ _ Eq_cty))
           (upExtRen_val_val _ _ (upExtRen_val_val _ _ Eq_val)) s1)
  | Force s0 =>
      congr_Force
        (extRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s0)
  | Hault s0 =>
      congr_Hault
        (extRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s0)
  | Err s0 =>
      congr_Err (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
  | Lam s0 s1 =>
      congr_Lam (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_comp (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (upRen_val_vty zeta_vty)
           (upRen_val_cty zeta_cty) (upRen_val_val zeta_val)
           (upExtRen_val_vty _ _ Eq_vty) (upExtRen_val_cty _ _ Eq_cty)
           (upExtRen_val_val _ _ Eq_val) s1)
  | App s0 s1 =>
      congr_App
        (extRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s0)
        (extRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s1)
  | TLam s0 =>
      congr_TLam
        (extRen_comp (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_val xi_val) (upRen_vty_vty zeta_vty)
           (upRen_vty_cty zeta_cty) (upRen_vty_val zeta_val)
           (upExtRen_vty_vty _ _ Eq_vty) (upExtRen_vty_cty _ _ Eq_cty)
           (upExtRen_vty_val _ _ Eq_val) s0)
  | TApp s0 s1 =>
      congr_TApp
        (extRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s0)
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
  | CLam s0 =>
      congr_CLam
        (extRen_comp (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_val xi_val) (upRen_cty_vty zeta_vty)
           (upRen_cty_cty zeta_cty) (upRen_cty_val zeta_val)
           (upExtRen_cty_vty _ _ Eq_vty) (upExtRen_cty_cty _ _ Eq_cty)
           (upExtRen_cty_val _ _ Eq_val) s0)
  | CApp s0 s1 =>
      congr_CApp
        (extRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s0)
        (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
  end.

Lemma upExt_vty_val (sigma : nat -> val) (tau : nat -> val)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vty_val sigma x = up_vty_val tau x.
Proof.
exact (fun n => ap (ren_val shift id id) (Eq n)).
Qed.

Lemma upExt_cty_val (sigma : nat -> val) (tau : nat -> val)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_cty_val sigma x = up_cty_val tau x.
Proof.
exact (fun n => ap (ren_val id shift id) (Eq n)).
Qed.

Lemma upExt_val_vty (sigma : nat -> vty) (tau : nat -> vty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_val_vty sigma x = up_val_vty tau x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma upExt_val_cty (sigma : nat -> cty) (tau : nat -> cty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_val_cty sigma x = up_val_cty tau x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma upExt_val_val (sigma : nat -> val) (tau : nat -> val)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_val_val sigma x = up_val_val tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_val id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_val (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_val : nat -> val) (Eq_vty : forall x, sigma_vty x = tau_vty x)
(Eq_cty : forall x, sigma_cty x = tau_cty x)
(Eq_val : forall x, sigma_val x = tau_val x) (s : val) {struct s} :
subst_val sigma_vty sigma_cty sigma_val s =
subst_val tau_vty tau_cty tau_val s :=
  match s with
  | var_val s0 => Eq_val s0
  | VTrue => congr_VTrue
  | VFalse => congr_VFalse
  | VZ => congr_VZ
  | VS s0 =>
      congr_VS
        (ext_val sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val Eq_vty
           Eq_cty Eq_val s0)
  | Pair s0 s1 =>
      congr_Pair
        (ext_val sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val Eq_vty
           Eq_cty Eq_val s0)
        (ext_val sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val Eq_vty
           Eq_cty Eq_val s1)
  | Thunk s0 =>
      congr_Thunk
        (ext_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val
           Eq_vty Eq_cty Eq_val s0)
  end
with ext_comp (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_val : nat -> val) (Eq_vty : forall x, sigma_vty x = tau_vty x)
(Eq_cty : forall x, sigma_cty x = tau_cty x)
(Eq_val : forall x, sigma_val x = tau_val x) (s : comp) {struct s} :
subst_comp sigma_vty sigma_cty sigma_val s =
subst_comp tau_vty tau_cty tau_val s :=
  match s with
  | Hole => congr_Hole
  | Absurd s0 =>
      congr_Absurd
        (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
  | RecBool s0 s1 s2 =>
      congr_RecBool
        (ext_val sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val Eq_vty
           Eq_cty Eq_val s0)
        (ext_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val
           Eq_vty Eq_cty Eq_val s1)
        (ext_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val
           Eq_vty Eq_cty Eq_val s2)
  | RecNat s0 s1 s2 =>
      congr_RecNat
        (ext_val sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val Eq_vty
           Eq_cty Eq_val s0)
        (ext_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val
           Eq_vty Eq_cty Eq_val s1)
        (ext_comp (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (up_val_vty tau_vty) (up_val_cty tau_cty)
           (up_val_val tau_val) (upExt_val_vty _ _ Eq_vty)
           (upExt_val_cty _ _ Eq_cty) (upExt_val_val _ _ Eq_val) s2)
  | RecProd s0 s1 =>
      congr_RecProd
        (ext_val sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val Eq_vty
           Eq_cty Eq_val s0)
        (ext_comp (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (up_val_vty (up_val_vty tau_vty))
           (up_val_cty (up_val_cty tau_cty))
           (up_val_val (up_val_val tau_val))
           (upExt_val_vty _ _ (upExt_val_vty _ _ Eq_vty))
           (upExt_val_cty _ _ (upExt_val_cty _ _ Eq_cty))
           (upExt_val_val _ _ (upExt_val_val _ _ Eq_val)) s1)
  | Force s0 =>
      congr_Force
        (ext_val sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val Eq_vty
           Eq_cty Eq_val s0)
  | Hault s0 =>
      congr_Hault
        (ext_val sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val Eq_vty
           Eq_cty Eq_val s0)
  | Err s0 =>
      congr_Err
        (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
  | Lam s0 s1 =>
      congr_Lam
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_comp (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (up_val_vty tau_vty) (up_val_cty tau_cty)
           (up_val_val tau_val) (upExt_val_vty _ _ Eq_vty)
           (upExt_val_cty _ _ Eq_cty) (upExt_val_val _ _ Eq_val) s1)
  | App s0 s1 =>
      congr_App
        (ext_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val
           Eq_vty Eq_cty Eq_val s0)
        (ext_val sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val Eq_vty
           Eq_cty Eq_val s1)
  | TLam s0 =>
      congr_TLam
        (ext_comp (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_val sigma_val) (up_vty_vty tau_vty) (up_vty_cty tau_cty)
           (up_vty_val tau_val) (upExt_vty_vty _ _ Eq_vty)
           (upExt_vty_cty _ _ Eq_cty) (upExt_vty_val _ _ Eq_val) s0)
  | TApp s0 s1 =>
      congr_TApp
        (ext_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val
           Eq_vty Eq_cty Eq_val s0)
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
  | CLam s0 =>
      congr_CLam
        (ext_comp (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_val sigma_val) (up_cty_vty tau_vty) (up_cty_cty tau_cty)
           (up_cty_val tau_val) (upExt_cty_vty _ _ Eq_vty)
           (upExt_cty_cty _ _ Eq_cty) (upExt_cty_val _ _ Eq_val) s0)
  | CApp s0 s1 =>
      congr_CApp
        (ext_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val
           Eq_vty Eq_cty Eq_val s0)
        (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
  end.

Lemma up_ren_ren_vty_val (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vty_val zeta) (upRen_vty_val xi) x = upRen_vty_val rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_cty_val (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_cty_val zeta) (upRen_cty_val xi) x = upRen_cty_val rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_val_vty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_val_vty zeta) (upRen_val_vty xi) x = upRen_val_vty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_val_cty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_val_cty zeta) (upRen_val_cty xi) x = upRen_val_cty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_val_val (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_val_val zeta) (upRen_val_val xi) x = upRen_val_val rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_val (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(zeta_val : nat -> nat) (rho_vty : nat -> nat) (rho_cty : nat -> nat)
(rho_val : nat -> nat)
(Eq_vty : forall x, funcomp zeta_vty xi_vty x = rho_vty x)
(Eq_cty : forall x, funcomp zeta_cty xi_cty x = rho_cty x)
(Eq_val : forall x, funcomp zeta_val xi_val x = rho_val x) (s : val) {struct
 s} :
ren_val zeta_vty zeta_cty zeta_val (ren_val xi_vty xi_cty xi_val s) =
ren_val rho_vty rho_cty rho_val s :=
  match s with
  | var_val s0 => ap (var_val) (Eq_val s0)
  | VTrue => congr_VTrue
  | VFalse => congr_VFalse
  | VZ => congr_VZ
  | VS s0 =>
      congr_VS
        (compRenRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s0)
  | Pair s0 s1 =>
      congr_Pair
        (compRenRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s0)
        (compRenRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s1)
  | Thunk s0 =>
      congr_Thunk
        (compRenRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s0)
  end
with compRenRen_comp (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(zeta_val : nat -> nat) (rho_vty : nat -> nat) (rho_cty : nat -> nat)
(rho_val : nat -> nat)
(Eq_vty : forall x, funcomp zeta_vty xi_vty x = rho_vty x)
(Eq_cty : forall x, funcomp zeta_cty xi_cty x = rho_cty x)
(Eq_val : forall x, funcomp zeta_val xi_val x = rho_val x) (s : comp) {struct
 s} :
ren_comp zeta_vty zeta_cty zeta_val (ren_comp xi_vty xi_cty xi_val s) =
ren_comp rho_vty rho_cty rho_val s :=
  match s with
  | Hole => congr_Hole
  | Absurd s0 =>
      congr_Absurd
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
  | RecBool s0 s1 s2 =>
      congr_RecBool
        (compRenRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s0)
        (compRenRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s1)
        (compRenRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s2)
  | RecNat s0 s1 s2 =>
      congr_RecNat
        (compRenRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s0)
        (compRenRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s1)
        (compRenRen_comp (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (upRen_val_vty zeta_vty)
           (upRen_val_cty zeta_cty) (upRen_val_val zeta_val)
           (upRen_val_vty rho_vty) (upRen_val_cty rho_cty)
           (upRen_val_val rho_val) Eq_vty Eq_cty (up_ren_ren _ _ _ Eq_val) s2)
  | RecProd s0 s1 =>
      congr_RecProd
        (compRenRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s0)
        (compRenRen_comp (upRen_val_vty (upRen_val_vty xi_vty))
           (upRen_val_cty (upRen_val_cty xi_cty))
           (upRen_val_val (upRen_val_val xi_val))
           (upRen_val_vty (upRen_val_vty zeta_vty))
           (upRen_val_cty (upRen_val_cty zeta_cty))
           (upRen_val_val (upRen_val_val zeta_val))
           (upRen_val_vty (upRen_val_vty rho_vty))
           (upRen_val_cty (upRen_val_cty rho_cty))
           (upRen_val_val (upRen_val_val rho_val)) Eq_vty Eq_cty
           (up_ren_ren _ _ _ (up_ren_ren _ _ _ Eq_val)) s1)
  | Force s0 =>
      congr_Force
        (compRenRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s0)
  | Hault s0 =>
      congr_Hault
        (compRenRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s0)
  | Err s0 =>
      congr_Err
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
  | Lam s0 s1 =>
      congr_Lam
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_comp (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (upRen_val_vty zeta_vty)
           (upRen_val_cty zeta_cty) (upRen_val_val zeta_val)
           (upRen_val_vty rho_vty) (upRen_val_cty rho_cty)
           (upRen_val_val rho_val) Eq_vty Eq_cty (up_ren_ren _ _ _ Eq_val) s1)
  | App s0 s1 =>
      congr_App
        (compRenRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s0)
        (compRenRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s1)
  | TLam s0 =>
      congr_TLam
        (compRenRen_comp (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_val xi_val) (upRen_vty_vty zeta_vty)
           (upRen_vty_cty zeta_cty) (upRen_vty_val zeta_val)
           (upRen_vty_vty rho_vty) (upRen_vty_cty rho_cty)
           (upRen_vty_val rho_val) (up_ren_ren _ _ _ Eq_vty) Eq_cty Eq_val s0)
  | TApp s0 s1 =>
      congr_TApp
        (compRenRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s0)
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
  | CLam s0 =>
      congr_CLam
        (compRenRen_comp (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_val xi_val) (upRen_cty_vty zeta_vty)
           (upRen_cty_cty zeta_cty) (upRen_cty_val zeta_val)
           (upRen_cty_vty rho_vty) (upRen_cty_cty rho_cty)
           (upRen_cty_val rho_val) Eq_vty (up_ren_ren _ _ _ Eq_cty) Eq_val s0)
  | CApp s0 s1 =>
      congr_CApp
        (compRenRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s0)
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
  end.

Lemma up_ren_subst_vty_val (xi : nat -> nat) (tau : nat -> val)
  (theta : nat -> val) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_vty_val tau) (upRen_vty_val xi) x = up_vty_val theta x.
Proof.
exact (fun n => ap (ren_val shift id id) (Eq n)).
Qed.

Lemma up_ren_subst_cty_val (xi : nat -> nat) (tau : nat -> val)
  (theta : nat -> val) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_cty_val tau) (upRen_cty_val xi) x = up_cty_val theta x.
Proof.
exact (fun n => ap (ren_val id shift id) (Eq n)).
Qed.

Lemma up_ren_subst_val_vty (xi : nat -> nat) (tau : nat -> vty)
  (theta : nat -> vty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_val_vty tau) (upRen_val_vty xi) x = up_val_vty theta x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma up_ren_subst_val_cty (xi : nat -> nat) (tau : nat -> cty)
  (theta : nat -> cty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_val_cty tau) (upRen_val_cty xi) x = up_val_cty theta x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma up_ren_subst_val_val (xi : nat -> nat) (tau : nat -> val)
  (theta : nat -> val) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_val_val tau) (upRen_val_val xi) x = up_val_val theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_val id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_val (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_val : nat -> val) (theta_vty : nat -> vty) (theta_cty : nat -> cty)
(theta_val : nat -> val)
(Eq_vty : forall x, funcomp tau_vty xi_vty x = theta_vty x)
(Eq_cty : forall x, funcomp tau_cty xi_cty x = theta_cty x)
(Eq_val : forall x, funcomp tau_val xi_val x = theta_val x) (s : val) {struct
 s} :
subst_val tau_vty tau_cty tau_val (ren_val xi_vty xi_cty xi_val s) =
subst_val theta_vty theta_cty theta_val s :=
  match s with
  | var_val s0 => Eq_val s0
  | VTrue => congr_VTrue
  | VFalse => congr_VFalse
  | VZ => congr_VZ
  | VS s0 =>
      congr_VS
        (compRenSubst_val xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
  | Pair s0 s1 =>
      congr_Pair
        (compRenSubst_val xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compRenSubst_val xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
  | Thunk s0 =>
      congr_Thunk
        (compRenSubst_comp xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
  end
with compRenSubst_comp (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_val : nat -> val) (theta_vty : nat -> vty) (theta_cty : nat -> cty)
(theta_val : nat -> val)
(Eq_vty : forall x, funcomp tau_vty xi_vty x = theta_vty x)
(Eq_cty : forall x, funcomp tau_cty xi_cty x = theta_cty x)
(Eq_val : forall x, funcomp tau_val xi_val x = theta_val x) (s : comp)
{struct s} :
subst_comp tau_vty tau_cty tau_val (ren_comp xi_vty xi_cty xi_val s) =
subst_comp theta_vty theta_cty theta_val s :=
  match s with
  | Hole => congr_Hole
  | Absurd s0 =>
      congr_Absurd
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
  | RecBool s0 s1 s2 =>
      congr_RecBool
        (compRenSubst_val xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compRenSubst_comp xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compRenSubst_comp xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s2)
  | RecNat s0 s1 s2 =>
      congr_RecNat
        (compRenSubst_val xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compRenSubst_comp xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compRenSubst_comp (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (up_val_vty tau_vty) (up_val_cty tau_cty)
           (up_val_val tau_val) (up_val_vty theta_vty) (up_val_cty theta_cty)
           (up_val_val theta_val) (up_ren_subst_val_vty _ _ _ Eq_vty)
           (up_ren_subst_val_cty _ _ _ Eq_cty)
           (up_ren_subst_val_val _ _ _ Eq_val) s2)
  | RecProd s0 s1 =>
      congr_RecProd
        (compRenSubst_val xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compRenSubst_comp (upRen_val_vty (upRen_val_vty xi_vty))
           (upRen_val_cty (upRen_val_cty xi_cty))
           (upRen_val_val (upRen_val_val xi_val))
           (up_val_vty (up_val_vty tau_vty))
           (up_val_cty (up_val_cty tau_cty))
           (up_val_val (up_val_val tau_val))
           (up_val_vty (up_val_vty theta_vty))
           (up_val_cty (up_val_cty theta_cty))
           (up_val_val (up_val_val theta_val))
           (up_ren_subst_val_vty _ _ _ (up_ren_subst_val_vty _ _ _ Eq_vty))
           (up_ren_subst_val_cty _ _ _ (up_ren_subst_val_cty _ _ _ Eq_cty))
           (up_ren_subst_val_val _ _ _ (up_ren_subst_val_val _ _ _ Eq_val))
           s1)
  | Force s0 =>
      congr_Force
        (compRenSubst_val xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
  | Hault s0 =>
      congr_Hault
        (compRenSubst_val xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
  | Err s0 =>
      congr_Err
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
  | Lam s0 s1 =>
      congr_Lam
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_comp (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (up_val_vty tau_vty) (up_val_cty tau_cty)
           (up_val_val tau_val) (up_val_vty theta_vty) (up_val_cty theta_cty)
           (up_val_val theta_val) (up_ren_subst_val_vty _ _ _ Eq_vty)
           (up_ren_subst_val_cty _ _ _ Eq_cty)
           (up_ren_subst_val_val _ _ _ Eq_val) s1)
  | App s0 s1 =>
      congr_App
        (compRenSubst_comp xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compRenSubst_val xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
  | TLam s0 =>
      congr_TLam
        (compRenSubst_comp (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_val xi_val) (up_vty_vty tau_vty) (up_vty_cty tau_cty)
           (up_vty_val tau_val) (up_vty_vty theta_vty) (up_vty_cty theta_cty)
           (up_vty_val theta_val) (up_ren_subst_vty_vty _ _ _ Eq_vty)
           (up_ren_subst_vty_cty _ _ _ Eq_cty)
           (up_ren_subst_vty_val _ _ _ Eq_val) s0)
  | TApp s0 s1 =>
      congr_TApp
        (compRenSubst_comp xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
  | CLam s0 =>
      congr_CLam
        (compRenSubst_comp (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_val xi_val) (up_cty_vty tau_vty) (up_cty_cty tau_cty)
           (up_cty_val tau_val) (up_cty_vty theta_vty) (up_cty_cty theta_cty)
           (up_cty_val theta_val) (up_ren_subst_cty_vty _ _ _ Eq_vty)
           (up_ren_subst_cty_cty _ _ _ Eq_cty)
           (up_ren_subst_cty_val _ _ _ Eq_val) s0)
  | CApp s0 s1 =>
      congr_CApp
        (compRenSubst_comp xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
  end.

Lemma up_subst_ren_vty_val (sigma : nat -> val) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) (theta : nat -> val)
  (Eq : forall x,
        funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma x = theta x) :
  forall x,
  funcomp
    (ren_val (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty)
       (upRen_vty_val zeta_val)) (up_vty_val sigma) x = up_vty_val theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_val shift id id (upRen_vty_vty zeta_vty)
            (upRen_vty_cty zeta_cty) (upRen_vty_val zeta_val)
            (funcomp shift zeta_vty) (funcomp id zeta_cty)
            (funcomp id zeta_val) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_val zeta_vty zeta_cty zeta_val shift id id
                  (funcomp shift zeta_vty) (funcomp id zeta_cty)
                  (funcomp id zeta_val) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_val shift id id) (Eq n)))).
Qed.

Lemma up_subst_ren_cty_val (sigma : nat -> val) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) (theta : nat -> val)
  (Eq : forall x,
        funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma x = theta x) :
  forall x,
  funcomp
    (ren_val (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty)
       (upRen_cty_val zeta_val)) (up_cty_val sigma) x = up_cty_val theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_val id shift id (upRen_cty_vty zeta_vty)
            (upRen_cty_cty zeta_cty) (upRen_cty_val zeta_val)
            (funcomp id zeta_vty) (funcomp shift zeta_cty)
            (funcomp id zeta_val) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_val zeta_vty zeta_cty zeta_val id shift id
                  (funcomp id zeta_vty) (funcomp shift zeta_cty)
                  (funcomp id zeta_val) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_val id shift id) (Eq n)))).
Qed.

Lemma up_subst_ren_val_vty (sigma : nat -> vty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> vty)
  (Eq : forall x, funcomp (ren_vty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_vty (upRen_val_vty zeta_vty) (upRen_val_cty zeta_cty))
    (up_val_vty sigma) x = up_val_vty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_vty id id (upRen_val_vty zeta_vty)
            (upRen_val_cty zeta_cty) (funcomp id zeta_vty)
            (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_vty zeta_vty zeta_cty id id (funcomp id zeta_vty)
                  (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
                  (sigma n))) (ap (ren_vty id id) (Eq n)))).
Qed.

Lemma up_subst_ren_val_cty (sigma : nat -> cty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> cty)
  (Eq : forall x, funcomp (ren_cty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_cty (upRen_val_vty zeta_vty) (upRen_val_cty zeta_cty))
    (up_val_cty sigma) x = up_val_cty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_cty id id (upRen_val_vty zeta_vty)
            (upRen_val_cty zeta_cty) (funcomp id zeta_vty)
            (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_cty zeta_vty zeta_cty id id (funcomp id zeta_vty)
                  (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
                  (sigma n))) (ap (ren_cty id id) (Eq n)))).
Qed.

Lemma up_subst_ren_val_val (sigma : nat -> val) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) (theta : nat -> val)
  (Eq : forall x,
        funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma x = theta x) :
  forall x,
  funcomp
    (ren_val (upRen_val_vty zeta_vty) (upRen_val_cty zeta_cty)
       (upRen_val_val zeta_val)) (up_val_val sigma) x = up_val_val theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_val id id shift (upRen_val_vty zeta_vty)
                (upRen_val_cty zeta_cty) (upRen_val_val zeta_val)
                (funcomp id zeta_vty) (funcomp id zeta_cty)
                (funcomp shift zeta_val) (fun x => eq_refl)
                (fun x => eq_refl) (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_val zeta_vty zeta_cty zeta_val id id shift
                      (funcomp id zeta_vty) (funcomp id zeta_cty)
                      (funcomp shift zeta_val) (fun x => eq_refl)
                      (fun x => eq_refl) (fun x => eq_refl) (sigma n')))
                (ap (ren_val id id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_val (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(zeta_val : nat -> nat) (theta_vty : nat -> vty) (theta_cty : nat -> cty)
(theta_val : nat -> val)
(Eq_vty : forall x,
          funcomp (ren_vty zeta_vty zeta_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (ren_cty zeta_vty zeta_cty) sigma_cty x = theta_cty x)
(Eq_val : forall x,
          funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma_val x =
          theta_val x) (s : val) {struct s} :
ren_val zeta_vty zeta_cty zeta_val
  (subst_val sigma_vty sigma_cty sigma_val s) =
subst_val theta_vty theta_cty theta_val s :=
  match s with
  | var_val s0 => Eq_val s0
  | VTrue => congr_VTrue
  | VFalse => congr_VFalse
  | VZ => congr_VZ
  | VS s0 =>
      congr_VS
        (compSubstRen_val sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
  | Pair s0 s1 =>
      congr_Pair
        (compSubstRen_val sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compSubstRen_val sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
  | Thunk s0 =>
      congr_Thunk
        (compSubstRen_comp sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
  end
with compSubstRen_comp (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(zeta_val : nat -> nat) (theta_vty : nat -> vty) (theta_cty : nat -> cty)
(theta_val : nat -> val)
(Eq_vty : forall x,
          funcomp (ren_vty zeta_vty zeta_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (ren_cty zeta_vty zeta_cty) sigma_cty x = theta_cty x)
(Eq_val : forall x,
          funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma_val x =
          theta_val x) (s : comp) {struct s} :
ren_comp zeta_vty zeta_cty zeta_val
  (subst_comp sigma_vty sigma_cty sigma_val s) =
subst_comp theta_vty theta_cty theta_val s :=
  match s with
  | Hole => congr_Hole
  | Absurd s0 =>
      congr_Absurd
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
  | RecBool s0 s1 s2 =>
      congr_RecBool
        (compSubstRen_val sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compSubstRen_comp sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compSubstRen_comp sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s2)
  | RecNat s0 s1 s2 =>
      congr_RecNat
        (compSubstRen_val sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compSubstRen_comp sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compSubstRen_comp (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (upRen_val_vty zeta_vty)
           (upRen_val_cty zeta_cty) (upRen_val_val zeta_val)
           (up_val_vty theta_vty) (up_val_cty theta_cty)
           (up_val_val theta_val) (up_subst_ren_val_vty _ _ _ _ Eq_vty)
           (up_subst_ren_val_cty _ _ _ _ Eq_cty)
           (up_subst_ren_val_val _ _ _ _ _ Eq_val) s2)
  | RecProd s0 s1 =>
      congr_RecProd
        (compSubstRen_val sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compSubstRen_comp (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (upRen_val_vty (upRen_val_vty zeta_vty))
           (upRen_val_cty (upRen_val_cty zeta_cty))
           (upRen_val_val (upRen_val_val zeta_val))
           (up_val_vty (up_val_vty theta_vty))
           (up_val_cty (up_val_cty theta_cty))
           (up_val_val (up_val_val theta_val))
           (up_subst_ren_val_vty _ _ _ _
              (up_subst_ren_val_vty _ _ _ _ Eq_vty))
           (up_subst_ren_val_cty _ _ _ _
              (up_subst_ren_val_cty _ _ _ _ Eq_cty))
           (up_subst_ren_val_val _ _ _ _ _
              (up_subst_ren_val_val _ _ _ _ _ Eq_val)) s1)
  | Force s0 =>
      congr_Force
        (compSubstRen_val sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
  | Hault s0 =>
      congr_Hault
        (compSubstRen_val sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
  | Err s0 =>
      congr_Err
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
  | Lam s0 s1 =>
      congr_Lam
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_comp (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (upRen_val_vty zeta_vty)
           (upRen_val_cty zeta_cty) (upRen_val_val zeta_val)
           (up_val_vty theta_vty) (up_val_cty theta_cty)
           (up_val_val theta_val) (up_subst_ren_val_vty _ _ _ _ Eq_vty)
           (up_subst_ren_val_cty _ _ _ _ Eq_cty)
           (up_subst_ren_val_val _ _ _ _ _ Eq_val) s1)
  | App s0 s1 =>
      congr_App
        (compSubstRen_comp sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compSubstRen_val sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
  | TLam s0 =>
      congr_TLam
        (compSubstRen_comp (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_val sigma_val) (upRen_vty_vty zeta_vty)
           (upRen_vty_cty zeta_cty) (upRen_vty_val zeta_val)
           (up_vty_vty theta_vty) (up_vty_cty theta_cty)
           (up_vty_val theta_val) (up_subst_ren_vty_vty _ _ _ _ Eq_vty)
           (up_subst_ren_vty_cty _ _ _ _ Eq_cty)
           (up_subst_ren_vty_val _ _ _ _ _ Eq_val) s0)
  | TApp s0 s1 =>
      congr_TApp
        (compSubstRen_comp sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  | CLam s0 =>
      congr_CLam
        (compSubstRen_comp (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_val sigma_val) (upRen_cty_vty zeta_vty)
           (upRen_cty_cty zeta_cty) (upRen_cty_val zeta_val)
           (up_cty_vty theta_vty) (up_cty_cty theta_cty)
           (up_cty_val theta_val) (up_subst_ren_cty_vty _ _ _ _ Eq_vty)
           (up_subst_ren_cty_cty _ _ _ _ Eq_cty)
           (up_subst_ren_cty_val _ _ _ _ _ Eq_val) s0)
  | CApp s0 s1 =>
      congr_CApp
        (compSubstRen_comp sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  end.

Lemma up_subst_subst_vty_val (sigma : nat -> val) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) (theta : nat -> val)
  (Eq : forall x,
        funcomp (subst_val tau_vty tau_cty tau_val) sigma x = theta x) :
  forall x,
  funcomp
    (subst_val (up_vty_vty tau_vty) (up_vty_cty tau_cty) (up_vty_val tau_val))
    (up_vty_val sigma) x = up_vty_val theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_val shift id id (up_vty_vty tau_vty)
            (up_vty_cty tau_cty) (up_vty_val tau_val)
            (funcomp (up_vty_vty tau_vty) shift)
            (funcomp (up_vty_cty tau_cty) id)
            (funcomp (up_vty_val tau_val) id) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_val tau_vty tau_cty tau_val shift id id
                  (funcomp (ren_vty shift id) tau_vty)
                  (funcomp (ren_cty shift id) tau_cty)
                  (funcomp (ren_val shift id id) tau_val) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_val shift id id) (Eq n)))).
Qed.

Lemma up_subst_subst_cty_val (sigma : nat -> val) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) (theta : nat -> val)
  (Eq : forall x,
        funcomp (subst_val tau_vty tau_cty tau_val) sigma x = theta x) :
  forall x,
  funcomp
    (subst_val (up_cty_vty tau_vty) (up_cty_cty tau_cty) (up_cty_val tau_val))
    (up_cty_val sigma) x = up_cty_val theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_val id shift id (up_cty_vty tau_vty)
            (up_cty_cty tau_cty) (up_cty_val tau_val)
            (funcomp (up_cty_vty tau_vty) id)
            (funcomp (up_cty_cty tau_cty) shift)
            (funcomp (up_cty_val tau_val) id) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_val tau_vty tau_cty tau_val id shift id
                  (funcomp (ren_vty id shift) tau_vty)
                  (funcomp (ren_cty id shift) tau_cty)
                  (funcomp (ren_val id shift id) tau_val) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_val id shift id) (Eq n)))).
Qed.

Lemma up_subst_subst_val_vty (sigma : nat -> vty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> vty)
  (Eq : forall x, funcomp (subst_vty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_vty (up_val_vty tau_vty) (up_val_cty tau_cty))
    (up_val_vty sigma) x = up_val_vty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_vty id id (up_val_vty tau_vty) (up_val_cty tau_cty)
            (funcomp (up_val_vty tau_vty) id)
            (funcomp (up_val_cty tau_cty) id) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_vty tau_vty tau_cty id id
                  (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n))) (ap (ren_vty id id) (Eq n)))).
Qed.

Lemma up_subst_subst_val_cty (sigma : nat -> cty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> cty)
  (Eq : forall x, funcomp (subst_cty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_cty (up_val_vty tau_vty) (up_val_cty tau_cty))
    (up_val_cty sigma) x = up_val_cty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_cty id id (up_val_vty tau_vty) (up_val_cty tau_cty)
            (funcomp (up_val_vty tau_vty) id)
            (funcomp (up_val_cty tau_cty) id) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_cty tau_vty tau_cty id id
                  (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n))) (ap (ren_cty id id) (Eq n)))).
Qed.

Lemma up_subst_subst_val_val (sigma : nat -> val) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) (theta : nat -> val)
  (Eq : forall x,
        funcomp (subst_val tau_vty tau_cty tau_val) sigma x = theta x) :
  forall x,
  funcomp
    (subst_val (up_val_vty tau_vty) (up_val_cty tau_cty) (up_val_val tau_val))
    (up_val_val sigma) x = up_val_val theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_val id id shift (up_val_vty tau_vty)
                (up_val_cty tau_cty) (up_val_val tau_val)
                (funcomp (up_val_vty tau_vty) id)
                (funcomp (up_val_cty tau_cty) id)
                (funcomp (up_val_val tau_val) shift) (fun x => eq_refl)
                (fun x => eq_refl) (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_val tau_vty tau_cty tau_val id id shift
                      (funcomp (ren_vty id id) tau_vty)
                      (funcomp (ren_cty id id) tau_cty)
                      (funcomp (ren_val id id shift) tau_val)
                      (fun x => eq_refl) (fun x => eq_refl)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_val id id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_val (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_val : nat -> val) (theta_vty : nat -> vty) (theta_cty : nat -> cty)
(theta_val : nat -> val)
(Eq_vty : forall x,
          funcomp (subst_vty tau_vty tau_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (subst_cty tau_vty tau_cty) sigma_cty x = theta_cty x)
(Eq_val : forall x,
          funcomp (subst_val tau_vty tau_cty tau_val) sigma_val x =
          theta_val x) (s : val) {struct s} :
subst_val tau_vty tau_cty tau_val (subst_val sigma_vty sigma_cty sigma_val s) =
subst_val theta_vty theta_cty theta_val s :=
  match s with
  | var_val s0 => Eq_val s0
  | VTrue => congr_VTrue
  | VFalse => congr_VFalse
  | VZ => congr_VZ
  | VS s0 =>
      congr_VS
        (compSubstSubst_val sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
  | Pair s0 s1 =>
      congr_Pair
        (compSubstSubst_val sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compSubstSubst_val sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
  | Thunk s0 =>
      congr_Thunk
        (compSubstSubst_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
  end
with compSubstSubst_comp (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_val : nat -> val) (theta_vty : nat -> vty) (theta_cty : nat -> cty)
(theta_val : nat -> val)
(Eq_vty : forall x,
          funcomp (subst_vty tau_vty tau_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (subst_cty tau_vty tau_cty) sigma_cty x = theta_cty x)
(Eq_val : forall x,
          funcomp (subst_val tau_vty tau_cty tau_val) sigma_val x =
          theta_val x) (s : comp) {struct s} :
subst_comp tau_vty tau_cty tau_val
  (subst_comp sigma_vty sigma_cty sigma_val s) =
subst_comp theta_vty theta_cty theta_val s :=
  match s with
  | Hole => congr_Hole
  | Absurd s0 =>
      congr_Absurd
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
  | RecBool s0 s1 s2 =>
      congr_RecBool
        (compSubstSubst_val sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compSubstSubst_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compSubstSubst_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s2)
  | RecNat s0 s1 s2 =>
      congr_RecNat
        (compSubstSubst_val sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compSubstSubst_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compSubstSubst_comp (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (up_val_vty tau_vty) (up_val_cty tau_cty)
           (up_val_val tau_val) (up_val_vty theta_vty) (up_val_cty theta_cty)
           (up_val_val theta_val) (up_subst_subst_val_vty _ _ _ _ Eq_vty)
           (up_subst_subst_val_cty _ _ _ _ Eq_cty)
           (up_subst_subst_val_val _ _ _ _ _ Eq_val) s2)
  | RecProd s0 s1 =>
      congr_RecProd
        (compSubstSubst_val sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compSubstSubst_comp (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (up_val_vty (up_val_vty tau_vty))
           (up_val_cty (up_val_cty tau_cty))
           (up_val_val (up_val_val tau_val))
           (up_val_vty (up_val_vty theta_vty))
           (up_val_cty (up_val_cty theta_cty))
           (up_val_val (up_val_val theta_val))
           (up_subst_subst_val_vty _ _ _ _
              (up_subst_subst_val_vty _ _ _ _ Eq_vty))
           (up_subst_subst_val_cty _ _ _ _
              (up_subst_subst_val_cty _ _ _ _ Eq_cty))
           (up_subst_subst_val_val _ _ _ _ _
              (up_subst_subst_val_val _ _ _ _ _ Eq_val)) s1)
  | Force s0 =>
      congr_Force
        (compSubstSubst_val sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
  | Hault s0 =>
      congr_Hault
        (compSubstSubst_val sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
  | Err s0 =>
      congr_Err
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
  | Lam s0 s1 =>
      congr_Lam
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_comp (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (up_val_vty tau_vty) (up_val_cty tau_cty)
           (up_val_val tau_val) (up_val_vty theta_vty) (up_val_cty theta_cty)
           (up_val_val theta_val) (up_subst_subst_val_vty _ _ _ _ Eq_vty)
           (up_subst_subst_val_cty _ _ _ _ Eq_cty)
           (up_subst_subst_val_val _ _ _ _ _ Eq_val) s1)
  | App s0 s1 =>
      congr_App
        (compSubstSubst_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compSubstSubst_val sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
  | TLam s0 =>
      congr_TLam
        (compSubstSubst_comp (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_val sigma_val) (up_vty_vty tau_vty) (up_vty_cty tau_cty)
           (up_vty_val tau_val) (up_vty_vty theta_vty) (up_vty_cty theta_cty)
           (up_vty_val theta_val) (up_subst_subst_vty_vty _ _ _ _ Eq_vty)
           (up_subst_subst_vty_cty _ _ _ _ Eq_cty)
           (up_subst_subst_vty_val _ _ _ _ _ Eq_val) s0)
  | TApp s0 s1 =>
      congr_TApp
        (compSubstSubst_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  | CLam s0 =>
      congr_CLam
        (compSubstSubst_comp (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_val sigma_val) (up_cty_vty tau_vty) (up_cty_cty tau_cty)
           (up_cty_val tau_val) (up_cty_vty theta_vty) (up_cty_cty theta_cty)
           (up_cty_val theta_val) (up_subst_subst_cty_vty _ _ _ _ Eq_vty)
           (up_subst_subst_cty_cty _ _ _ _ Eq_cty)
           (up_subst_subst_cty_val _ _ _ _ _ Eq_val) s0)
  | CApp s0 s1 =>
      congr_CApp
        (compSubstSubst_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s0)
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  end.

Lemma renRen_val (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_val : nat -> nat) (s : val) :
  ren_val zeta_vty zeta_cty zeta_val (ren_val xi_vty xi_cty xi_val s) =
  ren_val (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)
    (funcomp zeta_val xi_val) s.
Proof.
exact (compRenRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renRen'_val_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_val : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_val zeta_vty zeta_cty zeta_val)
       (ren_val xi_vty xi_cty xi_val))
    (ren_val (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)
       (funcomp zeta_val xi_val)).
Proof.
exact (fun s =>
       compRenRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renRen_comp (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_val : nat -> nat) (s : comp) :
  ren_comp zeta_vty zeta_cty zeta_val (ren_comp xi_vty xi_cty xi_val s) =
  ren_comp (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)
    (funcomp zeta_val xi_val) s.
Proof.
exact (compRenRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renRen'_comp_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_val : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_comp zeta_vty zeta_cty zeta_val)
       (ren_comp xi_vty xi_cty xi_val))
    (ren_comp (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)
       (funcomp zeta_val xi_val)).
Proof.
exact (fun s =>
       compRenRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renSubst_val (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
  (tau_val : nat -> val) (s : val) :
  subst_val tau_vty tau_cty tau_val (ren_val xi_vty xi_cty xi_val s) =
  subst_val (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)
    (funcomp tau_val xi_val) s.
Proof.
exact (compRenSubst_val xi_vty xi_cty xi_val tau_vty tau_cty tau_val _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renSubst_val_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
  (tau_val : nat -> val) :
  pointwise_relation _ eq
    (funcomp (subst_val tau_vty tau_cty tau_val)
       (ren_val xi_vty xi_cty xi_val))
    (subst_val (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)
       (funcomp tau_val xi_val)).
Proof.
exact (fun s =>
       compRenSubst_val xi_vty xi_cty xi_val tau_vty tau_cty tau_val _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renSubst_comp (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
  (tau_val : nat -> val) (s : comp) :
  subst_comp tau_vty tau_cty tau_val (ren_comp xi_vty xi_cty xi_val s) =
  subst_comp (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)
    (funcomp tau_val xi_val) s.
Proof.
exact (compRenSubst_comp xi_vty xi_cty xi_val tau_vty tau_cty tau_val _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renSubst_comp_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
  (tau_val : nat -> val) :
  pointwise_relation _ eq
    (funcomp (subst_comp tau_vty tau_cty tau_val)
       (ren_comp xi_vty xi_cty xi_val))
    (subst_comp (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)
       (funcomp tau_val xi_val)).
Proof.
exact (fun s =>
       compRenSubst_comp xi_vty xi_cty xi_val tau_vty tau_cty tau_val _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_val (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_val : nat -> val) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_val : nat -> nat) (s : val) :
  ren_val zeta_vty zeta_cty zeta_val
    (subst_val sigma_vty sigma_cty sigma_val s) =
  subst_val (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
    (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)
    (funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma_val) s.
Proof.
exact (compSubstRen_val sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
         zeta_val _ _ _ (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma substRen_val_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (sigma_val : nat -> val) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_val zeta_vty zeta_cty zeta_val)
       (subst_val sigma_vty sigma_cty sigma_val))
    (subst_val (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
       (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)
       (funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma_val)).
Proof.
exact (fun s =>
       compSubstRen_val sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
         zeta_val _ _ _ (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma substRen_comp (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_val : nat -> val) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_val : nat -> nat) (s : comp) :
  ren_comp zeta_vty zeta_cty zeta_val
    (subst_comp sigma_vty sigma_cty sigma_val s) =
  subst_comp (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
    (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)
    (funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma_val) s.
Proof.
exact (compSubstRen_comp sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
         zeta_val _ _ _ (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma substRen_comp_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (sigma_val : nat -> val) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_comp zeta_vty zeta_cty zeta_val)
       (subst_comp sigma_vty sigma_cty sigma_val))
    (subst_comp (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
       (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)
       (funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma_val)).
Proof.
exact (fun s =>
       compSubstRen_comp sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
         zeta_val _ _ _ (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma substSubst_val (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_val : nat -> val) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
  (tau_val : nat -> val) (s : val) :
  subst_val tau_vty tau_cty tau_val
    (subst_val sigma_vty sigma_cty sigma_val s) =
  subst_val (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
    (funcomp (subst_cty tau_vty tau_cty) sigma_cty)
    (funcomp (subst_val tau_vty tau_cty tau_val) sigma_val) s.
Proof.
exact (compSubstSubst_val sigma_vty sigma_cty sigma_val tau_vty tau_cty
         tau_val _ _ _ (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma substSubst_val_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (sigma_val : nat -> val) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) :
  pointwise_relation _ eq
    (funcomp (subst_val tau_vty tau_cty tau_val)
       (subst_val sigma_vty sigma_cty sigma_val))
    (subst_val (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
       (funcomp (subst_cty tau_vty tau_cty) sigma_cty)
       (funcomp (subst_val tau_vty tau_cty tau_val) sigma_val)).
Proof.
exact (fun s =>
       compSubstSubst_val sigma_vty sigma_cty sigma_val tau_vty tau_cty
         tau_val _ _ _ (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma substSubst_comp (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_val : nat -> val) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
  (tau_val : nat -> val) (s : comp) :
  subst_comp tau_vty tau_cty tau_val
    (subst_comp sigma_vty sigma_cty sigma_val s) =
  subst_comp (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
    (funcomp (subst_cty tau_vty tau_cty) sigma_cty)
    (funcomp (subst_val tau_vty tau_cty tau_val) sigma_val) s.
Proof.
exact (compSubstSubst_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty
         tau_val _ _ _ (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma substSubst_comp_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (sigma_val : nat -> val) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) :
  pointwise_relation _ eq
    (funcomp (subst_comp tau_vty tau_cty tau_val)
       (subst_comp sigma_vty sigma_cty sigma_val))
    (subst_comp (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
       (funcomp (subst_cty tau_vty tau_cty) sigma_cty)
       (funcomp (subst_val tau_vty tau_cty tau_val) sigma_val)).
Proof.
exact (fun s =>
       compSubstSubst_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty
         tau_val _ _ _ (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_vty_val (xi : nat -> nat) (sigma : nat -> val)
  (Eq : forall x, funcomp (var_val) xi x = sigma x) :
  forall x, funcomp (var_val) (upRen_vty_val xi) x = up_vty_val sigma x.
Proof.
exact (fun n => ap (ren_val shift id id) (Eq n)).
Qed.

Lemma rinstInst_up_cty_val (xi : nat -> nat) (sigma : nat -> val)
  (Eq : forall x, funcomp (var_val) xi x = sigma x) :
  forall x, funcomp (var_val) (upRen_cty_val xi) x = up_cty_val sigma x.
Proof.
exact (fun n => ap (ren_val id shift id) (Eq n)).
Qed.

Lemma rinstInst_up_val_vty (xi : nat -> nat) (sigma : nat -> vty)
  (Eq : forall x, funcomp (var_vty) xi x = sigma x) :
  forall x, funcomp (var_vty) (upRen_val_vty xi) x = up_val_vty sigma x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma rinstInst_up_val_cty (xi : nat -> nat) (sigma : nat -> cty)
  (Eq : forall x, funcomp (var_cty) xi x = sigma x) :
  forall x, funcomp (var_cty) (upRen_val_cty xi) x = up_val_cty sigma x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma rinstInst_up_val_val (xi : nat -> nat) (sigma : nat -> val)
  (Eq : forall x, funcomp (var_val) xi x = sigma x) :
  forall x, funcomp (var_val) (upRen_val_val xi) x = up_val_val sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_val id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_val (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val)
(Eq_vty : forall x, funcomp (var_vty) xi_vty x = sigma_vty x)
(Eq_cty : forall x, funcomp (var_cty) xi_cty x = sigma_cty x)
(Eq_val : forall x, funcomp (var_val) xi_val x = sigma_val x) (s : val)
{struct s} :
ren_val xi_vty xi_cty xi_val s = subst_val sigma_vty sigma_cty sigma_val s :=
  match s with
  | var_val s0 => Eq_val s0
  | VTrue => congr_VTrue
  | VFalse => congr_VFalse
  | VZ => congr_VZ
  | VS s0 =>
      congr_VS
        (rinst_inst_val xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s0)
  | Pair s0 s1 =>
      congr_Pair
        (rinst_inst_val xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s0)
        (rinst_inst_val xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s1)
  | Thunk s0 =>
      congr_Thunk
        (rinst_inst_comp xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s0)
  end
with rinst_inst_comp (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val)
(Eq_vty : forall x, funcomp (var_vty) xi_vty x = sigma_vty x)
(Eq_cty : forall x, funcomp (var_cty) xi_cty x = sigma_cty x)
(Eq_val : forall x, funcomp (var_val) xi_val x = sigma_val x) (s : comp)
{struct s} :
ren_comp xi_vty xi_cty xi_val s = subst_comp sigma_vty sigma_cty sigma_val s
:=
  match s with
  | Hole => congr_Hole
  | Absurd s0 =>
      congr_Absurd
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
  | RecBool s0 s1 s2 =>
      congr_RecBool
        (rinst_inst_val xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s0)
        (rinst_inst_comp xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s1)
        (rinst_inst_comp xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s2)
  | RecNat s0 s1 s2 =>
      congr_RecNat
        (rinst_inst_val xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s0)
        (rinst_inst_comp xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s1)
        (rinst_inst_comp (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (up_val_vty sigma_vty)
           (up_val_cty sigma_cty) (up_val_val sigma_val)
           (rinstInst_up_val_vty _ _ Eq_vty)
           (rinstInst_up_val_cty _ _ Eq_cty)
           (rinstInst_up_val_val _ _ Eq_val) s2)
  | RecProd s0 s1 =>
      congr_RecProd
        (rinst_inst_val xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s0)
        (rinst_inst_comp (upRen_val_vty (upRen_val_vty xi_vty))
           (upRen_val_cty (upRen_val_cty xi_cty))
           (upRen_val_val (upRen_val_val xi_val))
           (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (rinstInst_up_val_vty _ _ (rinstInst_up_val_vty _ _ Eq_vty))
           (rinstInst_up_val_cty _ _ (rinstInst_up_val_cty _ _ Eq_cty))
           (rinstInst_up_val_val _ _ (rinstInst_up_val_val _ _ Eq_val)) s1)
  | Force s0 =>
      congr_Force
        (rinst_inst_val xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s0)
  | Hault s0 =>
      congr_Hault
        (rinst_inst_val xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s0)
  | Err s0 =>
      congr_Err
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
  | Lam s0 s1 =>
      congr_Lam
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_comp (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (up_val_vty sigma_vty)
           (up_val_cty sigma_cty) (up_val_val sigma_val)
           (rinstInst_up_val_vty _ _ Eq_vty)
           (rinstInst_up_val_cty _ _ Eq_cty)
           (rinstInst_up_val_val _ _ Eq_val) s1)
  | App s0 s1 =>
      congr_App
        (rinst_inst_comp xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s0)
        (rinst_inst_val xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s1)
  | TLam s0 =>
      congr_TLam
        (rinst_inst_comp (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_val xi_val) (up_vty_vty sigma_vty)
           (up_vty_cty sigma_cty) (up_vty_val sigma_val)
           (rinstInst_up_vty_vty _ _ Eq_vty)
           (rinstInst_up_vty_cty _ _ Eq_cty)
           (rinstInst_up_vty_val _ _ Eq_val) s0)
  | TApp s0 s1 =>
      congr_TApp
        (rinst_inst_comp xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s0)
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  | CLam s0 =>
      congr_CLam
        (rinst_inst_comp (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_val xi_val) (up_cty_vty sigma_vty)
           (up_cty_cty sigma_cty) (up_cty_val sigma_val)
           (rinstInst_up_cty_vty _ _ Eq_vty)
           (rinstInst_up_cty_cty _ _ Eq_cty)
           (rinstInst_up_cty_val _ _ Eq_val) s0)
  | CApp s0 s1 =>
      congr_CApp
        (rinst_inst_comp xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s0)
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  end.

Lemma rinstInst'_val (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (s : val) :
  ren_val xi_vty xi_cty xi_val s =
  subst_val (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)
    (funcomp (var_val) xi_val) s.
Proof.
exact (rinst_inst_val xi_vty xi_cty xi_val _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_val_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) :
  pointwise_relation _ eq (ren_val xi_vty xi_cty xi_val)
    (subst_val (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)
       (funcomp (var_val) xi_val)).
Proof.
exact (fun s =>
       rinst_inst_val xi_vty xi_cty xi_val _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_comp (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (s : comp) :
  ren_comp xi_vty xi_cty xi_val s =
  subst_comp (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)
    (funcomp (var_val) xi_val) s.
Proof.
exact (rinst_inst_comp xi_vty xi_cty xi_val _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_comp_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) :
  pointwise_relation _ eq (ren_comp xi_vty xi_cty xi_val)
    (subst_comp (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)
       (funcomp (var_val) xi_val)).
Proof.
exact (fun s =>
       rinst_inst_comp xi_vty xi_cty xi_val _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_val (s : val) : subst_val (var_vty) (var_cty) (var_val) s = s.
Proof.
exact (idSubst_val (var_vty) (var_cty) (var_val) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_val_pointwise :
  pointwise_relation _ eq (subst_val (var_vty) (var_cty) (var_val)) id.
Proof.
exact (fun s =>
       idSubst_val (var_vty) (var_cty) (var_val) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_comp (s : comp) :
  subst_comp (var_vty) (var_cty) (var_val) s = s.
Proof.
exact (idSubst_comp (var_vty) (var_cty) (var_val) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_comp_pointwise :
  pointwise_relation _ eq (subst_comp (var_vty) (var_cty) (var_val)) id.
Proof.
exact (fun s =>
       idSubst_comp (var_vty) (var_cty) (var_val) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_val (s : val) : ren_val id id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_val s) (rinstInst'_val id id id s)).
Qed.

Lemma rinstId'_val_pointwise : pointwise_relation _ eq (@ren_val id id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_val s) (rinstInst'_val id id id s)).
Qed.

Lemma rinstId'_comp (s : comp) : ren_comp id id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_comp s)
         (rinstInst'_comp id id id s)).
Qed.

Lemma rinstId'_comp_pointwise :
  pointwise_relation _ eq (@ren_comp id id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_comp s)
         (rinstInst'_comp id id id s)).
Qed.

Lemma varL'_val (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_val : nat -> val) (x : nat) :
  subst_val sigma_vty sigma_cty sigma_val (var_val x) = sigma_val x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_val_pointwise (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_val : nat -> val) :
  pointwise_relation _ eq
    (funcomp (subst_val sigma_vty sigma_cty sigma_val) (var_val)) sigma_val.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_val (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (x : nat) :
  ren_val xi_vty xi_cty xi_val (var_val x) = var_val (xi_val x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_val_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_val xi_vty xi_cty xi_val) (var_val))
    (funcomp (var_val) xi_val).
Proof.
exact (fun x => eq_refl).
Qed.

Inductive vrel : Type :=
  | var_vrel : nat -> vrel
  | VComp : vty -> vty -> prop -> vrel
with crel : Type :=
  | var_crel : nat -> crel
  | CComp : cty -> cty -> prop -> crel
with prop : Type :=
  | PFalse : prop
  | PAnd : prop -> prop -> prop
  | POr : prop -> prop -> prop
  | PImp : prop -> prop -> prop
  | PEqV : vty -> val -> val -> prop
  | PEqC : cty -> comp -> comp -> prop
  | PRelV : vrel -> val -> val -> prop
  | PRelC : crel -> comp -> comp -> prop
  | PAllV : vty -> prop -> prop
  | PExV : vty -> prop -> prop
  | PAllT : prop -> prop
  | PExT : prop -> prop
  | PAllCT : prop -> prop
  | PExCT : prop -> prop
  | PAllR : vty -> vty -> prop -> prop
  | PExR : vty -> vty -> prop -> prop
  | PAllCR : cty -> cty -> prop -> prop
  | PExCR : cty -> cty -> prop -> prop.

Lemma congr_VComp {s0 : vty} {s1 : vty} {s2 : prop} {t0 : vty} {t1 : vty}
  {t2 : prop} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  VComp s0 s1 s2 = VComp t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => VComp x s1 s2) H0))
            (ap (fun x => VComp t0 x s2) H1))
         (ap (fun x => VComp t0 t1 x) H2)).
Qed.

Lemma congr_CComp {s0 : cty} {s1 : cty} {s2 : prop} {t0 : cty} {t1 : cty}
  {t2 : prop} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  CComp s0 s1 s2 = CComp t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => CComp x s1 s2) H0))
            (ap (fun x => CComp t0 x s2) H1))
         (ap (fun x => CComp t0 t1 x) H2)).
Qed.

Lemma congr_PFalse : PFalse = PFalse.
Proof.
exact (eq_refl).
Qed.

Lemma congr_PAnd {s0 : prop} {s1 : prop} {t0 : prop} {t1 : prop}
  (H0 : s0 = t0) (H1 : s1 = t1) : PAnd s0 s1 = PAnd t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => PAnd x s1) H0))
         (ap (fun x => PAnd t0 x) H1)).
Qed.

Lemma congr_POr {s0 : prop} {s1 : prop} {t0 : prop} {t1 : prop}
  (H0 : s0 = t0) (H1 : s1 = t1) : POr s0 s1 = POr t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => POr x s1) H0))
         (ap (fun x => POr t0 x) H1)).
Qed.

Lemma congr_PImp {s0 : prop} {s1 : prop} {t0 : prop} {t1 : prop}
  (H0 : s0 = t0) (H1 : s1 = t1) : PImp s0 s1 = PImp t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => PImp x s1) H0))
         (ap (fun x => PImp t0 x) H1)).
Qed.

Lemma congr_PEqV {s0 : vty} {s1 : val} {s2 : val} {t0 : vty} {t1 : val}
  {t2 : val} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  PEqV s0 s1 s2 = PEqV t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => PEqV x s1 s2) H0))
            (ap (fun x => PEqV t0 x s2) H1)) (ap (fun x => PEqV t0 t1 x) H2)).
Qed.

Lemma congr_PEqC {s0 : cty} {s1 : comp} {s2 : comp} {t0 : cty} {t1 : comp}
  {t2 : comp} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  PEqC s0 s1 s2 = PEqC t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => PEqC x s1 s2) H0))
            (ap (fun x => PEqC t0 x s2) H1)) (ap (fun x => PEqC t0 t1 x) H2)).
Qed.

Lemma congr_PRelV {s0 : vrel} {s1 : val} {s2 : val} {t0 : vrel} {t1 : val}
  {t2 : val} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  PRelV s0 s1 s2 = PRelV t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => PRelV x s1 s2) H0))
            (ap (fun x => PRelV t0 x s2) H1))
         (ap (fun x => PRelV t0 t1 x) H2)).
Qed.

Lemma congr_PRelC {s0 : crel} {s1 : comp} {s2 : comp} {t0 : crel} {t1 : comp}
  {t2 : comp} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  PRelC s0 s1 s2 = PRelC t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => PRelC x s1 s2) H0))
            (ap (fun x => PRelC t0 x s2) H1))
         (ap (fun x => PRelC t0 t1 x) H2)).
Qed.

Lemma congr_PAllV {s0 : vty} {s1 : prop} {t0 : vty} {t1 : prop}
  (H0 : s0 = t0) (H1 : s1 = t1) : PAllV s0 s1 = PAllV t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => PAllV x s1) H0))
         (ap (fun x => PAllV t0 x) H1)).
Qed.

Lemma congr_PExV {s0 : vty} {s1 : prop} {t0 : vty} {t1 : prop} (H0 : s0 = t0)
  (H1 : s1 = t1) : PExV s0 s1 = PExV t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => PExV x s1) H0))
         (ap (fun x => PExV t0 x) H1)).
Qed.

Lemma congr_PAllT {s0 : prop} {t0 : prop} (H0 : s0 = t0) :
  PAllT s0 = PAllT t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => PAllT x) H0)).
Qed.

Lemma congr_PExT {s0 : prop} {t0 : prop} (H0 : s0 = t0) : PExT s0 = PExT t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => PExT x) H0)).
Qed.

Lemma congr_PAllCT {s0 : prop} {t0 : prop} (H0 : s0 = t0) :
  PAllCT s0 = PAllCT t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => PAllCT x) H0)).
Qed.

Lemma congr_PExCT {s0 : prop} {t0 : prop} (H0 : s0 = t0) :
  PExCT s0 = PExCT t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => PExCT x) H0)).
Qed.

Lemma congr_PAllR {s0 : vty} {s1 : vty} {s2 : prop} {t0 : vty} {t1 : vty}
  {t2 : prop} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  PAllR s0 s1 s2 = PAllR t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => PAllR x s1 s2) H0))
            (ap (fun x => PAllR t0 x s2) H1))
         (ap (fun x => PAllR t0 t1 x) H2)).
Qed.

Lemma congr_PExR {s0 : vty} {s1 : vty} {s2 : prop} {t0 : vty} {t1 : vty}
  {t2 : prop} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  PExR s0 s1 s2 = PExR t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => PExR x s1 s2) H0))
            (ap (fun x => PExR t0 x s2) H1)) (ap (fun x => PExR t0 t1 x) H2)).
Qed.

Lemma congr_PAllCR {s0 : cty} {s1 : cty} {s2 : prop} {t0 : cty} {t1 : cty}
  {t2 : prop} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  PAllCR s0 s1 s2 = PAllCR t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => PAllCR x s1 s2) H0))
            (ap (fun x => PAllCR t0 x s2) H1))
         (ap (fun x => PAllCR t0 t1 x) H2)).
Qed.

Lemma congr_PExCR {s0 : cty} {s1 : cty} {s2 : prop} {t0 : cty} {t1 : cty}
  {t2 : prop} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  PExCR s0 s1 s2 = PExCR t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => PExCR x s1 s2) H0))
            (ap (fun x => PExCR t0 x s2) H1))
         (ap (fun x => PExCR t0 t1 x) H2)).
Qed.

Lemma upRen_vty_vrel (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_vty_crel (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_cty_vrel (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_cty_crel (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_val_vrel (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_val_crel (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_vrel_vty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_vrel_cty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_vrel_val (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_vrel_vrel (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Lemma upRen_vrel_crel (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_crel_vty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_crel_cty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_crel_val (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_crel_vrel (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_crel_crel (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_vrel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
(s : vrel) {struct s} : vrel :=
  match s with
  | var_vrel s0 => var_vrel (xi_vrel s0)
  | VComp s0 s1 s2 =>
      VComp (ren_vty xi_vty xi_cty s0) (ren_vty xi_vty xi_cty s1)
        (ren_prop (upRen_val_vty (upRen_val_vty xi_vty))
           (upRen_val_cty (upRen_val_cty xi_cty))
           (upRen_val_val (upRen_val_val xi_val))
           (upRen_val_vrel (upRen_val_vrel xi_vrel))
           (upRen_val_crel (upRen_val_crel xi_crel)) s2)
  end
with ren_crel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
(s : crel) {struct s} : crel :=
  match s with
  | var_crel s0 => var_crel (xi_crel s0)
  | CComp s0 s1 s2 =>
      CComp (ren_cty xi_vty xi_cty s0) (ren_cty xi_vty xi_cty s1)
        (ren_prop (upRen_val_vty (upRen_val_vty xi_vty))
           (upRen_val_cty (upRen_val_cty xi_cty))
           (upRen_val_val (upRen_val_val xi_val))
           (upRen_val_vrel (upRen_val_vrel xi_vrel))
           (upRen_val_crel (upRen_val_crel xi_crel)) s2)
  end
with ren_prop (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
(s : prop) {struct s} : prop :=
  match s with
  | PFalse => PFalse
  | PAnd s0 s1 =>
      PAnd (ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel s0)
        (ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel s1)
  | POr s0 s1 =>
      POr (ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel s0)
        (ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel s1)
  | PImp s0 s1 =>
      PImp (ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel s0)
        (ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel s1)
  | PEqV s0 s1 s2 =>
      PEqV (ren_vty xi_vty xi_cty s0) (ren_val xi_vty xi_cty xi_val s1)
        (ren_val xi_vty xi_cty xi_val s2)
  | PEqC s0 s1 s2 =>
      PEqC (ren_cty xi_vty xi_cty s0) (ren_comp xi_vty xi_cty xi_val s1)
        (ren_comp xi_vty xi_cty xi_val s2)
  | PRelV s0 s1 s2 =>
      PRelV (ren_vrel xi_vty xi_cty xi_val xi_vrel xi_crel s0)
        (ren_val xi_vty xi_cty xi_val s1) (ren_val xi_vty xi_cty xi_val s2)
  | PRelC s0 s1 s2 =>
      PRelC (ren_crel xi_vty xi_cty xi_val xi_vrel xi_crel s0)
        (ren_comp xi_vty xi_cty xi_val s1) (ren_comp xi_vty xi_cty xi_val s2)
  | PAllV s0 s1 =>
      PAllV (ren_vty xi_vty xi_cty s0)
        (ren_prop (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (upRen_val_vrel xi_vrel)
           (upRen_val_crel xi_crel) s1)
  | PExV s0 s1 =>
      PExV (ren_vty xi_vty xi_cty s0)
        (ren_prop (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (upRen_val_vrel xi_vrel)
           (upRen_val_crel xi_crel) s1)
  | PAllT s0 =>
      PAllT
        (ren_prop (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_val xi_val) (upRen_vty_vrel xi_vrel)
           (upRen_vty_crel xi_crel) s0)
  | PExT s0 =>
      PExT
        (ren_prop (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_val xi_val) (upRen_vty_vrel xi_vrel)
           (upRen_vty_crel xi_crel) s0)
  | PAllCT s0 =>
      PAllCT
        (ren_prop (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_val xi_val) (upRen_cty_vrel xi_vrel)
           (upRen_cty_crel xi_crel) s0)
  | PExCT s0 =>
      PExCT
        (ren_prop (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_val xi_val) (upRen_cty_vrel xi_vrel)
           (upRen_cty_crel xi_crel) s0)
  | PAllR s0 s1 s2 =>
      PAllR (ren_vty xi_vty xi_cty s0) (ren_vty xi_vty xi_cty s1)
        (ren_prop (upRen_vrel_vty xi_vty) (upRen_vrel_cty xi_cty)
           (upRen_vrel_val xi_val) (upRen_vrel_vrel xi_vrel)
           (upRen_vrel_crel xi_crel) s2)
  | PExR s0 s1 s2 =>
      PExR (ren_vty xi_vty xi_cty s0) (ren_vty xi_vty xi_cty s1)
        (ren_prop (upRen_vrel_vty xi_vty) (upRen_vrel_cty xi_cty)
           (upRen_vrel_val xi_val) (upRen_vrel_vrel xi_vrel)
           (upRen_vrel_crel xi_crel) s2)
  | PAllCR s0 s1 s2 =>
      PAllCR (ren_cty xi_vty xi_cty s0) (ren_cty xi_vty xi_cty s1)
        (ren_prop (upRen_crel_vty xi_vty) (upRen_crel_cty xi_cty)
           (upRen_crel_val xi_val) (upRen_crel_vrel xi_vrel)
           (upRen_crel_crel xi_crel) s2)
  | PExCR s0 s1 s2 =>
      PExCR (ren_cty xi_vty xi_cty s0) (ren_cty xi_vty xi_cty s1)
        (ren_prop (upRen_crel_vty xi_vty) (upRen_crel_cty xi_cty)
           (upRen_crel_val xi_val) (upRen_crel_vrel xi_vrel)
           (upRen_crel_crel xi_crel) s2)
  end.

Lemma up_vty_vrel (sigma : nat -> vrel) : nat -> vrel.
Proof.
exact (funcomp (ren_vrel shift id id id id) sigma).
Defined.

Lemma up_vty_crel (sigma : nat -> crel) : nat -> crel.
Proof.
exact (funcomp (ren_crel shift id id id id) sigma).
Defined.

Lemma up_cty_vrel (sigma : nat -> vrel) : nat -> vrel.
Proof.
exact (funcomp (ren_vrel id shift id id id) sigma).
Defined.

Lemma up_cty_crel (sigma : nat -> crel) : nat -> crel.
Proof.
exact (funcomp (ren_crel id shift id id id) sigma).
Defined.

Lemma up_val_vrel (sigma : nat -> vrel) : nat -> vrel.
Proof.
exact (funcomp (ren_vrel id id shift id id) sigma).
Defined.

Lemma up_val_crel (sigma : nat -> crel) : nat -> crel.
Proof.
exact (funcomp (ren_crel id id shift id id) sigma).
Defined.

Lemma up_vrel_vty (sigma : nat -> vty) : nat -> vty.
Proof.
exact (funcomp (ren_vty id id) sigma).
Defined.

Lemma up_vrel_cty (sigma : nat -> cty) : nat -> cty.
Proof.
exact (funcomp (ren_cty id id) sigma).
Defined.

Lemma up_vrel_val (sigma : nat -> val) : nat -> val.
Proof.
exact (funcomp (ren_val id id id) sigma).
Defined.

Lemma up_vrel_vrel (sigma : nat -> vrel) : nat -> vrel.
Proof.
exact (scons (var_vrel var_zero) (funcomp (ren_vrel id id id shift id) sigma)).
Defined.

Lemma up_vrel_crel (sigma : nat -> crel) : nat -> crel.
Proof.
exact (funcomp (ren_crel id id id shift id) sigma).
Defined.

Lemma up_crel_vty (sigma : nat -> vty) : nat -> vty.
Proof.
exact (funcomp (ren_vty id id) sigma).
Defined.

Lemma up_crel_cty (sigma : nat -> cty) : nat -> cty.
Proof.
exact (funcomp (ren_cty id id) sigma).
Defined.

Lemma up_crel_val (sigma : nat -> val) : nat -> val.
Proof.
exact (funcomp (ren_val id id id) sigma).
Defined.

Lemma up_crel_vrel (sigma : nat -> vrel) : nat -> vrel.
Proof.
exact (funcomp (ren_vrel id id id id shift) sigma).
Defined.

Lemma up_crel_crel (sigma : nat -> crel) : nat -> crel.
Proof.
exact (scons (var_crel var_zero) (funcomp (ren_crel id id id id shift) sigma)).
Defined.

Fixpoint subst_vrel (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
(sigma_crel : nat -> crel) (s : vrel) {struct s} : vrel :=
  match s with
  | var_vrel s0 => sigma_vrel s0
  | VComp s0 s1 s2 =>
      VComp (subst_vty sigma_vty sigma_cty s0)
        (subst_vty sigma_vty sigma_cty s1)
        (subst_prop (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (up_val_vrel (up_val_vrel sigma_vrel))
           (up_val_crel (up_val_crel sigma_crel)) s2)
  end
with subst_crel (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
(sigma_crel : nat -> crel) (s : crel) {struct s} : crel :=
  match s with
  | var_crel s0 => sigma_crel s0
  | CComp s0 s1 s2 =>
      CComp (subst_cty sigma_vty sigma_cty s0)
        (subst_cty sigma_vty sigma_cty s1)
        (subst_prop (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (up_val_vrel (up_val_vrel sigma_vrel))
           (up_val_crel (up_val_crel sigma_crel)) s2)
  end
with subst_prop (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
(sigma_crel : nat -> crel) (s : prop) {struct s} : prop :=
  match s with
  | PFalse => PFalse
  | PAnd s0 s1 =>
      PAnd
        (subst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s0)
        (subst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s1)
  | POr s0 s1 =>
      POr (subst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s0)
        (subst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s1)
  | PImp s0 s1 =>
      PImp
        (subst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s0)
        (subst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s1)
  | PEqV s0 s1 s2 =>
      PEqV (subst_vty sigma_vty sigma_cty s0)
        (subst_val sigma_vty sigma_cty sigma_val s1)
        (subst_val sigma_vty sigma_cty sigma_val s2)
  | PEqC s0 s1 s2 =>
      PEqC (subst_cty sigma_vty sigma_cty s0)
        (subst_comp sigma_vty sigma_cty sigma_val s1)
        (subst_comp sigma_vty sigma_cty sigma_val s2)
  | PRelV s0 s1 s2 =>
      PRelV
        (subst_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s0)
        (subst_val sigma_vty sigma_cty sigma_val s1)
        (subst_val sigma_vty sigma_cty sigma_val s2)
  | PRelC s0 s1 s2 =>
      PRelC
        (subst_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s0)
        (subst_comp sigma_vty sigma_cty sigma_val s1)
        (subst_comp sigma_vty sigma_cty sigma_val s2)
  | PAllV s0 s1 =>
      PAllV (subst_vty sigma_vty sigma_cty s0)
        (subst_prop (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (up_val_vrel sigma_vrel)
           (up_val_crel sigma_crel) s1)
  | PExV s0 s1 =>
      PExV (subst_vty sigma_vty sigma_cty s0)
        (subst_prop (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (up_val_vrel sigma_vrel)
           (up_val_crel sigma_crel) s1)
  | PAllT s0 =>
      PAllT
        (subst_prop (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_val sigma_val) (up_vty_vrel sigma_vrel)
           (up_vty_crel sigma_crel) s0)
  | PExT s0 =>
      PExT
        (subst_prop (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_val sigma_val) (up_vty_vrel sigma_vrel)
           (up_vty_crel sigma_crel) s0)
  | PAllCT s0 =>
      PAllCT
        (subst_prop (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_val sigma_val) (up_cty_vrel sigma_vrel)
           (up_cty_crel sigma_crel) s0)
  | PExCT s0 =>
      PExCT
        (subst_prop (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_val sigma_val) (up_cty_vrel sigma_vrel)
           (up_cty_crel sigma_crel) s0)
  | PAllR s0 s1 s2 =>
      PAllR (subst_vty sigma_vty sigma_cty s0)
        (subst_vty sigma_vty sigma_cty s1)
        (subst_prop (up_vrel_vty sigma_vty) (up_vrel_cty sigma_cty)
           (up_vrel_val sigma_val) (up_vrel_vrel sigma_vrel)
           (up_vrel_crel sigma_crel) s2)
  | PExR s0 s1 s2 =>
      PExR (subst_vty sigma_vty sigma_cty s0)
        (subst_vty sigma_vty sigma_cty s1)
        (subst_prop (up_vrel_vty sigma_vty) (up_vrel_cty sigma_cty)
           (up_vrel_val sigma_val) (up_vrel_vrel sigma_vrel)
           (up_vrel_crel sigma_crel) s2)
  | PAllCR s0 s1 s2 =>
      PAllCR (subst_cty sigma_vty sigma_cty s0)
        (subst_cty sigma_vty sigma_cty s1)
        (subst_prop (up_crel_vty sigma_vty) (up_crel_cty sigma_cty)
           (up_crel_val sigma_val) (up_crel_vrel sigma_vrel)
           (up_crel_crel sigma_crel) s2)
  | PExCR s0 s1 s2 =>
      PExCR (subst_cty sigma_vty sigma_cty s0)
        (subst_cty sigma_vty sigma_cty s1)
        (subst_prop (up_crel_vty sigma_vty) (up_crel_cty sigma_cty)
           (up_crel_val sigma_val) (up_crel_vrel sigma_vrel)
           (up_crel_crel sigma_crel) s2)
  end.

Lemma upId_vty_vrel (sigma : nat -> vrel)
  (Eq : forall x, sigma x = var_vrel x) :
  forall x, up_vty_vrel sigma x = var_vrel x.
Proof.
exact (fun n => ap (ren_vrel shift id id id id) (Eq n)).
Qed.

Lemma upId_vty_crel (sigma : nat -> crel)
  (Eq : forall x, sigma x = var_crel x) :
  forall x, up_vty_crel sigma x = var_crel x.
Proof.
exact (fun n => ap (ren_crel shift id id id id) (Eq n)).
Qed.

Lemma upId_cty_vrel (sigma : nat -> vrel)
  (Eq : forall x, sigma x = var_vrel x) :
  forall x, up_cty_vrel sigma x = var_vrel x.
Proof.
exact (fun n => ap (ren_vrel id shift id id id) (Eq n)).
Qed.

Lemma upId_cty_crel (sigma : nat -> crel)
  (Eq : forall x, sigma x = var_crel x) :
  forall x, up_cty_crel sigma x = var_crel x.
Proof.
exact (fun n => ap (ren_crel id shift id id id) (Eq n)).
Qed.

Lemma upId_val_vrel (sigma : nat -> vrel)
  (Eq : forall x, sigma x = var_vrel x) :
  forall x, up_val_vrel sigma x = var_vrel x.
Proof.
exact (fun n => ap (ren_vrel id id shift id id) (Eq n)).
Qed.

Lemma upId_val_crel (sigma : nat -> crel)
  (Eq : forall x, sigma x = var_crel x) :
  forall x, up_val_crel sigma x = var_crel x.
Proof.
exact (fun n => ap (ren_crel id id shift id id) (Eq n)).
Qed.

Lemma upId_vrel_vty (sigma : nat -> vty) (Eq : forall x, sigma x = var_vty x)
  : forall x, up_vrel_vty sigma x = var_vty x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma upId_vrel_cty (sigma : nat -> cty) (Eq : forall x, sigma x = var_cty x)
  : forall x, up_vrel_cty sigma x = var_cty x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma upId_vrel_val (sigma : nat -> val) (Eq : forall x, sigma x = var_val x)
  : forall x, up_vrel_val sigma x = var_val x.
Proof.
exact (fun n => ap (ren_val id id id) (Eq n)).
Qed.

Lemma upId_vrel_vrel (sigma : nat -> vrel)
  (Eq : forall x, sigma x = var_vrel x) :
  forall x, up_vrel_vrel sigma x = var_vrel x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_vrel id id id shift id) (Eq n')
       | O => eq_refl
       end).
Qed.

Lemma upId_vrel_crel (sigma : nat -> crel)
  (Eq : forall x, sigma x = var_crel x) :
  forall x, up_vrel_crel sigma x = var_crel x.
Proof.
exact (fun n => ap (ren_crel id id id shift id) (Eq n)).
Qed.

Lemma upId_crel_vty (sigma : nat -> vty) (Eq : forall x, sigma x = var_vty x)
  : forall x, up_crel_vty sigma x = var_vty x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma upId_crel_cty (sigma : nat -> cty) (Eq : forall x, sigma x = var_cty x)
  : forall x, up_crel_cty sigma x = var_cty x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma upId_crel_val (sigma : nat -> val) (Eq : forall x, sigma x = var_val x)
  : forall x, up_crel_val sigma x = var_val x.
Proof.
exact (fun n => ap (ren_val id id id) (Eq n)).
Qed.

Lemma upId_crel_vrel (sigma : nat -> vrel)
  (Eq : forall x, sigma x = var_vrel x) :
  forall x, up_crel_vrel sigma x = var_vrel x.
Proof.
exact (fun n => ap (ren_vrel id id id id shift) (Eq n)).
Qed.

Lemma upId_crel_crel (sigma : nat -> crel)
  (Eq : forall x, sigma x = var_crel x) :
  forall x, up_crel_crel sigma x = var_crel x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_crel id id id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_vrel (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
(sigma_crel : nat -> crel) (Eq_vty : forall x, sigma_vty x = var_vty x)
(Eq_cty : forall x, sigma_cty x = var_cty x)
(Eq_val : forall x, sigma_val x = var_val x)
(Eq_vrel : forall x, sigma_vrel x = var_vrel x)
(Eq_crel : forall x, sigma_crel x = var_crel x) (s : vrel) {struct s} :
subst_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s = s :=
  match s with
  | var_vrel s0 => Eq_vrel s0
  | VComp s0 s1 s2 =>
      congr_VComp (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s1)
        (idSubst_prop (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (up_val_vrel (up_val_vrel sigma_vrel))
           (up_val_crel (up_val_crel sigma_crel))
           (upId_val_vty _ (upId_val_vty _ Eq_vty))
           (upId_val_cty _ (upId_val_cty _ Eq_cty))
           (upId_val_val _ (upId_val_val _ Eq_val))
           (upId_val_vrel _ (upId_val_vrel _ Eq_vrel))
           (upId_val_crel _ (upId_val_crel _ Eq_crel)) s2)
  end
with idSubst_crel (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
(sigma_crel : nat -> crel) (Eq_vty : forall x, sigma_vty x = var_vty x)
(Eq_cty : forall x, sigma_cty x = var_cty x)
(Eq_val : forall x, sigma_val x = var_val x)
(Eq_vrel : forall x, sigma_vrel x = var_vrel x)
(Eq_crel : forall x, sigma_crel x = var_crel x) (s : crel) {struct s} :
subst_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s = s :=
  match s with
  | var_crel s0 => Eq_crel s0
  | CComp s0 s1 s2 =>
      congr_CComp (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
        (idSubst_prop (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (up_val_vrel (up_val_vrel sigma_vrel))
           (up_val_crel (up_val_crel sigma_crel))
           (upId_val_vty _ (upId_val_vty _ Eq_vty))
           (upId_val_cty _ (upId_val_cty _ Eq_cty))
           (upId_val_val _ (upId_val_val _ Eq_val))
           (upId_val_vrel _ (upId_val_vrel _ Eq_vrel))
           (upId_val_crel _ (upId_val_crel _ Eq_crel)) s2)
  end
with idSubst_prop (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
(sigma_crel : nat -> crel) (Eq_vty : forall x, sigma_vty x = var_vty x)
(Eq_cty : forall x, sigma_cty x = var_cty x)
(Eq_val : forall x, sigma_val x = var_val x)
(Eq_vrel : forall x, sigma_vrel x = var_vrel x)
(Eq_crel : forall x, sigma_crel x = var_crel x) (s : prop) {struct s} :
subst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s = s :=
  match s with
  | PFalse => congr_PFalse
  | PAnd s0 s1 =>
      congr_PAnd
        (idSubst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel
           Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s0)
        (idSubst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel
           Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s1)
  | POr s0 s1 =>
      congr_POr
        (idSubst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel
           Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s0)
        (idSubst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel
           Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s1)
  | PImp s0 s1 =>
      congr_PImp
        (idSubst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel
           Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s0)
        (idSubst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel
           Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s1)
  | PEqV s0 s1 s2 =>
      congr_PEqV (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_val sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s1)
        (idSubst_val sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s2)
  | PEqC s0 s1 s2 =>
      congr_PEqC (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_comp sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s1)
        (idSubst_comp sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s2)
  | PRelV s0 s1 s2 =>
      congr_PRelV
        (idSubst_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel
           Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s0)
        (idSubst_val sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s1)
        (idSubst_val sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s2)
  | PRelC s0 s1 s2 =>
      congr_PRelC
        (idSubst_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel
           Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s0)
        (idSubst_comp sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s1)
        (idSubst_comp sigma_vty sigma_cty sigma_val Eq_vty Eq_cty Eq_val s2)
  | PAllV s0 s1 =>
      congr_PAllV (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_prop (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (up_val_vrel sigma_vrel)
           (up_val_crel sigma_crel) (upId_val_vty _ Eq_vty)
           (upId_val_cty _ Eq_cty) (upId_val_val _ Eq_val)
           (upId_val_vrel _ Eq_vrel) (upId_val_crel _ Eq_crel) s1)
  | PExV s0 s1 =>
      congr_PExV (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_prop (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (up_val_vrel sigma_vrel)
           (up_val_crel sigma_crel) (upId_val_vty _ Eq_vty)
           (upId_val_cty _ Eq_cty) (upId_val_val _ Eq_val)
           (upId_val_vrel _ Eq_vrel) (upId_val_crel _ Eq_crel) s1)
  | PAllT s0 =>
      congr_PAllT
        (idSubst_prop (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_val sigma_val) (up_vty_vrel sigma_vrel)
           (up_vty_crel sigma_crel) (upId_vty_vty _ Eq_vty)
           (upId_vty_cty _ Eq_cty) (upId_vty_val _ Eq_val)
           (upId_vty_vrel _ Eq_vrel) (upId_vty_crel _ Eq_crel) s0)
  | PExT s0 =>
      congr_PExT
        (idSubst_prop (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_val sigma_val) (up_vty_vrel sigma_vrel)
           (up_vty_crel sigma_crel) (upId_vty_vty _ Eq_vty)
           (upId_vty_cty _ Eq_cty) (upId_vty_val _ Eq_val)
           (upId_vty_vrel _ Eq_vrel) (upId_vty_crel _ Eq_crel) s0)
  | PAllCT s0 =>
      congr_PAllCT
        (idSubst_prop (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_val sigma_val) (up_cty_vrel sigma_vrel)
           (up_cty_crel sigma_crel) (upId_cty_vty _ Eq_vty)
           (upId_cty_cty _ Eq_cty) (upId_cty_val _ Eq_val)
           (upId_cty_vrel _ Eq_vrel) (upId_cty_crel _ Eq_crel) s0)
  | PExCT s0 =>
      congr_PExCT
        (idSubst_prop (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_val sigma_val) (up_cty_vrel sigma_vrel)
           (up_cty_crel sigma_crel) (upId_cty_vty _ Eq_vty)
           (upId_cty_cty _ Eq_cty) (upId_cty_val _ Eq_val)
           (upId_cty_vrel _ Eq_vrel) (upId_cty_crel _ Eq_crel) s0)
  | PAllR s0 s1 s2 =>
      congr_PAllR (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s1)
        (idSubst_prop (up_vrel_vty sigma_vty) (up_vrel_cty sigma_cty)
           (up_vrel_val sigma_val) (up_vrel_vrel sigma_vrel)
           (up_vrel_crel sigma_crel) (upId_vrel_vty _ Eq_vty)
           (upId_vrel_cty _ Eq_cty) (upId_vrel_val _ Eq_val)
           (upId_vrel_vrel _ Eq_vrel) (upId_vrel_crel _ Eq_crel) s2)
  | PExR s0 s1 s2 =>
      congr_PExR (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s1)
        (idSubst_prop (up_vrel_vty sigma_vty) (up_vrel_cty sigma_cty)
           (up_vrel_val sigma_val) (up_vrel_vrel sigma_vrel)
           (up_vrel_crel sigma_crel) (upId_vrel_vty _ Eq_vty)
           (upId_vrel_cty _ Eq_cty) (upId_vrel_val _ Eq_val)
           (upId_vrel_vrel _ Eq_vrel) (upId_vrel_crel _ Eq_crel) s2)
  | PAllCR s0 s1 s2 =>
      congr_PAllCR (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
        (idSubst_prop (up_crel_vty sigma_vty) (up_crel_cty sigma_cty)
           (up_crel_val sigma_val) (up_crel_vrel sigma_vrel)
           (up_crel_crel sigma_crel) (upId_crel_vty _ Eq_vty)
           (upId_crel_cty _ Eq_cty) (upId_crel_val _ Eq_val)
           (upId_crel_vrel _ Eq_vrel) (upId_crel_crel _ Eq_crel) s2)
  | PExCR s0 s1 s2 =>
      congr_PExCR (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
        (idSubst_prop (up_crel_vty sigma_vty) (up_crel_cty sigma_cty)
           (up_crel_val sigma_val) (up_crel_vrel sigma_vrel)
           (up_crel_crel sigma_crel) (upId_crel_vty _ Eq_vty)
           (upId_crel_cty _ Eq_cty) (upId_crel_val _ Eq_val)
           (upId_crel_vrel _ Eq_vrel) (upId_crel_crel _ Eq_crel) s2)
  end.

Lemma upExtRen_vty_vrel (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vty_vrel xi x = upRen_vty_vrel zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_vty_crel (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vty_crel xi x = upRen_vty_crel zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_cty_vrel (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_cty_vrel xi x = upRen_cty_vrel zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_cty_crel (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_cty_crel xi x = upRen_cty_crel zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_val_vrel (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_val_vrel xi x = upRen_val_vrel zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_val_crel (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_val_crel xi x = upRen_val_crel zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_vrel_vty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vrel_vty xi x = upRen_vrel_vty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_vrel_cty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vrel_cty xi x = upRen_vrel_cty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_vrel_val (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vrel_val xi x = upRen_vrel_val zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_vrel_vrel (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vrel_vrel xi x = upRen_vrel_vrel zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Lemma upExtRen_vrel_crel (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vrel_crel xi x = upRen_vrel_crel zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_crel_vty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_crel_vty xi x = upRen_crel_vty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_crel_cty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_crel_cty xi x = upRen_crel_cty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_crel_val (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_crel_val xi x = upRen_crel_val zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_crel_vrel (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_crel_vrel xi x = upRen_crel_vrel zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_crel_crel (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_crel_crel xi x = upRen_crel_crel zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_vrel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (zeta_val : nat -> nat)
(zeta_vrel : nat -> nat) (zeta_crel : nat -> nat)
(Eq_vty : forall x, xi_vty x = zeta_vty x)
(Eq_cty : forall x, xi_cty x = zeta_cty x)
(Eq_val : forall x, xi_val x = zeta_val x)
(Eq_vrel : forall x, xi_vrel x = zeta_vrel x)
(Eq_crel : forall x, xi_crel x = zeta_crel x) (s : vrel) {struct s} :
ren_vrel xi_vty xi_cty xi_val xi_vrel xi_crel s =
ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel s :=
  match s with
  | var_vrel s0 => ap (var_vrel) (Eq_vrel s0)
  | VComp s0 s1 s2 =>
      congr_VComp
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
        (extRen_prop (upRen_val_vty (upRen_val_vty xi_vty))
           (upRen_val_cty (upRen_val_cty xi_cty))
           (upRen_val_val (upRen_val_val xi_val))
           (upRen_val_vrel (upRen_val_vrel xi_vrel))
           (upRen_val_crel (upRen_val_crel xi_crel))
           (upRen_val_vty (upRen_val_vty zeta_vty))
           (upRen_val_cty (upRen_val_cty zeta_cty))
           (upRen_val_val (upRen_val_val zeta_val))
           (upRen_val_vrel (upRen_val_vrel zeta_vrel))
           (upRen_val_crel (upRen_val_crel zeta_crel))
           (upExtRen_val_vty _ _ (upExtRen_val_vty _ _ Eq_vty))
           (upExtRen_val_cty _ _ (upExtRen_val_cty _ _ Eq_cty))
           (upExtRen_val_val _ _ (upExtRen_val_val _ _ Eq_val))
           (upExtRen_val_vrel _ _ (upExtRen_val_vrel _ _ Eq_vrel))
           (upExtRen_val_crel _ _ (upExtRen_val_crel _ _ Eq_crel)) s2)
  end
with extRen_crel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (zeta_val : nat -> nat)
(zeta_vrel : nat -> nat) (zeta_crel : nat -> nat)
(Eq_vty : forall x, xi_vty x = zeta_vty x)
(Eq_cty : forall x, xi_cty x = zeta_cty x)
(Eq_val : forall x, xi_val x = zeta_val x)
(Eq_vrel : forall x, xi_vrel x = zeta_vrel x)
(Eq_crel : forall x, xi_crel x = zeta_crel x) (s : crel) {struct s} :
ren_crel xi_vty xi_cty xi_val xi_vrel xi_crel s =
ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel s :=
  match s with
  | var_crel s0 => ap (var_crel) (Eq_crel s0)
  | CComp s0 s1 s2 =>
      congr_CComp
        (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
        (extRen_prop (upRen_val_vty (upRen_val_vty xi_vty))
           (upRen_val_cty (upRen_val_cty xi_cty))
           (upRen_val_val (upRen_val_val xi_val))
           (upRen_val_vrel (upRen_val_vrel xi_vrel))
           (upRen_val_crel (upRen_val_crel xi_crel))
           (upRen_val_vty (upRen_val_vty zeta_vty))
           (upRen_val_cty (upRen_val_cty zeta_cty))
           (upRen_val_val (upRen_val_val zeta_val))
           (upRen_val_vrel (upRen_val_vrel zeta_vrel))
           (upRen_val_crel (upRen_val_crel zeta_crel))
           (upExtRen_val_vty _ _ (upExtRen_val_vty _ _ Eq_vty))
           (upExtRen_val_cty _ _ (upExtRen_val_cty _ _ Eq_cty))
           (upExtRen_val_val _ _ (upExtRen_val_val _ _ Eq_val))
           (upExtRen_val_vrel _ _ (upExtRen_val_vrel _ _ Eq_vrel))
           (upExtRen_val_crel _ _ (upExtRen_val_crel _ _ Eq_crel)) s2)
  end
with extRen_prop (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (zeta_val : nat -> nat)
(zeta_vrel : nat -> nat) (zeta_crel : nat -> nat)
(Eq_vty : forall x, xi_vty x = zeta_vty x)
(Eq_cty : forall x, xi_cty x = zeta_cty x)
(Eq_val : forall x, xi_val x = zeta_val x)
(Eq_vrel : forall x, xi_vrel x = zeta_vrel x)
(Eq_crel : forall x, xi_crel x = zeta_crel x) (s : prop) {struct s} :
ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel s =
ren_prop zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel s :=
  match s with
  | PFalse => congr_PFalse
  | PAnd s0 s1 =>
      congr_PAnd
        (extRen_prop xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty zeta_cty
           zeta_val zeta_vrel zeta_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel
           s0)
        (extRen_prop xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty zeta_cty
           zeta_val zeta_vrel zeta_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel
           s1)
  | POr s0 s1 =>
      congr_POr
        (extRen_prop xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty zeta_cty
           zeta_val zeta_vrel zeta_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel
           s0)
        (extRen_prop xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty zeta_cty
           zeta_val zeta_vrel zeta_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel
           s1)
  | PImp s0 s1 =>
      congr_PImp
        (extRen_prop xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty zeta_cty
           zeta_val zeta_vrel zeta_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel
           s0)
        (extRen_prop xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty zeta_cty
           zeta_val zeta_vrel zeta_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel
           s1)
  | PEqV s0 s1 s2 =>
      congr_PEqV
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s1)
        (extRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s2)
  | PEqC s0 s1 s2 =>
      congr_PEqC
        (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s1)
        (extRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s2)
  | PRelV s0 s1 s2 =>
      congr_PRelV
        (extRen_vrel xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty zeta_cty
           zeta_val zeta_vrel zeta_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel
           s0)
        (extRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s1)
        (extRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s2)
  | PRelC s0 s1 s2 =>
      congr_PRelC
        (extRen_crel xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty zeta_cty
           zeta_val zeta_vrel zeta_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel
           s0)
        (extRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s1)
        (extRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val Eq_vty
           Eq_cty Eq_val s2)
  | PAllV s0 s1 =>
      congr_PAllV
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_prop (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (upRen_val_vrel xi_vrel)
           (upRen_val_crel xi_crel) (upRen_val_vty zeta_vty)
           (upRen_val_cty zeta_cty) (upRen_val_val zeta_val)
           (upRen_val_vrel zeta_vrel) (upRen_val_crel zeta_crel)
           (upExtRen_val_vty _ _ Eq_vty) (upExtRen_val_cty _ _ Eq_cty)
           (upExtRen_val_val _ _ Eq_val) (upExtRen_val_vrel _ _ Eq_vrel)
           (upExtRen_val_crel _ _ Eq_crel) s1)
  | PExV s0 s1 =>
      congr_PExV
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_prop (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (upRen_val_vrel xi_vrel)
           (upRen_val_crel xi_crel) (upRen_val_vty zeta_vty)
           (upRen_val_cty zeta_cty) (upRen_val_val zeta_val)
           (upRen_val_vrel zeta_vrel) (upRen_val_crel zeta_crel)
           (upExtRen_val_vty _ _ Eq_vty) (upExtRen_val_cty _ _ Eq_cty)
           (upExtRen_val_val _ _ Eq_val) (upExtRen_val_vrel _ _ Eq_vrel)
           (upExtRen_val_crel _ _ Eq_crel) s1)
  | PAllT s0 =>
      congr_PAllT
        (extRen_prop (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_val xi_val) (upRen_vty_vrel xi_vrel)
           (upRen_vty_crel xi_crel) (upRen_vty_vty zeta_vty)
           (upRen_vty_cty zeta_cty) (upRen_vty_val zeta_val)
           (upRen_vty_vrel zeta_vrel) (upRen_vty_crel zeta_crel)
           (upExtRen_vty_vty _ _ Eq_vty) (upExtRen_vty_cty _ _ Eq_cty)
           (upExtRen_vty_val _ _ Eq_val) (upExtRen_vty_vrel _ _ Eq_vrel)
           (upExtRen_vty_crel _ _ Eq_crel) s0)
  | PExT s0 =>
      congr_PExT
        (extRen_prop (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_val xi_val) (upRen_vty_vrel xi_vrel)
           (upRen_vty_crel xi_crel) (upRen_vty_vty zeta_vty)
           (upRen_vty_cty zeta_cty) (upRen_vty_val zeta_val)
           (upRen_vty_vrel zeta_vrel) (upRen_vty_crel zeta_crel)
           (upExtRen_vty_vty _ _ Eq_vty) (upExtRen_vty_cty _ _ Eq_cty)
           (upExtRen_vty_val _ _ Eq_val) (upExtRen_vty_vrel _ _ Eq_vrel)
           (upExtRen_vty_crel _ _ Eq_crel) s0)
  | PAllCT s0 =>
      congr_PAllCT
        (extRen_prop (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_val xi_val) (upRen_cty_vrel xi_vrel)
           (upRen_cty_crel xi_crel) (upRen_cty_vty zeta_vty)
           (upRen_cty_cty zeta_cty) (upRen_cty_val zeta_val)
           (upRen_cty_vrel zeta_vrel) (upRen_cty_crel zeta_crel)
           (upExtRen_cty_vty _ _ Eq_vty) (upExtRen_cty_cty _ _ Eq_cty)
           (upExtRen_cty_val _ _ Eq_val) (upExtRen_cty_vrel _ _ Eq_vrel)
           (upExtRen_cty_crel _ _ Eq_crel) s0)
  | PExCT s0 =>
      congr_PExCT
        (extRen_prop (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_val xi_val) (upRen_cty_vrel xi_vrel)
           (upRen_cty_crel xi_crel) (upRen_cty_vty zeta_vty)
           (upRen_cty_cty zeta_cty) (upRen_cty_val zeta_val)
           (upRen_cty_vrel zeta_vrel) (upRen_cty_crel zeta_crel)
           (upExtRen_cty_vty _ _ Eq_vty) (upExtRen_cty_cty _ _ Eq_cty)
           (upExtRen_cty_val _ _ Eq_val) (upExtRen_cty_vrel _ _ Eq_vrel)
           (upExtRen_cty_crel _ _ Eq_crel) s0)
  | PAllR s0 s1 s2 =>
      congr_PAllR
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
        (extRen_prop (upRen_vrel_vty xi_vty) (upRen_vrel_cty xi_cty)
           (upRen_vrel_val xi_val) (upRen_vrel_vrel xi_vrel)
           (upRen_vrel_crel xi_crel) (upRen_vrel_vty zeta_vty)
           (upRen_vrel_cty zeta_cty) (upRen_vrel_val zeta_val)
           (upRen_vrel_vrel zeta_vrel) (upRen_vrel_crel zeta_crel)
           (upExtRen_vrel_vty _ _ Eq_vty) (upExtRen_vrel_cty _ _ Eq_cty)
           (upExtRen_vrel_val _ _ Eq_val) (upExtRen_vrel_vrel _ _ Eq_vrel)
           (upExtRen_vrel_crel _ _ Eq_crel) s2)
  | PExR s0 s1 s2 =>
      congr_PExR
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
        (extRen_prop (upRen_vrel_vty xi_vty) (upRen_vrel_cty xi_cty)
           (upRen_vrel_val xi_val) (upRen_vrel_vrel xi_vrel)
           (upRen_vrel_crel xi_crel) (upRen_vrel_vty zeta_vty)
           (upRen_vrel_cty zeta_cty) (upRen_vrel_val zeta_val)
           (upRen_vrel_vrel zeta_vrel) (upRen_vrel_crel zeta_crel)
           (upExtRen_vrel_vty _ _ Eq_vty) (upExtRen_vrel_cty _ _ Eq_cty)
           (upExtRen_vrel_val _ _ Eq_val) (upExtRen_vrel_vrel _ _ Eq_vrel)
           (upExtRen_vrel_crel _ _ Eq_crel) s2)
  | PAllCR s0 s1 s2 =>
      congr_PAllCR
        (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
        (extRen_prop (upRen_crel_vty xi_vty) (upRen_crel_cty xi_cty)
           (upRen_crel_val xi_val) (upRen_crel_vrel xi_vrel)
           (upRen_crel_crel xi_crel) (upRen_crel_vty zeta_vty)
           (upRen_crel_cty zeta_cty) (upRen_crel_val zeta_val)
           (upRen_crel_vrel zeta_vrel) (upRen_crel_crel zeta_crel)
           (upExtRen_crel_vty _ _ Eq_vty) (upExtRen_crel_cty _ _ Eq_cty)
           (upExtRen_crel_val _ _ Eq_val) (upExtRen_crel_vrel _ _ Eq_vrel)
           (upExtRen_crel_crel _ _ Eq_crel) s2)
  | PExCR s0 s1 s2 =>
      congr_PExCR
        (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
        (extRen_prop (upRen_crel_vty xi_vty) (upRen_crel_cty xi_cty)
           (upRen_crel_val xi_val) (upRen_crel_vrel xi_vrel)
           (upRen_crel_crel xi_crel) (upRen_crel_vty zeta_vty)
           (upRen_crel_cty zeta_cty) (upRen_crel_val zeta_val)
           (upRen_crel_vrel zeta_vrel) (upRen_crel_crel zeta_crel)
           (upExtRen_crel_vty _ _ Eq_vty) (upExtRen_crel_cty _ _ Eq_cty)
           (upExtRen_crel_val _ _ Eq_val) (upExtRen_crel_vrel _ _ Eq_vrel)
           (upExtRen_crel_crel _ _ Eq_crel) s2)
  end.

Lemma upExt_vty_vrel (sigma : nat -> vrel) (tau : nat -> vrel)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vty_vrel sigma x = up_vty_vrel tau x.
Proof.
exact (fun n => ap (ren_vrel shift id id id id) (Eq n)).
Qed.

Lemma upExt_vty_crel (sigma : nat -> crel) (tau : nat -> crel)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vty_crel sigma x = up_vty_crel tau x.
Proof.
exact (fun n => ap (ren_crel shift id id id id) (Eq n)).
Qed.

Lemma upExt_cty_vrel (sigma : nat -> vrel) (tau : nat -> vrel)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_cty_vrel sigma x = up_cty_vrel tau x.
Proof.
exact (fun n => ap (ren_vrel id shift id id id) (Eq n)).
Qed.

Lemma upExt_cty_crel (sigma : nat -> crel) (tau : nat -> crel)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_cty_crel sigma x = up_cty_crel tau x.
Proof.
exact (fun n => ap (ren_crel id shift id id id) (Eq n)).
Qed.

Lemma upExt_val_vrel (sigma : nat -> vrel) (tau : nat -> vrel)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_val_vrel sigma x = up_val_vrel tau x.
Proof.
exact (fun n => ap (ren_vrel id id shift id id) (Eq n)).
Qed.

Lemma upExt_val_crel (sigma : nat -> crel) (tau : nat -> crel)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_val_crel sigma x = up_val_crel tau x.
Proof.
exact (fun n => ap (ren_crel id id shift id id) (Eq n)).
Qed.

Lemma upExt_vrel_vty (sigma : nat -> vty) (tau : nat -> vty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vrel_vty sigma x = up_vrel_vty tau x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma upExt_vrel_cty (sigma : nat -> cty) (tau : nat -> cty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vrel_cty sigma x = up_vrel_cty tau x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma upExt_vrel_val (sigma : nat -> val) (tau : nat -> val)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vrel_val sigma x = up_vrel_val tau x.
Proof.
exact (fun n => ap (ren_val id id id) (Eq n)).
Qed.

Lemma upExt_vrel_vrel (sigma : nat -> vrel) (tau : nat -> vrel)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vrel_vrel sigma x = up_vrel_vrel tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_vrel id id id shift id) (Eq n')
       | O => eq_refl
       end).
Qed.

Lemma upExt_vrel_crel (sigma : nat -> crel) (tau : nat -> crel)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vrel_crel sigma x = up_vrel_crel tau x.
Proof.
exact (fun n => ap (ren_crel id id id shift id) (Eq n)).
Qed.

Lemma upExt_crel_vty (sigma : nat -> vty) (tau : nat -> vty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_crel_vty sigma x = up_crel_vty tau x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma upExt_crel_cty (sigma : nat -> cty) (tau : nat -> cty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_crel_cty sigma x = up_crel_cty tau x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma upExt_crel_val (sigma : nat -> val) (tau : nat -> val)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_crel_val sigma x = up_crel_val tau x.
Proof.
exact (fun n => ap (ren_val id id id) (Eq n)).
Qed.

Lemma upExt_crel_vrel (sigma : nat -> vrel) (tau : nat -> vrel)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_crel_vrel sigma x = up_crel_vrel tau x.
Proof.
exact (fun n => ap (ren_vrel id id id id shift) (Eq n)).
Qed.

Lemma upExt_crel_crel (sigma : nat -> crel) (tau : nat -> crel)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_crel_crel sigma x = up_crel_crel tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_crel id id id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_vrel (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
(sigma_crel : nat -> crel) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_val : nat -> val) (tau_vrel : nat -> vrel) (tau_crel : nat -> crel)
(Eq_vty : forall x, sigma_vty x = tau_vty x)
(Eq_cty : forall x, sigma_cty x = tau_cty x)
(Eq_val : forall x, sigma_val x = tau_val x)
(Eq_vrel : forall x, sigma_vrel x = tau_vrel x)
(Eq_crel : forall x, sigma_crel x = tau_crel x) (s : vrel) {struct s} :
subst_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s =
subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel s :=
  match s with
  | var_vrel s0 => Eq_vrel s0
  | VComp s0 s1 s2 =>
      congr_VComp
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
        (ext_prop (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (up_val_vrel (up_val_vrel sigma_vrel))
           (up_val_crel (up_val_crel sigma_crel))
           (up_val_vty (up_val_vty tau_vty))
           (up_val_cty (up_val_cty tau_cty))
           (up_val_val (up_val_val tau_val))
           (up_val_vrel (up_val_vrel tau_vrel))
           (up_val_crel (up_val_crel tau_crel))
           (upExt_val_vty _ _ (upExt_val_vty _ _ Eq_vty))
           (upExt_val_cty _ _ (upExt_val_cty _ _ Eq_cty))
           (upExt_val_val _ _ (upExt_val_val _ _ Eq_val))
           (upExt_val_vrel _ _ (upExt_val_vrel _ _ Eq_vrel))
           (upExt_val_crel _ _ (upExt_val_crel _ _ Eq_crel)) s2)
  end
with ext_crel (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
(sigma_crel : nat -> crel) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_val : nat -> val) (tau_vrel : nat -> vrel) (tau_crel : nat -> crel)
(Eq_vty : forall x, sigma_vty x = tau_vty x)
(Eq_cty : forall x, sigma_cty x = tau_cty x)
(Eq_val : forall x, sigma_val x = tau_val x)
(Eq_vrel : forall x, sigma_vrel x = tau_vrel x)
(Eq_crel : forall x, sigma_crel x = tau_crel x) (s : crel) {struct s} :
subst_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s =
subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel s :=
  match s with
  | var_crel s0 => Eq_crel s0
  | CComp s0 s1 s2 =>
      congr_CComp
        (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
        (ext_prop (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (up_val_vrel (up_val_vrel sigma_vrel))
           (up_val_crel (up_val_crel sigma_crel))
           (up_val_vty (up_val_vty tau_vty))
           (up_val_cty (up_val_cty tau_cty))
           (up_val_val (up_val_val tau_val))
           (up_val_vrel (up_val_vrel tau_vrel))
           (up_val_crel (up_val_crel tau_crel))
           (upExt_val_vty _ _ (upExt_val_vty _ _ Eq_vty))
           (upExt_val_cty _ _ (upExt_val_cty _ _ Eq_cty))
           (upExt_val_val _ _ (upExt_val_val _ _ Eq_val))
           (upExt_val_vrel _ _ (upExt_val_vrel _ _ Eq_vrel))
           (upExt_val_crel _ _ (upExt_val_crel _ _ Eq_crel)) s2)
  end
with ext_prop (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
(sigma_crel : nat -> crel) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_val : nat -> val) (tau_vrel : nat -> vrel) (tau_crel : nat -> crel)
(Eq_vty : forall x, sigma_vty x = tau_vty x)
(Eq_cty : forall x, sigma_cty x = tau_cty x)
(Eq_val : forall x, sigma_val x = tau_val x)
(Eq_vrel : forall x, sigma_vrel x = tau_vrel x)
(Eq_crel : forall x, sigma_crel x = tau_crel x) (s : prop) {struct s} :
subst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s =
subst_prop tau_vty tau_cty tau_val tau_vrel tau_crel s :=
  match s with
  | PFalse => congr_PFalse
  | PAnd s0 s1 =>
      congr_PAnd
        (ext_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel tau_vty
           tau_cty tau_val tau_vrel tau_crel Eq_vty Eq_cty Eq_val Eq_vrel
           Eq_crel s0)
        (ext_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel tau_vty
           tau_cty tau_val tau_vrel tau_crel Eq_vty Eq_cty Eq_val Eq_vrel
           Eq_crel s1)
  | POr s0 s1 =>
      congr_POr
        (ext_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel tau_vty
           tau_cty tau_val tau_vrel tau_crel Eq_vty Eq_cty Eq_val Eq_vrel
           Eq_crel s0)
        (ext_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel tau_vty
           tau_cty tau_val tau_vrel tau_crel Eq_vty Eq_cty Eq_val Eq_vrel
           Eq_crel s1)
  | PImp s0 s1 =>
      congr_PImp
        (ext_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel tau_vty
           tau_cty tau_val tau_vrel tau_crel Eq_vty Eq_cty Eq_val Eq_vrel
           Eq_crel s0)
        (ext_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel tau_vty
           tau_cty tau_val tau_vrel tau_crel Eq_vty Eq_cty Eq_val Eq_vrel
           Eq_crel s1)
  | PEqV s0 s1 s2 =>
      congr_PEqV
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_val sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val Eq_vty
           Eq_cty Eq_val s1)
        (ext_val sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val Eq_vty
           Eq_cty Eq_val s2)
  | PEqC s0 s1 s2 =>
      congr_PEqC
        (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val
           Eq_vty Eq_cty Eq_val s1)
        (ext_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val
           Eq_vty Eq_cty Eq_val s2)
  | PRelV s0 s1 s2 =>
      congr_PRelV
        (ext_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel tau_vty
           tau_cty tau_val tau_vrel tau_crel Eq_vty Eq_cty Eq_val Eq_vrel
           Eq_crel s0)
        (ext_val sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val Eq_vty
           Eq_cty Eq_val s1)
        (ext_val sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val Eq_vty
           Eq_cty Eq_val s2)
  | PRelC s0 s1 s2 =>
      congr_PRelC
        (ext_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel tau_vty
           tau_cty tau_val tau_vrel tau_crel Eq_vty Eq_cty Eq_val Eq_vrel
           Eq_crel s0)
        (ext_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val
           Eq_vty Eq_cty Eq_val s1)
        (ext_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty tau_val
           Eq_vty Eq_cty Eq_val s2)
  | PAllV s0 s1 =>
      congr_PAllV
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_prop (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (up_val_vrel sigma_vrel)
           (up_val_crel sigma_crel) (up_val_vty tau_vty) (up_val_cty tau_cty)
           (up_val_val tau_val) (up_val_vrel tau_vrel) (up_val_crel tau_crel)
           (upExt_val_vty _ _ Eq_vty) (upExt_val_cty _ _ Eq_cty)
           (upExt_val_val _ _ Eq_val) (upExt_val_vrel _ _ Eq_vrel)
           (upExt_val_crel _ _ Eq_crel) s1)
  | PExV s0 s1 =>
      congr_PExV
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_prop (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (up_val_vrel sigma_vrel)
           (up_val_crel sigma_crel) (up_val_vty tau_vty) (up_val_cty tau_cty)
           (up_val_val tau_val) (up_val_vrel tau_vrel) (up_val_crel tau_crel)
           (upExt_val_vty _ _ Eq_vty) (upExt_val_cty _ _ Eq_cty)
           (upExt_val_val _ _ Eq_val) (upExt_val_vrel _ _ Eq_vrel)
           (upExt_val_crel _ _ Eq_crel) s1)
  | PAllT s0 =>
      congr_PAllT
        (ext_prop (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_val sigma_val) (up_vty_vrel sigma_vrel)
           (up_vty_crel sigma_crel) (up_vty_vty tau_vty) (up_vty_cty tau_cty)
           (up_vty_val tau_val) (up_vty_vrel tau_vrel) (up_vty_crel tau_crel)
           (upExt_vty_vty _ _ Eq_vty) (upExt_vty_cty _ _ Eq_cty)
           (upExt_vty_val _ _ Eq_val) (upExt_vty_vrel _ _ Eq_vrel)
           (upExt_vty_crel _ _ Eq_crel) s0)
  | PExT s0 =>
      congr_PExT
        (ext_prop (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_val sigma_val) (up_vty_vrel sigma_vrel)
           (up_vty_crel sigma_crel) (up_vty_vty tau_vty) (up_vty_cty tau_cty)
           (up_vty_val tau_val) (up_vty_vrel tau_vrel) (up_vty_crel tau_crel)
           (upExt_vty_vty _ _ Eq_vty) (upExt_vty_cty _ _ Eq_cty)
           (upExt_vty_val _ _ Eq_val) (upExt_vty_vrel _ _ Eq_vrel)
           (upExt_vty_crel _ _ Eq_crel) s0)
  | PAllCT s0 =>
      congr_PAllCT
        (ext_prop (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_val sigma_val) (up_cty_vrel sigma_vrel)
           (up_cty_crel sigma_crel) (up_cty_vty tau_vty) (up_cty_cty tau_cty)
           (up_cty_val tau_val) (up_cty_vrel tau_vrel) (up_cty_crel tau_crel)
           (upExt_cty_vty _ _ Eq_vty) (upExt_cty_cty _ _ Eq_cty)
           (upExt_cty_val _ _ Eq_val) (upExt_cty_vrel _ _ Eq_vrel)
           (upExt_cty_crel _ _ Eq_crel) s0)
  | PExCT s0 =>
      congr_PExCT
        (ext_prop (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_val sigma_val) (up_cty_vrel sigma_vrel)
           (up_cty_crel sigma_crel) (up_cty_vty tau_vty) (up_cty_cty tau_cty)
           (up_cty_val tau_val) (up_cty_vrel tau_vrel) (up_cty_crel tau_crel)
           (upExt_cty_vty _ _ Eq_vty) (upExt_cty_cty _ _ Eq_cty)
           (upExt_cty_val _ _ Eq_val) (upExt_cty_vrel _ _ Eq_vrel)
           (upExt_cty_crel _ _ Eq_crel) s0)
  | PAllR s0 s1 s2 =>
      congr_PAllR
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
        (ext_prop (up_vrel_vty sigma_vty) (up_vrel_cty sigma_cty)
           (up_vrel_val sigma_val) (up_vrel_vrel sigma_vrel)
           (up_vrel_crel sigma_crel) (up_vrel_vty tau_vty)
           (up_vrel_cty tau_cty) (up_vrel_val tau_val)
           (up_vrel_vrel tau_vrel) (up_vrel_crel tau_crel)
           (upExt_vrel_vty _ _ Eq_vty) (upExt_vrel_cty _ _ Eq_cty)
           (upExt_vrel_val _ _ Eq_val) (upExt_vrel_vrel _ _ Eq_vrel)
           (upExt_vrel_crel _ _ Eq_crel) s2)
  | PExR s0 s1 s2 =>
      congr_PExR
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
        (ext_prop (up_vrel_vty sigma_vty) (up_vrel_cty sigma_cty)
           (up_vrel_val sigma_val) (up_vrel_vrel sigma_vrel)
           (up_vrel_crel sigma_crel) (up_vrel_vty tau_vty)
           (up_vrel_cty tau_cty) (up_vrel_val tau_val)
           (up_vrel_vrel tau_vrel) (up_vrel_crel tau_crel)
           (upExt_vrel_vty _ _ Eq_vty) (upExt_vrel_cty _ _ Eq_cty)
           (upExt_vrel_val _ _ Eq_val) (upExt_vrel_vrel _ _ Eq_vrel)
           (upExt_vrel_crel _ _ Eq_crel) s2)
  | PAllCR s0 s1 s2 =>
      congr_PAllCR
        (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
        (ext_prop (up_crel_vty sigma_vty) (up_crel_cty sigma_cty)
           (up_crel_val sigma_val) (up_crel_vrel sigma_vrel)
           (up_crel_crel sigma_crel) (up_crel_vty tau_vty)
           (up_crel_cty tau_cty) (up_crel_val tau_val)
           (up_crel_vrel tau_vrel) (up_crel_crel tau_crel)
           (upExt_crel_vty _ _ Eq_vty) (upExt_crel_cty _ _ Eq_cty)
           (upExt_crel_val _ _ Eq_val) (upExt_crel_vrel _ _ Eq_vrel)
           (upExt_crel_crel _ _ Eq_crel) s2)
  | PExCR s0 s1 s2 =>
      congr_PExCR
        (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
        (ext_prop (up_crel_vty sigma_vty) (up_crel_cty sigma_cty)
           (up_crel_val sigma_val) (up_crel_vrel sigma_vrel)
           (up_crel_crel sigma_crel) (up_crel_vty tau_vty)
           (up_crel_cty tau_cty) (up_crel_val tau_val)
           (up_crel_vrel tau_vrel) (up_crel_crel tau_crel)
           (upExt_crel_vty _ _ Eq_vty) (upExt_crel_cty _ _ Eq_cty)
           (upExt_crel_val _ _ Eq_val) (upExt_crel_vrel _ _ Eq_vrel)
           (upExt_crel_crel _ _ Eq_crel) s2)
  end.

Lemma up_ren_ren_vty_vrel (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vty_vrel zeta) (upRen_vty_vrel xi) x = upRen_vty_vrel rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_vty_crel (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vty_crel zeta) (upRen_vty_crel xi) x = upRen_vty_crel rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_cty_vrel (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_cty_vrel zeta) (upRen_cty_vrel xi) x = upRen_cty_vrel rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_cty_crel (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_cty_crel zeta) (upRen_cty_crel xi) x = upRen_cty_crel rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_val_vrel (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_val_vrel zeta) (upRen_val_vrel xi) x = upRen_val_vrel rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_val_crel (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_val_crel zeta) (upRen_val_crel xi) x = upRen_val_crel rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_vrel_vty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vrel_vty zeta) (upRen_vrel_vty xi) x = upRen_vrel_vty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_vrel_cty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vrel_cty zeta) (upRen_vrel_cty xi) x = upRen_vrel_cty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_vrel_val (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vrel_val zeta) (upRen_vrel_val xi) x = upRen_vrel_val rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_vrel_vrel (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vrel_vrel zeta) (upRen_vrel_vrel xi) x =
  upRen_vrel_vrel rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Lemma up_ren_ren_vrel_crel (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vrel_crel zeta) (upRen_vrel_crel xi) x =
  upRen_vrel_crel rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_crel_vty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_crel_vty zeta) (upRen_crel_vty xi) x = upRen_crel_vty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_crel_cty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_crel_cty zeta) (upRen_crel_cty xi) x = upRen_crel_cty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_crel_val (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_crel_val zeta) (upRen_crel_val xi) x = upRen_crel_val rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_crel_vrel (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_crel_vrel zeta) (upRen_crel_vrel xi) x =
  upRen_crel_vrel rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_crel_crel (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_crel_crel zeta) (upRen_crel_crel xi) x =
  upRen_crel_crel rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_vrel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (zeta_val : nat -> nat)
(zeta_vrel : nat -> nat) (zeta_crel : nat -> nat) (rho_vty : nat -> nat)
(rho_cty : nat -> nat) (rho_val : nat -> nat) (rho_vrel : nat -> nat)
(rho_crel : nat -> nat)
(Eq_vty : forall x, funcomp zeta_vty xi_vty x = rho_vty x)
(Eq_cty : forall x, funcomp zeta_cty xi_cty x = rho_cty x)
(Eq_val : forall x, funcomp zeta_val xi_val x = rho_val x)
(Eq_vrel : forall x, funcomp zeta_vrel xi_vrel x = rho_vrel x)
(Eq_crel : forall x, funcomp zeta_crel xi_crel x = rho_crel x) (s : vrel)
{struct s} :
ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
  (ren_vrel xi_vty xi_cty xi_val xi_vrel xi_crel s) =
ren_vrel rho_vty rho_cty rho_val rho_vrel rho_crel s :=
  match s with
  | var_vrel s0 => ap (var_vrel) (Eq_vrel s0)
  | VComp s0 s1 s2 =>
      congr_VComp
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
        (compRenRen_prop (upRen_val_vty (upRen_val_vty xi_vty))
           (upRen_val_cty (upRen_val_cty xi_cty))
           (upRen_val_val (upRen_val_val xi_val))
           (upRen_val_vrel (upRen_val_vrel xi_vrel))
           (upRen_val_crel (upRen_val_crel xi_crel))
           (upRen_val_vty (upRen_val_vty zeta_vty))
           (upRen_val_cty (upRen_val_cty zeta_cty))
           (upRen_val_val (upRen_val_val zeta_val))
           (upRen_val_vrel (upRen_val_vrel zeta_vrel))
           (upRen_val_crel (upRen_val_crel zeta_crel))
           (upRen_val_vty (upRen_val_vty rho_vty))
           (upRen_val_cty (upRen_val_cty rho_cty))
           (upRen_val_val (upRen_val_val rho_val))
           (upRen_val_vrel (upRen_val_vrel rho_vrel))
           (upRen_val_crel (upRen_val_crel rho_crel)) Eq_vty Eq_cty
           (up_ren_ren _ _ _ (up_ren_ren _ _ _ Eq_val)) Eq_vrel Eq_crel s2)
  end
with compRenRen_crel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (zeta_val : nat -> nat)
(zeta_vrel : nat -> nat) (zeta_crel : nat -> nat) (rho_vty : nat -> nat)
(rho_cty : nat -> nat) (rho_val : nat -> nat) (rho_vrel : nat -> nat)
(rho_crel : nat -> nat)
(Eq_vty : forall x, funcomp zeta_vty xi_vty x = rho_vty x)
(Eq_cty : forall x, funcomp zeta_cty xi_cty x = rho_cty x)
(Eq_val : forall x, funcomp zeta_val xi_val x = rho_val x)
(Eq_vrel : forall x, funcomp zeta_vrel xi_vrel x = rho_vrel x)
(Eq_crel : forall x, funcomp zeta_crel xi_crel x = rho_crel x) (s : crel)
{struct s} :
ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
  (ren_crel xi_vty xi_cty xi_val xi_vrel xi_crel s) =
ren_crel rho_vty rho_cty rho_val rho_vrel rho_crel s :=
  match s with
  | var_crel s0 => ap (var_crel) (Eq_crel s0)
  | CComp s0 s1 s2 =>
      congr_CComp
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
        (compRenRen_prop (upRen_val_vty (upRen_val_vty xi_vty))
           (upRen_val_cty (upRen_val_cty xi_cty))
           (upRen_val_val (upRen_val_val xi_val))
           (upRen_val_vrel (upRen_val_vrel xi_vrel))
           (upRen_val_crel (upRen_val_crel xi_crel))
           (upRen_val_vty (upRen_val_vty zeta_vty))
           (upRen_val_cty (upRen_val_cty zeta_cty))
           (upRen_val_val (upRen_val_val zeta_val))
           (upRen_val_vrel (upRen_val_vrel zeta_vrel))
           (upRen_val_crel (upRen_val_crel zeta_crel))
           (upRen_val_vty (upRen_val_vty rho_vty))
           (upRen_val_cty (upRen_val_cty rho_cty))
           (upRen_val_val (upRen_val_val rho_val))
           (upRen_val_vrel (upRen_val_vrel rho_vrel))
           (upRen_val_crel (upRen_val_crel rho_crel)) Eq_vty Eq_cty
           (up_ren_ren _ _ _ (up_ren_ren _ _ _ Eq_val)) Eq_vrel Eq_crel s2)
  end
with compRenRen_prop (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (zeta_val : nat -> nat)
(zeta_vrel : nat -> nat) (zeta_crel : nat -> nat) (rho_vty : nat -> nat)
(rho_cty : nat -> nat) (rho_val : nat -> nat) (rho_vrel : nat -> nat)
(rho_crel : nat -> nat)
(Eq_vty : forall x, funcomp zeta_vty xi_vty x = rho_vty x)
(Eq_cty : forall x, funcomp zeta_cty xi_cty x = rho_cty x)
(Eq_val : forall x, funcomp zeta_val xi_val x = rho_val x)
(Eq_vrel : forall x, funcomp zeta_vrel xi_vrel x = rho_vrel x)
(Eq_crel : forall x, funcomp zeta_crel xi_crel x = rho_crel x) (s : prop)
{struct s} :
ren_prop zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
  (ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel s) =
ren_prop rho_vty rho_cty rho_val rho_vrel rho_crel s :=
  match s with
  | PFalse => congr_PFalse
  | PAnd s0 s1 =>
      congr_PAnd
        (compRenRen_prop xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty
           zeta_cty zeta_val zeta_vrel zeta_crel rho_vty rho_cty rho_val
           rho_vrel rho_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s0)
        (compRenRen_prop xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty
           zeta_cty zeta_val zeta_vrel zeta_crel rho_vty rho_cty rho_val
           rho_vrel rho_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s1)
  | POr s0 s1 =>
      congr_POr
        (compRenRen_prop xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty
           zeta_cty zeta_val zeta_vrel zeta_crel rho_vty rho_cty rho_val
           rho_vrel rho_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s0)
        (compRenRen_prop xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty
           zeta_cty zeta_val zeta_vrel zeta_crel rho_vty rho_cty rho_val
           rho_vrel rho_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s1)
  | PImp s0 s1 =>
      congr_PImp
        (compRenRen_prop xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty
           zeta_cty zeta_val zeta_vrel zeta_crel rho_vty rho_cty rho_val
           rho_vrel rho_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s0)
        (compRenRen_prop xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty
           zeta_cty zeta_val zeta_vrel zeta_crel rho_vty rho_cty rho_val
           rho_vrel rho_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s1)
  | PEqV s0 s1 s2 =>
      congr_PEqV
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s1)
        (compRenRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s2)
  | PEqC s0 s1 s2 =>
      congr_PEqC
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s1)
        (compRenRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s2)
  | PRelV s0 s1 s2 =>
      congr_PRelV
        (compRenRen_vrel xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty
           zeta_cty zeta_val zeta_vrel zeta_crel rho_vty rho_cty rho_val
           rho_vrel rho_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s0)
        (compRenRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s1)
        (compRenRen_val xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s2)
  | PRelC s0 s1 s2 =>
      congr_PRelC
        (compRenRen_crel xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty
           zeta_cty zeta_val zeta_vrel zeta_crel rho_vty rho_cty rho_val
           rho_vrel rho_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s0)
        (compRenRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s1)
        (compRenRen_comp xi_vty xi_cty xi_val zeta_vty zeta_cty zeta_val
           rho_vty rho_cty rho_val Eq_vty Eq_cty Eq_val s2)
  | PAllV s0 s1 =>
      congr_PAllV
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_prop (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (upRen_val_vrel xi_vrel)
           (upRen_val_crel xi_crel) (upRen_val_vty zeta_vty)
           (upRen_val_cty zeta_cty) (upRen_val_val zeta_val)
           (upRen_val_vrel zeta_vrel) (upRen_val_crel zeta_crel)
           (upRen_val_vty rho_vty) (upRen_val_cty rho_cty)
           (upRen_val_val rho_val) (upRen_val_vrel rho_vrel)
           (upRen_val_crel rho_crel) Eq_vty Eq_cty (up_ren_ren _ _ _ Eq_val)
           Eq_vrel Eq_crel s1)
  | PExV s0 s1 =>
      congr_PExV
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_prop (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (upRen_val_vrel xi_vrel)
           (upRen_val_crel xi_crel) (upRen_val_vty zeta_vty)
           (upRen_val_cty zeta_cty) (upRen_val_val zeta_val)
           (upRen_val_vrel zeta_vrel) (upRen_val_crel zeta_crel)
           (upRen_val_vty rho_vty) (upRen_val_cty rho_cty)
           (upRen_val_val rho_val) (upRen_val_vrel rho_vrel)
           (upRen_val_crel rho_crel) Eq_vty Eq_cty (up_ren_ren _ _ _ Eq_val)
           Eq_vrel Eq_crel s1)
  | PAllT s0 =>
      congr_PAllT
        (compRenRen_prop (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_val xi_val) (upRen_vty_vrel xi_vrel)
           (upRen_vty_crel xi_crel) (upRen_vty_vty zeta_vty)
           (upRen_vty_cty zeta_cty) (upRen_vty_val zeta_val)
           (upRen_vty_vrel zeta_vrel) (upRen_vty_crel zeta_crel)
           (upRen_vty_vty rho_vty) (upRen_vty_cty rho_cty)
           (upRen_vty_val rho_val) (upRen_vty_vrel rho_vrel)
           (upRen_vty_crel rho_crel) (up_ren_ren _ _ _ Eq_vty) Eq_cty Eq_val
           Eq_vrel Eq_crel s0)
  | PExT s0 =>
      congr_PExT
        (compRenRen_prop (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_val xi_val) (upRen_vty_vrel xi_vrel)
           (upRen_vty_crel xi_crel) (upRen_vty_vty zeta_vty)
           (upRen_vty_cty zeta_cty) (upRen_vty_val zeta_val)
           (upRen_vty_vrel zeta_vrel) (upRen_vty_crel zeta_crel)
           (upRen_vty_vty rho_vty) (upRen_vty_cty rho_cty)
           (upRen_vty_val rho_val) (upRen_vty_vrel rho_vrel)
           (upRen_vty_crel rho_crel) (up_ren_ren _ _ _ Eq_vty) Eq_cty Eq_val
           Eq_vrel Eq_crel s0)
  | PAllCT s0 =>
      congr_PAllCT
        (compRenRen_prop (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_val xi_val) (upRen_cty_vrel xi_vrel)
           (upRen_cty_crel xi_crel) (upRen_cty_vty zeta_vty)
           (upRen_cty_cty zeta_cty) (upRen_cty_val zeta_val)
           (upRen_cty_vrel zeta_vrel) (upRen_cty_crel zeta_crel)
           (upRen_cty_vty rho_vty) (upRen_cty_cty rho_cty)
           (upRen_cty_val rho_val) (upRen_cty_vrel rho_vrel)
           (upRen_cty_crel rho_crel) Eq_vty (up_ren_ren _ _ _ Eq_cty) Eq_val
           Eq_vrel Eq_crel s0)
  | PExCT s0 =>
      congr_PExCT
        (compRenRen_prop (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_val xi_val) (upRen_cty_vrel xi_vrel)
           (upRen_cty_crel xi_crel) (upRen_cty_vty zeta_vty)
           (upRen_cty_cty zeta_cty) (upRen_cty_val zeta_val)
           (upRen_cty_vrel zeta_vrel) (upRen_cty_crel zeta_crel)
           (upRen_cty_vty rho_vty) (upRen_cty_cty rho_cty)
           (upRen_cty_val rho_val) (upRen_cty_vrel rho_vrel)
           (upRen_cty_crel rho_crel) Eq_vty (up_ren_ren _ _ _ Eq_cty) Eq_val
           Eq_vrel Eq_crel s0)
  | PAllR s0 s1 s2 =>
      congr_PAllR
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
        (compRenRen_prop (upRen_vrel_vty xi_vty) (upRen_vrel_cty xi_cty)
           (upRen_vrel_val xi_val) (upRen_vrel_vrel xi_vrel)
           (upRen_vrel_crel xi_crel) (upRen_vrel_vty zeta_vty)
           (upRen_vrel_cty zeta_cty) (upRen_vrel_val zeta_val)
           (upRen_vrel_vrel zeta_vrel) (upRen_vrel_crel zeta_crel)
           (upRen_vrel_vty rho_vty) (upRen_vrel_cty rho_cty)
           (upRen_vrel_val rho_val) (upRen_vrel_vrel rho_vrel)
           (upRen_vrel_crel rho_crel) Eq_vty Eq_cty Eq_val
           (up_ren_ren _ _ _ Eq_vrel) Eq_crel s2)
  | PExR s0 s1 s2 =>
      congr_PExR
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
        (compRenRen_prop (upRen_vrel_vty xi_vty) (upRen_vrel_cty xi_cty)
           (upRen_vrel_val xi_val) (upRen_vrel_vrel xi_vrel)
           (upRen_vrel_crel xi_crel) (upRen_vrel_vty zeta_vty)
           (upRen_vrel_cty zeta_cty) (upRen_vrel_val zeta_val)
           (upRen_vrel_vrel zeta_vrel) (upRen_vrel_crel zeta_crel)
           (upRen_vrel_vty rho_vty) (upRen_vrel_cty rho_cty)
           (upRen_vrel_val rho_val) (upRen_vrel_vrel rho_vrel)
           (upRen_vrel_crel rho_crel) Eq_vty Eq_cty Eq_val
           (up_ren_ren _ _ _ Eq_vrel) Eq_crel s2)
  | PAllCR s0 s1 s2 =>
      congr_PAllCR
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
        (compRenRen_prop (upRen_crel_vty xi_vty) (upRen_crel_cty xi_cty)
           (upRen_crel_val xi_val) (upRen_crel_vrel xi_vrel)
           (upRen_crel_crel xi_crel) (upRen_crel_vty zeta_vty)
           (upRen_crel_cty zeta_cty) (upRen_crel_val zeta_val)
           (upRen_crel_vrel zeta_vrel) (upRen_crel_crel zeta_crel)
           (upRen_crel_vty rho_vty) (upRen_crel_cty rho_cty)
           (upRen_crel_val rho_val) (upRen_crel_vrel rho_vrel)
           (upRen_crel_crel rho_crel) Eq_vty Eq_cty Eq_val Eq_vrel
           (up_ren_ren _ _ _ Eq_crel) s2)
  | PExCR s0 s1 s2 =>
      congr_PExCR
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
        (compRenRen_prop (upRen_crel_vty xi_vty) (upRen_crel_cty xi_cty)
           (upRen_crel_val xi_val) (upRen_crel_vrel xi_vrel)
           (upRen_crel_crel xi_crel) (upRen_crel_vty zeta_vty)
           (upRen_crel_cty zeta_cty) (upRen_crel_val zeta_val)
           (upRen_crel_vrel zeta_vrel) (upRen_crel_crel zeta_crel)
           (upRen_crel_vty rho_vty) (upRen_crel_cty rho_cty)
           (upRen_crel_val rho_val) (upRen_crel_vrel rho_vrel)
           (upRen_crel_crel rho_crel) Eq_vty Eq_cty Eq_val Eq_vrel
           (up_ren_ren _ _ _ Eq_crel) s2)
  end.

Lemma up_ren_subst_vty_vrel (xi : nat -> nat) (tau : nat -> vrel)
  (theta : nat -> vrel) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_vty_vrel tau) (upRen_vty_vrel xi) x = up_vty_vrel theta x.
Proof.
exact (fun n => ap (ren_vrel shift id id id id) (Eq n)).
Qed.

Lemma up_ren_subst_vty_crel (xi : nat -> nat) (tau : nat -> crel)
  (theta : nat -> crel) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_vty_crel tau) (upRen_vty_crel xi) x = up_vty_crel theta x.
Proof.
exact (fun n => ap (ren_crel shift id id id id) (Eq n)).
Qed.

Lemma up_ren_subst_cty_vrel (xi : nat -> nat) (tau : nat -> vrel)
  (theta : nat -> vrel) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_cty_vrel tau) (upRen_cty_vrel xi) x = up_cty_vrel theta x.
Proof.
exact (fun n => ap (ren_vrel id shift id id id) (Eq n)).
Qed.

Lemma up_ren_subst_cty_crel (xi : nat -> nat) (tau : nat -> crel)
  (theta : nat -> crel) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_cty_crel tau) (upRen_cty_crel xi) x = up_cty_crel theta x.
Proof.
exact (fun n => ap (ren_crel id shift id id id) (Eq n)).
Qed.

Lemma up_ren_subst_val_vrel (xi : nat -> nat) (tau : nat -> vrel)
  (theta : nat -> vrel) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_val_vrel tau) (upRen_val_vrel xi) x = up_val_vrel theta x.
Proof.
exact (fun n => ap (ren_vrel id id shift id id) (Eq n)).
Qed.

Lemma up_ren_subst_val_crel (xi : nat -> nat) (tau : nat -> crel)
  (theta : nat -> crel) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_val_crel tau) (upRen_val_crel xi) x = up_val_crel theta x.
Proof.
exact (fun n => ap (ren_crel id id shift id id) (Eq n)).
Qed.

Lemma up_ren_subst_vrel_vty (xi : nat -> nat) (tau : nat -> vty)
  (theta : nat -> vty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_vrel_vty tau) (upRen_vrel_vty xi) x = up_vrel_vty theta x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma up_ren_subst_vrel_cty (xi : nat -> nat) (tau : nat -> cty)
  (theta : nat -> cty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_vrel_cty tau) (upRen_vrel_cty xi) x = up_vrel_cty theta x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma up_ren_subst_vrel_val (xi : nat -> nat) (tau : nat -> val)
  (theta : nat -> val) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_vrel_val tau) (upRen_vrel_val xi) x = up_vrel_val theta x.
Proof.
exact (fun n => ap (ren_val id id id) (Eq n)).
Qed.

Lemma up_ren_subst_vrel_vrel (xi : nat -> nat) (tau : nat -> vrel)
  (theta : nat -> vrel) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_vrel_vrel tau) (upRen_vrel_vrel xi) x = up_vrel_vrel theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_vrel id id id shift id) (Eq n')
       | O => eq_refl
       end).
Qed.

Lemma up_ren_subst_vrel_crel (xi : nat -> nat) (tau : nat -> crel)
  (theta : nat -> crel) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_vrel_crel tau) (upRen_vrel_crel xi) x = up_vrel_crel theta x.
Proof.
exact (fun n => ap (ren_crel id id id shift id) (Eq n)).
Qed.

Lemma up_ren_subst_crel_vty (xi : nat -> nat) (tau : nat -> vty)
  (theta : nat -> vty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_crel_vty tau) (upRen_crel_vty xi) x = up_crel_vty theta x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma up_ren_subst_crel_cty (xi : nat -> nat) (tau : nat -> cty)
  (theta : nat -> cty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_crel_cty tau) (upRen_crel_cty xi) x = up_crel_cty theta x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma up_ren_subst_crel_val (xi : nat -> nat) (tau : nat -> val)
  (theta : nat -> val) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_crel_val tau) (upRen_crel_val xi) x = up_crel_val theta x.
Proof.
exact (fun n => ap (ren_val id id id) (Eq n)).
Qed.

Lemma up_ren_subst_crel_vrel (xi : nat -> nat) (tau : nat -> vrel)
  (theta : nat -> vrel) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_crel_vrel tau) (upRen_crel_vrel xi) x = up_crel_vrel theta x.
Proof.
exact (fun n => ap (ren_vrel id id id id shift) (Eq n)).
Qed.

Lemma up_ren_subst_crel_crel (xi : nat -> nat) (tau : nat -> crel)
  (theta : nat -> crel) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_crel_crel tau) (upRen_crel_crel xi) x = up_crel_crel theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_crel id id id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_vrel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
(tau_vty : nat -> vty) (tau_cty : nat -> cty) (tau_val : nat -> val)
(tau_vrel : nat -> vrel) (tau_crel : nat -> crel) (theta_vty : nat -> vty)
(theta_cty : nat -> cty) (theta_val : nat -> val) (theta_vrel : nat -> vrel)
(theta_crel : nat -> crel)
(Eq_vty : forall x, funcomp tau_vty xi_vty x = theta_vty x)
(Eq_cty : forall x, funcomp tau_cty xi_cty x = theta_cty x)
(Eq_val : forall x, funcomp tau_val xi_val x = theta_val x)
(Eq_vrel : forall x, funcomp tau_vrel xi_vrel x = theta_vrel x)
(Eq_crel : forall x, funcomp tau_crel xi_crel x = theta_crel x) (s : vrel)
{struct s} :
subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel
  (ren_vrel xi_vty xi_cty xi_val xi_vrel xi_crel s) =
subst_vrel theta_vty theta_cty theta_val theta_vrel theta_crel s :=
  match s with
  | var_vrel s0 => Eq_vrel s0
  | VComp s0 s1 s2 =>
      congr_VComp
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
        (compRenSubst_prop (upRen_val_vty (upRen_val_vty xi_vty))
           (upRen_val_cty (upRen_val_cty xi_cty))
           (upRen_val_val (upRen_val_val xi_val))
           (upRen_val_vrel (upRen_val_vrel xi_vrel))
           (upRen_val_crel (upRen_val_crel xi_crel))
           (up_val_vty (up_val_vty tau_vty))
           (up_val_cty (up_val_cty tau_cty))
           (up_val_val (up_val_val tau_val))
           (up_val_vrel (up_val_vrel tau_vrel))
           (up_val_crel (up_val_crel tau_crel))
           (up_val_vty (up_val_vty theta_vty))
           (up_val_cty (up_val_cty theta_cty))
           (up_val_val (up_val_val theta_val))
           (up_val_vrel (up_val_vrel theta_vrel))
           (up_val_crel (up_val_crel theta_crel))
           (up_ren_subst_val_vty _ _ _ (up_ren_subst_val_vty _ _ _ Eq_vty))
           (up_ren_subst_val_cty _ _ _ (up_ren_subst_val_cty _ _ _ Eq_cty))
           (up_ren_subst_val_val _ _ _ (up_ren_subst_val_val _ _ _ Eq_val))
           (up_ren_subst_val_vrel _ _ _ (up_ren_subst_val_vrel _ _ _ Eq_vrel))
           (up_ren_subst_val_crel _ _ _ (up_ren_subst_val_crel _ _ _ Eq_crel))
           s2)
  end
with compRenSubst_crel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
(tau_vty : nat -> vty) (tau_cty : nat -> cty) (tau_val : nat -> val)
(tau_vrel : nat -> vrel) (tau_crel : nat -> crel) (theta_vty : nat -> vty)
(theta_cty : nat -> cty) (theta_val : nat -> val) (theta_vrel : nat -> vrel)
(theta_crel : nat -> crel)
(Eq_vty : forall x, funcomp tau_vty xi_vty x = theta_vty x)
(Eq_cty : forall x, funcomp tau_cty xi_cty x = theta_cty x)
(Eq_val : forall x, funcomp tau_val xi_val x = theta_val x)
(Eq_vrel : forall x, funcomp tau_vrel xi_vrel x = theta_vrel x)
(Eq_crel : forall x, funcomp tau_crel xi_crel x = theta_crel x) (s : crel)
{struct s} :
subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel
  (ren_crel xi_vty xi_cty xi_val xi_vrel xi_crel s) =
subst_crel theta_vty theta_cty theta_val theta_vrel theta_crel s :=
  match s with
  | var_crel s0 => Eq_crel s0
  | CComp s0 s1 s2 =>
      congr_CComp
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
        (compRenSubst_prop (upRen_val_vty (upRen_val_vty xi_vty))
           (upRen_val_cty (upRen_val_cty xi_cty))
           (upRen_val_val (upRen_val_val xi_val))
           (upRen_val_vrel (upRen_val_vrel xi_vrel))
           (upRen_val_crel (upRen_val_crel xi_crel))
           (up_val_vty (up_val_vty tau_vty))
           (up_val_cty (up_val_cty tau_cty))
           (up_val_val (up_val_val tau_val))
           (up_val_vrel (up_val_vrel tau_vrel))
           (up_val_crel (up_val_crel tau_crel))
           (up_val_vty (up_val_vty theta_vty))
           (up_val_cty (up_val_cty theta_cty))
           (up_val_val (up_val_val theta_val))
           (up_val_vrel (up_val_vrel theta_vrel))
           (up_val_crel (up_val_crel theta_crel))
           (up_ren_subst_val_vty _ _ _ (up_ren_subst_val_vty _ _ _ Eq_vty))
           (up_ren_subst_val_cty _ _ _ (up_ren_subst_val_cty _ _ _ Eq_cty))
           (up_ren_subst_val_val _ _ _ (up_ren_subst_val_val _ _ _ Eq_val))
           (up_ren_subst_val_vrel _ _ _ (up_ren_subst_val_vrel _ _ _ Eq_vrel))
           (up_ren_subst_val_crel _ _ _ (up_ren_subst_val_crel _ _ _ Eq_crel))
           s2)
  end
with compRenSubst_prop (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
(tau_vty : nat -> vty) (tau_cty : nat -> cty) (tau_val : nat -> val)
(tau_vrel : nat -> vrel) (tau_crel : nat -> crel) (theta_vty : nat -> vty)
(theta_cty : nat -> cty) (theta_val : nat -> val) (theta_vrel : nat -> vrel)
(theta_crel : nat -> crel)
(Eq_vty : forall x, funcomp tau_vty xi_vty x = theta_vty x)
(Eq_cty : forall x, funcomp tau_cty xi_cty x = theta_cty x)
(Eq_val : forall x, funcomp tau_val xi_val x = theta_val x)
(Eq_vrel : forall x, funcomp tau_vrel xi_vrel x = theta_vrel x)
(Eq_crel : forall x, funcomp tau_crel xi_crel x = theta_crel x) (s : prop)
{struct s} :
subst_prop tau_vty tau_cty tau_val tau_vrel tau_crel
  (ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel s) =
subst_prop theta_vty theta_cty theta_val theta_vrel theta_crel s :=
  match s with
  | PFalse => congr_PFalse
  | PAnd s0 s1 =>
      congr_PAnd
        (compRenSubst_prop xi_vty xi_cty xi_val xi_vrel xi_crel tau_vty
           tau_cty tau_val tau_vrel tau_crel theta_vty theta_cty theta_val
           theta_vrel theta_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s0)
        (compRenSubst_prop xi_vty xi_cty xi_val xi_vrel xi_crel tau_vty
           tau_cty tau_val tau_vrel tau_crel theta_vty theta_cty theta_val
           theta_vrel theta_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s1)
  | POr s0 s1 =>
      congr_POr
        (compRenSubst_prop xi_vty xi_cty xi_val xi_vrel xi_crel tau_vty
           tau_cty tau_val tau_vrel tau_crel theta_vty theta_cty theta_val
           theta_vrel theta_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s0)
        (compRenSubst_prop xi_vty xi_cty xi_val xi_vrel xi_crel tau_vty
           tau_cty tau_val tau_vrel tau_crel theta_vty theta_cty theta_val
           theta_vrel theta_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s1)
  | PImp s0 s1 =>
      congr_PImp
        (compRenSubst_prop xi_vty xi_cty xi_val xi_vrel xi_crel tau_vty
           tau_cty tau_val tau_vrel tau_crel theta_vty theta_cty theta_val
           theta_vrel theta_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s0)
        (compRenSubst_prop xi_vty xi_cty xi_val xi_vrel xi_crel tau_vty
           tau_cty tau_val tau_vrel tau_crel theta_vty theta_cty theta_val
           theta_vrel theta_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s1)
  | PEqV s0 s1 s2 =>
      congr_PEqV
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_val xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compRenSubst_val xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s2)
  | PEqC s0 s1 s2 =>
      congr_PEqC
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_comp xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compRenSubst_comp xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s2)
  | PRelV s0 s1 s2 =>
      congr_PRelV
        (compRenSubst_vrel xi_vty xi_cty xi_val xi_vrel xi_crel tau_vty
           tau_cty tau_val tau_vrel tau_crel theta_vty theta_cty theta_val
           theta_vrel theta_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s0)
        (compRenSubst_val xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compRenSubst_val xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s2)
  | PRelC s0 s1 s2 =>
      congr_PRelC
        (compRenSubst_crel xi_vty xi_cty xi_val xi_vrel xi_crel tau_vty
           tau_cty tau_val tau_vrel tau_crel theta_vty theta_cty theta_val
           theta_vrel theta_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s0)
        (compRenSubst_comp xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compRenSubst_comp xi_vty xi_cty xi_val tau_vty tau_cty tau_val
           theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s2)
  | PAllV s0 s1 =>
      congr_PAllV
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_prop (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (upRen_val_vrel xi_vrel)
           (upRen_val_crel xi_crel) (up_val_vty tau_vty) (up_val_cty tau_cty)
           (up_val_val tau_val) (up_val_vrel tau_vrel) (up_val_crel tau_crel)
           (up_val_vty theta_vty) (up_val_cty theta_cty)
           (up_val_val theta_val) (up_val_vrel theta_vrel)
           (up_val_crel theta_crel) (up_ren_subst_val_vty _ _ _ Eq_vty)
           (up_ren_subst_val_cty _ _ _ Eq_cty)
           (up_ren_subst_val_val _ _ _ Eq_val)
           (up_ren_subst_val_vrel _ _ _ Eq_vrel)
           (up_ren_subst_val_crel _ _ _ Eq_crel) s1)
  | PExV s0 s1 =>
      congr_PExV
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_prop (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (upRen_val_vrel xi_vrel)
           (upRen_val_crel xi_crel) (up_val_vty tau_vty) (up_val_cty tau_cty)
           (up_val_val tau_val) (up_val_vrel tau_vrel) (up_val_crel tau_crel)
           (up_val_vty theta_vty) (up_val_cty theta_cty)
           (up_val_val theta_val) (up_val_vrel theta_vrel)
           (up_val_crel theta_crel) (up_ren_subst_val_vty _ _ _ Eq_vty)
           (up_ren_subst_val_cty _ _ _ Eq_cty)
           (up_ren_subst_val_val _ _ _ Eq_val)
           (up_ren_subst_val_vrel _ _ _ Eq_vrel)
           (up_ren_subst_val_crel _ _ _ Eq_crel) s1)
  | PAllT s0 =>
      congr_PAllT
        (compRenSubst_prop (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_val xi_val) (upRen_vty_vrel xi_vrel)
           (upRen_vty_crel xi_crel) (up_vty_vty tau_vty) (up_vty_cty tau_cty)
           (up_vty_val tau_val) (up_vty_vrel tau_vrel) (up_vty_crel tau_crel)
           (up_vty_vty theta_vty) (up_vty_cty theta_cty)
           (up_vty_val theta_val) (up_vty_vrel theta_vrel)
           (up_vty_crel theta_crel) (up_ren_subst_vty_vty _ _ _ Eq_vty)
           (up_ren_subst_vty_cty _ _ _ Eq_cty)
           (up_ren_subst_vty_val _ _ _ Eq_val)
           (up_ren_subst_vty_vrel _ _ _ Eq_vrel)
           (up_ren_subst_vty_crel _ _ _ Eq_crel) s0)
  | PExT s0 =>
      congr_PExT
        (compRenSubst_prop (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_val xi_val) (upRen_vty_vrel xi_vrel)
           (upRen_vty_crel xi_crel) (up_vty_vty tau_vty) (up_vty_cty tau_cty)
           (up_vty_val tau_val) (up_vty_vrel tau_vrel) (up_vty_crel tau_crel)
           (up_vty_vty theta_vty) (up_vty_cty theta_cty)
           (up_vty_val theta_val) (up_vty_vrel theta_vrel)
           (up_vty_crel theta_crel) (up_ren_subst_vty_vty _ _ _ Eq_vty)
           (up_ren_subst_vty_cty _ _ _ Eq_cty)
           (up_ren_subst_vty_val _ _ _ Eq_val)
           (up_ren_subst_vty_vrel _ _ _ Eq_vrel)
           (up_ren_subst_vty_crel _ _ _ Eq_crel) s0)
  | PAllCT s0 =>
      congr_PAllCT
        (compRenSubst_prop (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_val xi_val) (upRen_cty_vrel xi_vrel)
           (upRen_cty_crel xi_crel) (up_cty_vty tau_vty) (up_cty_cty tau_cty)
           (up_cty_val tau_val) (up_cty_vrel tau_vrel) (up_cty_crel tau_crel)
           (up_cty_vty theta_vty) (up_cty_cty theta_cty)
           (up_cty_val theta_val) (up_cty_vrel theta_vrel)
           (up_cty_crel theta_crel) (up_ren_subst_cty_vty _ _ _ Eq_vty)
           (up_ren_subst_cty_cty _ _ _ Eq_cty)
           (up_ren_subst_cty_val _ _ _ Eq_val)
           (up_ren_subst_cty_vrel _ _ _ Eq_vrel)
           (up_ren_subst_cty_crel _ _ _ Eq_crel) s0)
  | PExCT s0 =>
      congr_PExCT
        (compRenSubst_prop (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_val xi_val) (upRen_cty_vrel xi_vrel)
           (upRen_cty_crel xi_crel) (up_cty_vty tau_vty) (up_cty_cty tau_cty)
           (up_cty_val tau_val) (up_cty_vrel tau_vrel) (up_cty_crel tau_crel)
           (up_cty_vty theta_vty) (up_cty_cty theta_cty)
           (up_cty_val theta_val) (up_cty_vrel theta_vrel)
           (up_cty_crel theta_crel) (up_ren_subst_cty_vty _ _ _ Eq_vty)
           (up_ren_subst_cty_cty _ _ _ Eq_cty)
           (up_ren_subst_cty_val _ _ _ Eq_val)
           (up_ren_subst_cty_vrel _ _ _ Eq_vrel)
           (up_ren_subst_cty_crel _ _ _ Eq_crel) s0)
  | PAllR s0 s1 s2 =>
      congr_PAllR
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
        (compRenSubst_prop (upRen_vrel_vty xi_vty) (upRen_vrel_cty xi_cty)
           (upRen_vrel_val xi_val) (upRen_vrel_vrel xi_vrel)
           (upRen_vrel_crel xi_crel) (up_vrel_vty tau_vty)
           (up_vrel_cty tau_cty) (up_vrel_val tau_val)
           (up_vrel_vrel tau_vrel) (up_vrel_crel tau_crel)
           (up_vrel_vty theta_vty) (up_vrel_cty theta_cty)
           (up_vrel_val theta_val) (up_vrel_vrel theta_vrel)
           (up_vrel_crel theta_crel) (up_ren_subst_vrel_vty _ _ _ Eq_vty)
           (up_ren_subst_vrel_cty _ _ _ Eq_cty)
           (up_ren_subst_vrel_val _ _ _ Eq_val)
           (up_ren_subst_vrel_vrel _ _ _ Eq_vrel)
           (up_ren_subst_vrel_crel _ _ _ Eq_crel) s2)
  | PExR s0 s1 s2 =>
      congr_PExR
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
        (compRenSubst_prop (upRen_vrel_vty xi_vty) (upRen_vrel_cty xi_cty)
           (upRen_vrel_val xi_val) (upRen_vrel_vrel xi_vrel)
           (upRen_vrel_crel xi_crel) (up_vrel_vty tau_vty)
           (up_vrel_cty tau_cty) (up_vrel_val tau_val)
           (up_vrel_vrel tau_vrel) (up_vrel_crel tau_crel)
           (up_vrel_vty theta_vty) (up_vrel_cty theta_cty)
           (up_vrel_val theta_val) (up_vrel_vrel theta_vrel)
           (up_vrel_crel theta_crel) (up_ren_subst_vrel_vty _ _ _ Eq_vty)
           (up_ren_subst_vrel_cty _ _ _ Eq_cty)
           (up_ren_subst_vrel_val _ _ _ Eq_val)
           (up_ren_subst_vrel_vrel _ _ _ Eq_vrel)
           (up_ren_subst_vrel_crel _ _ _ Eq_crel) s2)
  | PAllCR s0 s1 s2 =>
      congr_PAllCR
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
        (compRenSubst_prop (upRen_crel_vty xi_vty) (upRen_crel_cty xi_cty)
           (upRen_crel_val xi_val) (upRen_crel_vrel xi_vrel)
           (upRen_crel_crel xi_crel) (up_crel_vty tau_vty)
           (up_crel_cty tau_cty) (up_crel_val tau_val)
           (up_crel_vrel tau_vrel) (up_crel_crel tau_crel)
           (up_crel_vty theta_vty) (up_crel_cty theta_cty)
           (up_crel_val theta_val) (up_crel_vrel theta_vrel)
           (up_crel_crel theta_crel) (up_ren_subst_crel_vty _ _ _ Eq_vty)
           (up_ren_subst_crel_cty _ _ _ Eq_cty)
           (up_ren_subst_crel_val _ _ _ Eq_val)
           (up_ren_subst_crel_vrel _ _ _ Eq_vrel)
           (up_ren_subst_crel_crel _ _ _ Eq_crel) s2)
  | PExCR s0 s1 s2 =>
      congr_PExCR
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
        (compRenSubst_prop (upRen_crel_vty xi_vty) (upRen_crel_cty xi_cty)
           (upRen_crel_val xi_val) (upRen_crel_vrel xi_vrel)
           (upRen_crel_crel xi_crel) (up_crel_vty tau_vty)
           (up_crel_cty tau_cty) (up_crel_val tau_val)
           (up_crel_vrel tau_vrel) (up_crel_crel tau_crel)
           (up_crel_vty theta_vty) (up_crel_cty theta_cty)
           (up_crel_val theta_val) (up_crel_vrel theta_vrel)
           (up_crel_crel theta_crel) (up_ren_subst_crel_vty _ _ _ Eq_vty)
           (up_ren_subst_crel_cty _ _ _ Eq_cty)
           (up_ren_subst_crel_val _ _ _ Eq_val)
           (up_ren_subst_crel_vrel _ _ _ Eq_vrel)
           (up_ren_subst_crel_crel _ _ _ Eq_crel) s2)
  end.

Lemma up_subst_ren_vty_vrel (sigma : nat -> vrel) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) (zeta_vrel : nat -> nat)
  (zeta_crel : nat -> nat) (theta : nat -> vrel)
  (Eq : forall x,
        funcomp (ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
          sigma x = theta x) :
  forall x,
  funcomp
    (ren_vrel (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty)
       (upRen_vty_val zeta_val) (upRen_vty_vrel zeta_vrel)
       (upRen_vty_crel zeta_crel)) (up_vty_vrel sigma) x =
  up_vty_vrel theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_vrel shift id id id id (upRen_vty_vty zeta_vty)
            (upRen_vty_cty zeta_cty) (upRen_vty_val zeta_val)
            (upRen_vty_vrel zeta_vrel) (upRen_vty_crel zeta_crel)
            (funcomp shift zeta_vty) (funcomp id zeta_cty)
            (funcomp id zeta_val) (funcomp id zeta_vrel)
            (funcomp id zeta_crel) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_vrel zeta_vty zeta_cty zeta_val zeta_vrel
                  zeta_crel shift id id id id (funcomp shift zeta_vty)
                  (funcomp id zeta_cty) (funcomp id zeta_val)
                  (funcomp id zeta_vrel) (funcomp id zeta_crel)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_vrel shift id id id id) (Eq n)))).
Qed.

Lemma up_subst_ren_vty_crel (sigma : nat -> crel) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) (zeta_vrel : nat -> nat)
  (zeta_crel : nat -> nat) (theta : nat -> crel)
  (Eq : forall x,
        funcomp (ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
          sigma x = theta x) :
  forall x,
  funcomp
    (ren_crel (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty)
       (upRen_vty_val zeta_val) (upRen_vty_vrel zeta_vrel)
       (upRen_vty_crel zeta_crel)) (up_vty_crel sigma) x =
  up_vty_crel theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_crel shift id id id id (upRen_vty_vty zeta_vty)
            (upRen_vty_cty zeta_cty) (upRen_vty_val zeta_val)
            (upRen_vty_vrel zeta_vrel) (upRen_vty_crel zeta_crel)
            (funcomp shift zeta_vty) (funcomp id zeta_cty)
            (funcomp id zeta_val) (funcomp id zeta_vrel)
            (funcomp id zeta_crel) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_crel zeta_vty zeta_cty zeta_val zeta_vrel
                  zeta_crel shift id id id id (funcomp shift zeta_vty)
                  (funcomp id zeta_cty) (funcomp id zeta_val)
                  (funcomp id zeta_vrel) (funcomp id zeta_crel)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_crel shift id id id id) (Eq n)))).
Qed.

Lemma up_subst_ren_cty_vrel (sigma : nat -> vrel) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) (zeta_vrel : nat -> nat)
  (zeta_crel : nat -> nat) (theta : nat -> vrel)
  (Eq : forall x,
        funcomp (ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
          sigma x = theta x) :
  forall x,
  funcomp
    (ren_vrel (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty)
       (upRen_cty_val zeta_val) (upRen_cty_vrel zeta_vrel)
       (upRen_cty_crel zeta_crel)) (up_cty_vrel sigma) x =
  up_cty_vrel theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_vrel id shift id id id (upRen_cty_vty zeta_vty)
            (upRen_cty_cty zeta_cty) (upRen_cty_val zeta_val)
            (upRen_cty_vrel zeta_vrel) (upRen_cty_crel zeta_crel)
            (funcomp id zeta_vty) (funcomp shift zeta_cty)
            (funcomp id zeta_val) (funcomp id zeta_vrel)
            (funcomp id zeta_crel) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_vrel zeta_vty zeta_cty zeta_val zeta_vrel
                  zeta_crel id shift id id id (funcomp id zeta_vty)
                  (funcomp shift zeta_cty) (funcomp id zeta_val)
                  (funcomp id zeta_vrel) (funcomp id zeta_crel)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_vrel id shift id id id) (Eq n)))).
Qed.

Lemma up_subst_ren_cty_crel (sigma : nat -> crel) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) (zeta_vrel : nat -> nat)
  (zeta_crel : nat -> nat) (theta : nat -> crel)
  (Eq : forall x,
        funcomp (ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
          sigma x = theta x) :
  forall x,
  funcomp
    (ren_crel (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty)
       (upRen_cty_val zeta_val) (upRen_cty_vrel zeta_vrel)
       (upRen_cty_crel zeta_crel)) (up_cty_crel sigma) x =
  up_cty_crel theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_crel id shift id id id (upRen_cty_vty zeta_vty)
            (upRen_cty_cty zeta_cty) (upRen_cty_val zeta_val)
            (upRen_cty_vrel zeta_vrel) (upRen_cty_crel zeta_crel)
            (funcomp id zeta_vty) (funcomp shift zeta_cty)
            (funcomp id zeta_val) (funcomp id zeta_vrel)
            (funcomp id zeta_crel) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_crel zeta_vty zeta_cty zeta_val zeta_vrel
                  zeta_crel id shift id id id (funcomp id zeta_vty)
                  (funcomp shift zeta_cty) (funcomp id zeta_val)
                  (funcomp id zeta_vrel) (funcomp id zeta_crel)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_crel id shift id id id) (Eq n)))).
Qed.

Lemma up_subst_ren_val_vrel (sigma : nat -> vrel) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) (zeta_vrel : nat -> nat)
  (zeta_crel : nat -> nat) (theta : nat -> vrel)
  (Eq : forall x,
        funcomp (ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
          sigma x = theta x) :
  forall x,
  funcomp
    (ren_vrel (upRen_val_vty zeta_vty) (upRen_val_cty zeta_cty)
       (upRen_val_val zeta_val) (upRen_val_vrel zeta_vrel)
       (upRen_val_crel zeta_crel)) (up_val_vrel sigma) x =
  up_val_vrel theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_vrel id id shift id id (upRen_val_vty zeta_vty)
            (upRen_val_cty zeta_cty) (upRen_val_val zeta_val)
            (upRen_val_vrel zeta_vrel) (upRen_val_crel zeta_crel)
            (funcomp id zeta_vty) (funcomp id zeta_cty)
            (funcomp shift zeta_val) (funcomp id zeta_vrel)
            (funcomp id zeta_crel) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_vrel zeta_vty zeta_cty zeta_val zeta_vrel
                  zeta_crel id id shift id id (funcomp id zeta_vty)
                  (funcomp id zeta_cty) (funcomp shift zeta_val)
                  (funcomp id zeta_vrel) (funcomp id zeta_crel)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_vrel id id shift id id) (Eq n)))).
Qed.

Lemma up_subst_ren_val_crel (sigma : nat -> crel) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) (zeta_vrel : nat -> nat)
  (zeta_crel : nat -> nat) (theta : nat -> crel)
  (Eq : forall x,
        funcomp (ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
          sigma x = theta x) :
  forall x,
  funcomp
    (ren_crel (upRen_val_vty zeta_vty) (upRen_val_cty zeta_cty)
       (upRen_val_val zeta_val) (upRen_val_vrel zeta_vrel)
       (upRen_val_crel zeta_crel)) (up_val_crel sigma) x =
  up_val_crel theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_crel id id shift id id (upRen_val_vty zeta_vty)
            (upRen_val_cty zeta_cty) (upRen_val_val zeta_val)
            (upRen_val_vrel zeta_vrel) (upRen_val_crel zeta_crel)
            (funcomp id zeta_vty) (funcomp id zeta_cty)
            (funcomp shift zeta_val) (funcomp id zeta_vrel)
            (funcomp id zeta_crel) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_crel zeta_vty zeta_cty zeta_val zeta_vrel
                  zeta_crel id id shift id id (funcomp id zeta_vty)
                  (funcomp id zeta_cty) (funcomp shift zeta_val)
                  (funcomp id zeta_vrel) (funcomp id zeta_crel)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_crel id id shift id id) (Eq n)))).
Qed.

Lemma up_subst_ren_vrel_vty (sigma : nat -> vty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> vty)
  (Eq : forall x, funcomp (ren_vty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_vty (upRen_vrel_vty zeta_vty) (upRen_vrel_cty zeta_cty))
    (up_vrel_vty sigma) x = up_vrel_vty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_vty id id (upRen_vrel_vty zeta_vty)
            (upRen_vrel_cty zeta_cty) (funcomp id zeta_vty)
            (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_vty zeta_vty zeta_cty id id (funcomp id zeta_vty)
                  (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
                  (sigma n))) (ap (ren_vty id id) (Eq n)))).
Qed.

Lemma up_subst_ren_vrel_cty (sigma : nat -> cty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> cty)
  (Eq : forall x, funcomp (ren_cty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_cty (upRen_vrel_vty zeta_vty) (upRen_vrel_cty zeta_cty))
    (up_vrel_cty sigma) x = up_vrel_cty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_cty id id (upRen_vrel_vty zeta_vty)
            (upRen_vrel_cty zeta_cty) (funcomp id zeta_vty)
            (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_cty zeta_vty zeta_cty id id (funcomp id zeta_vty)
                  (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
                  (sigma n))) (ap (ren_cty id id) (Eq n)))).
Qed.

Lemma up_subst_ren_vrel_val (sigma : nat -> val) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) (theta : nat -> val)
  (Eq : forall x,
        funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma x = theta x) :
  forall x,
  funcomp
    (ren_val (upRen_vrel_vty zeta_vty) (upRen_vrel_cty zeta_cty)
       (upRen_vrel_val zeta_val)) (up_vrel_val sigma) x = up_vrel_val theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_val id id id (upRen_vrel_vty zeta_vty)
            (upRen_vrel_cty zeta_cty) (upRen_vrel_val zeta_val)
            (funcomp id zeta_vty) (funcomp id zeta_cty) (funcomp id zeta_val)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_val zeta_vty zeta_cty zeta_val id id id
                  (funcomp id zeta_vty) (funcomp id zeta_cty)
                  (funcomp id zeta_val) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_val id id id) (Eq n)))).
Qed.

Lemma up_subst_ren_vrel_vrel (sigma : nat -> vrel) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) (zeta_vrel : nat -> nat)
  (zeta_crel : nat -> nat) (theta : nat -> vrel)
  (Eq : forall x,
        funcomp (ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
          sigma x = theta x) :
  forall x,
  funcomp
    (ren_vrel (upRen_vrel_vty zeta_vty) (upRen_vrel_cty zeta_cty)
       (upRen_vrel_val zeta_val) (upRen_vrel_vrel zeta_vrel)
       (upRen_vrel_crel zeta_crel)) (up_vrel_vrel sigma) x =
  up_vrel_vrel theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_vrel id id id shift id (upRen_vrel_vty zeta_vty)
                (upRen_vrel_cty zeta_cty) (upRen_vrel_val zeta_val)
                (upRen_vrel_vrel zeta_vrel) (upRen_vrel_crel zeta_crel)
                (funcomp id zeta_vty) (funcomp id zeta_cty)
                (funcomp id zeta_val) (funcomp shift zeta_vrel)
                (funcomp id zeta_crel) (fun x => eq_refl) (fun x => eq_refl)
                (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_vrel zeta_vty zeta_cty zeta_val zeta_vrel
                      zeta_crel id id id shift id (funcomp id zeta_vty)
                      (funcomp id zeta_cty) (funcomp id zeta_val)
                      (funcomp shift zeta_vrel) (funcomp id zeta_crel)
                      (fun x => eq_refl) (fun x => eq_refl)
                      (fun x => eq_refl) (fun x => eq_refl)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_vrel id id id shift id) (Eq n')))
       | O => eq_refl
       end).
Qed.

Lemma up_subst_ren_vrel_crel (sigma : nat -> crel) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) (zeta_vrel : nat -> nat)
  (zeta_crel : nat -> nat) (theta : nat -> crel)
  (Eq : forall x,
        funcomp (ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
          sigma x = theta x) :
  forall x,
  funcomp
    (ren_crel (upRen_vrel_vty zeta_vty) (upRen_vrel_cty zeta_cty)
       (upRen_vrel_val zeta_val) (upRen_vrel_vrel zeta_vrel)
       (upRen_vrel_crel zeta_crel)) (up_vrel_crel sigma) x =
  up_vrel_crel theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_crel id id id shift id (upRen_vrel_vty zeta_vty)
            (upRen_vrel_cty zeta_cty) (upRen_vrel_val zeta_val)
            (upRen_vrel_vrel zeta_vrel) (upRen_vrel_crel zeta_crel)
            (funcomp id zeta_vty) (funcomp id zeta_cty) (funcomp id zeta_val)
            (funcomp shift zeta_vrel) (funcomp id zeta_crel)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_crel zeta_vty zeta_cty zeta_val zeta_vrel
                  zeta_crel id id id shift id (funcomp id zeta_vty)
                  (funcomp id zeta_cty) (funcomp id zeta_val)
                  (funcomp shift zeta_vrel) (funcomp id zeta_crel)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_crel id id id shift id) (Eq n)))).
Qed.

Lemma up_subst_ren_crel_vty (sigma : nat -> vty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> vty)
  (Eq : forall x, funcomp (ren_vty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_vty (upRen_crel_vty zeta_vty) (upRen_crel_cty zeta_cty))
    (up_crel_vty sigma) x = up_crel_vty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_vty id id (upRen_crel_vty zeta_vty)
            (upRen_crel_cty zeta_cty) (funcomp id zeta_vty)
            (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_vty zeta_vty zeta_cty id id (funcomp id zeta_vty)
                  (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
                  (sigma n))) (ap (ren_vty id id) (Eq n)))).
Qed.

Lemma up_subst_ren_crel_cty (sigma : nat -> cty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> cty)
  (Eq : forall x, funcomp (ren_cty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_cty (upRen_crel_vty zeta_vty) (upRen_crel_cty zeta_cty))
    (up_crel_cty sigma) x = up_crel_cty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_cty id id (upRen_crel_vty zeta_vty)
            (upRen_crel_cty zeta_cty) (funcomp id zeta_vty)
            (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_cty zeta_vty zeta_cty id id (funcomp id zeta_vty)
                  (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
                  (sigma n))) (ap (ren_cty id id) (Eq n)))).
Qed.

Lemma up_subst_ren_crel_val (sigma : nat -> val) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) (theta : nat -> val)
  (Eq : forall x,
        funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma x = theta x) :
  forall x,
  funcomp
    (ren_val (upRen_crel_vty zeta_vty) (upRen_crel_cty zeta_cty)
       (upRen_crel_val zeta_val)) (up_crel_val sigma) x = up_crel_val theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_val id id id (upRen_crel_vty zeta_vty)
            (upRen_crel_cty zeta_cty) (upRen_crel_val zeta_val)
            (funcomp id zeta_vty) (funcomp id zeta_cty) (funcomp id zeta_val)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_val zeta_vty zeta_cty zeta_val id id id
                  (funcomp id zeta_vty) (funcomp id zeta_cty)
                  (funcomp id zeta_val) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_val id id id) (Eq n)))).
Qed.

Lemma up_subst_ren_crel_vrel (sigma : nat -> vrel) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) (zeta_vrel : nat -> nat)
  (zeta_crel : nat -> nat) (theta : nat -> vrel)
  (Eq : forall x,
        funcomp (ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
          sigma x = theta x) :
  forall x,
  funcomp
    (ren_vrel (upRen_crel_vty zeta_vty) (upRen_crel_cty zeta_cty)
       (upRen_crel_val zeta_val) (upRen_crel_vrel zeta_vrel)
       (upRen_crel_crel zeta_crel)) (up_crel_vrel sigma) x =
  up_crel_vrel theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_vrel id id id id shift (upRen_crel_vty zeta_vty)
            (upRen_crel_cty zeta_cty) (upRen_crel_val zeta_val)
            (upRen_crel_vrel zeta_vrel) (upRen_crel_crel zeta_crel)
            (funcomp id zeta_vty) (funcomp id zeta_cty) (funcomp id zeta_val)
            (funcomp id zeta_vrel) (funcomp shift zeta_crel)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_vrel zeta_vty zeta_cty zeta_val zeta_vrel
                  zeta_crel id id id id shift (funcomp id zeta_vty)
                  (funcomp id zeta_cty) (funcomp id zeta_val)
                  (funcomp id zeta_vrel) (funcomp shift zeta_crel)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_vrel id id id id shift) (Eq n)))).
Qed.

Lemma up_subst_ren_crel_crel (sigma : nat -> crel) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_val : nat -> nat) (zeta_vrel : nat -> nat)
  (zeta_crel : nat -> nat) (theta : nat -> crel)
  (Eq : forall x,
        funcomp (ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
          sigma x = theta x) :
  forall x,
  funcomp
    (ren_crel (upRen_crel_vty zeta_vty) (upRen_crel_cty zeta_cty)
       (upRen_crel_val zeta_val) (upRen_crel_vrel zeta_vrel)
       (upRen_crel_crel zeta_crel)) (up_crel_crel sigma) x =
  up_crel_crel theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_crel id id id id shift (upRen_crel_vty zeta_vty)
                (upRen_crel_cty zeta_cty) (upRen_crel_val zeta_val)
                (upRen_crel_vrel zeta_vrel) (upRen_crel_crel zeta_crel)
                (funcomp id zeta_vty) (funcomp id zeta_cty)
                (funcomp id zeta_val) (funcomp id zeta_vrel)
                (funcomp shift zeta_crel) (fun x => eq_refl)
                (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_crel zeta_vty zeta_cty zeta_val zeta_vrel
                      zeta_crel id id id id shift (funcomp id zeta_vty)
                      (funcomp id zeta_cty) (funcomp id zeta_val)
                      (funcomp id zeta_vrel) (funcomp shift zeta_crel)
                      (fun x => eq_refl) (fun x => eq_refl)
                      (fun x => eq_refl) (fun x => eq_refl)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_crel id id id id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_vrel (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
(sigma_crel : nat -> crel) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(zeta_val : nat -> nat) (zeta_vrel : nat -> nat) (zeta_crel : nat -> nat)
(theta_vty : nat -> vty) (theta_cty : nat -> cty) (theta_val : nat -> val)
(theta_vrel : nat -> vrel) (theta_crel : nat -> crel)
(Eq_vty : forall x,
          funcomp (ren_vty zeta_vty zeta_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (ren_cty zeta_vty zeta_cty) sigma_cty x = theta_cty x)
(Eq_val : forall x,
          funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma_val x =
          theta_val x)
(Eq_vrel : forall x,
           funcomp (ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
             sigma_vrel x = theta_vrel x)
(Eq_crel : forall x,
           funcomp (ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
             sigma_crel x = theta_crel x) (s : vrel) {struct s} :
ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
  (subst_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s) =
subst_vrel theta_vty theta_cty theta_val theta_vrel theta_crel s :=
  match s with
  | var_vrel s0 => Eq_vrel s0
  | VComp s0 s1 s2 =>
      congr_VComp
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
        (compSubstRen_prop (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (up_val_vrel (up_val_vrel sigma_vrel))
           (up_val_crel (up_val_crel sigma_crel))
           (upRen_val_vty (upRen_val_vty zeta_vty))
           (upRen_val_cty (upRen_val_cty zeta_cty))
           (upRen_val_val (upRen_val_val zeta_val))
           (upRen_val_vrel (upRen_val_vrel zeta_vrel))
           (upRen_val_crel (upRen_val_crel zeta_crel))
           (up_val_vty (up_val_vty theta_vty))
           (up_val_cty (up_val_cty theta_cty))
           (up_val_val (up_val_val theta_val))
           (up_val_vrel (up_val_vrel theta_vrel))
           (up_val_crel (up_val_crel theta_crel))
           (up_subst_ren_val_vty _ _ _ _
              (up_subst_ren_val_vty _ _ _ _ Eq_vty))
           (up_subst_ren_val_cty _ _ _ _
              (up_subst_ren_val_cty _ _ _ _ Eq_cty))
           (up_subst_ren_val_val _ _ _ _ _
              (up_subst_ren_val_val _ _ _ _ _ Eq_val))
           (up_subst_ren_val_vrel _ _ _ _ _ _ _
              (up_subst_ren_val_vrel _ _ _ _ _ _ _ Eq_vrel))
           (up_subst_ren_val_crel _ _ _ _ _ _ _
              (up_subst_ren_val_crel _ _ _ _ _ _ _ Eq_crel)) s2)
  end
with compSubstRen_crel (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
(sigma_crel : nat -> crel) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(zeta_val : nat -> nat) (zeta_vrel : nat -> nat) (zeta_crel : nat -> nat)
(theta_vty : nat -> vty) (theta_cty : nat -> cty) (theta_val : nat -> val)
(theta_vrel : nat -> vrel) (theta_crel : nat -> crel)
(Eq_vty : forall x,
          funcomp (ren_vty zeta_vty zeta_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (ren_cty zeta_vty zeta_cty) sigma_cty x = theta_cty x)
(Eq_val : forall x,
          funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma_val x =
          theta_val x)
(Eq_vrel : forall x,
           funcomp (ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
             sigma_vrel x = theta_vrel x)
(Eq_crel : forall x,
           funcomp (ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
             sigma_crel x = theta_crel x) (s : crel) {struct s} :
ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
  (subst_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s) =
subst_crel theta_vty theta_cty theta_val theta_vrel theta_crel s :=
  match s with
  | var_crel s0 => Eq_crel s0
  | CComp s0 s1 s2 =>
      congr_CComp
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
        (compSubstRen_prop (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (up_val_vrel (up_val_vrel sigma_vrel))
           (up_val_crel (up_val_crel sigma_crel))
           (upRen_val_vty (upRen_val_vty zeta_vty))
           (upRen_val_cty (upRen_val_cty zeta_cty))
           (upRen_val_val (upRen_val_val zeta_val))
           (upRen_val_vrel (upRen_val_vrel zeta_vrel))
           (upRen_val_crel (upRen_val_crel zeta_crel))
           (up_val_vty (up_val_vty theta_vty))
           (up_val_cty (up_val_cty theta_cty))
           (up_val_val (up_val_val theta_val))
           (up_val_vrel (up_val_vrel theta_vrel))
           (up_val_crel (up_val_crel theta_crel))
           (up_subst_ren_val_vty _ _ _ _
              (up_subst_ren_val_vty _ _ _ _ Eq_vty))
           (up_subst_ren_val_cty _ _ _ _
              (up_subst_ren_val_cty _ _ _ _ Eq_cty))
           (up_subst_ren_val_val _ _ _ _ _
              (up_subst_ren_val_val _ _ _ _ _ Eq_val))
           (up_subst_ren_val_vrel _ _ _ _ _ _ _
              (up_subst_ren_val_vrel _ _ _ _ _ _ _ Eq_vrel))
           (up_subst_ren_val_crel _ _ _ _ _ _ _
              (up_subst_ren_val_crel _ _ _ _ _ _ _ Eq_crel)) s2)
  end
with compSubstRen_prop (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
(sigma_crel : nat -> crel) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(zeta_val : nat -> nat) (zeta_vrel : nat -> nat) (zeta_crel : nat -> nat)
(theta_vty : nat -> vty) (theta_cty : nat -> cty) (theta_val : nat -> val)
(theta_vrel : nat -> vrel) (theta_crel : nat -> crel)
(Eq_vty : forall x,
          funcomp (ren_vty zeta_vty zeta_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (ren_cty zeta_vty zeta_cty) sigma_cty x = theta_cty x)
(Eq_val : forall x,
          funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma_val x =
          theta_val x)
(Eq_vrel : forall x,
           funcomp (ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
             sigma_vrel x = theta_vrel x)
(Eq_crel : forall x,
           funcomp (ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
             sigma_crel x = theta_crel x) (s : prop) {struct s} :
ren_prop zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
  (subst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s) =
subst_prop theta_vty theta_cty theta_val theta_vrel theta_crel s :=
  match s with
  | PFalse => congr_PFalse
  | PAnd s0 s1 =>
      congr_PAnd
        (compSubstRen_prop sigma_vty sigma_cty sigma_val sigma_vrel
           sigma_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
           theta_vty theta_cty theta_val theta_vrel theta_crel Eq_vty Eq_cty
           Eq_val Eq_vrel Eq_crel s0)
        (compSubstRen_prop sigma_vty sigma_cty sigma_val sigma_vrel
           sigma_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
           theta_vty theta_cty theta_val theta_vrel theta_crel Eq_vty Eq_cty
           Eq_val Eq_vrel Eq_crel s1)
  | POr s0 s1 =>
      congr_POr
        (compSubstRen_prop sigma_vty sigma_cty sigma_val sigma_vrel
           sigma_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
           theta_vty theta_cty theta_val theta_vrel theta_crel Eq_vty Eq_cty
           Eq_val Eq_vrel Eq_crel s0)
        (compSubstRen_prop sigma_vty sigma_cty sigma_val sigma_vrel
           sigma_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
           theta_vty theta_cty theta_val theta_vrel theta_crel Eq_vty Eq_cty
           Eq_val Eq_vrel Eq_crel s1)
  | PImp s0 s1 =>
      congr_PImp
        (compSubstRen_prop sigma_vty sigma_cty sigma_val sigma_vrel
           sigma_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
           theta_vty theta_cty theta_val theta_vrel theta_crel Eq_vty Eq_cty
           Eq_val Eq_vrel Eq_crel s0)
        (compSubstRen_prop sigma_vty sigma_cty sigma_val sigma_vrel
           sigma_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
           theta_vty theta_cty theta_val theta_vrel theta_crel Eq_vty Eq_cty
           Eq_val Eq_vrel Eq_crel s1)
  | PEqV s0 s1 s2 =>
      congr_PEqV
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_val sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compSubstRen_val sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s2)
  | PEqC s0 s1 s2 =>
      congr_PEqC
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_comp sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compSubstRen_comp sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s2)
  | PRelV s0 s1 s2 =>
      congr_PRelV
        (compSubstRen_vrel sigma_vty sigma_cty sigma_val sigma_vrel
           sigma_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
           theta_vty theta_cty theta_val theta_vrel theta_crel Eq_vty Eq_cty
           Eq_val Eq_vrel Eq_crel s0)
        (compSubstRen_val sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compSubstRen_val sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s2)
  | PRelC s0 s1 s2 =>
      congr_PRelC
        (compSubstRen_crel sigma_vty sigma_cty sigma_val sigma_vrel
           sigma_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
           theta_vty theta_cty theta_val theta_vrel theta_crel Eq_vty Eq_cty
           Eq_val Eq_vrel Eq_crel s0)
        (compSubstRen_comp sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compSubstRen_comp sigma_vty sigma_cty sigma_val zeta_vty zeta_cty
           zeta_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s2)
  | PAllV s0 s1 =>
      congr_PAllV
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_prop (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (up_val_vrel sigma_vrel)
           (up_val_crel sigma_crel) (upRen_val_vty zeta_vty)
           (upRen_val_cty zeta_cty) (upRen_val_val zeta_val)
           (upRen_val_vrel zeta_vrel) (upRen_val_crel zeta_crel)
           (up_val_vty theta_vty) (up_val_cty theta_cty)
           (up_val_val theta_val) (up_val_vrel theta_vrel)
           (up_val_crel theta_crel) (up_subst_ren_val_vty _ _ _ _ Eq_vty)
           (up_subst_ren_val_cty _ _ _ _ Eq_cty)
           (up_subst_ren_val_val _ _ _ _ _ Eq_val)
           (up_subst_ren_val_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_ren_val_crel _ _ _ _ _ _ _ Eq_crel) s1)
  | PExV s0 s1 =>
      congr_PExV
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_prop (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (up_val_vrel sigma_vrel)
           (up_val_crel sigma_crel) (upRen_val_vty zeta_vty)
           (upRen_val_cty zeta_cty) (upRen_val_val zeta_val)
           (upRen_val_vrel zeta_vrel) (upRen_val_crel zeta_crel)
           (up_val_vty theta_vty) (up_val_cty theta_cty)
           (up_val_val theta_val) (up_val_vrel theta_vrel)
           (up_val_crel theta_crel) (up_subst_ren_val_vty _ _ _ _ Eq_vty)
           (up_subst_ren_val_cty _ _ _ _ Eq_cty)
           (up_subst_ren_val_val _ _ _ _ _ Eq_val)
           (up_subst_ren_val_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_ren_val_crel _ _ _ _ _ _ _ Eq_crel) s1)
  | PAllT s0 =>
      congr_PAllT
        (compSubstRen_prop (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_val sigma_val) (up_vty_vrel sigma_vrel)
           (up_vty_crel sigma_crel) (upRen_vty_vty zeta_vty)
           (upRen_vty_cty zeta_cty) (upRen_vty_val zeta_val)
           (upRen_vty_vrel zeta_vrel) (upRen_vty_crel zeta_crel)
           (up_vty_vty theta_vty) (up_vty_cty theta_cty)
           (up_vty_val theta_val) (up_vty_vrel theta_vrel)
           (up_vty_crel theta_crel) (up_subst_ren_vty_vty _ _ _ _ Eq_vty)
           (up_subst_ren_vty_cty _ _ _ _ Eq_cty)
           (up_subst_ren_vty_val _ _ _ _ _ Eq_val)
           (up_subst_ren_vty_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_ren_vty_crel _ _ _ _ _ _ _ Eq_crel) s0)
  | PExT s0 =>
      congr_PExT
        (compSubstRen_prop (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_val sigma_val) (up_vty_vrel sigma_vrel)
           (up_vty_crel sigma_crel) (upRen_vty_vty zeta_vty)
           (upRen_vty_cty zeta_cty) (upRen_vty_val zeta_val)
           (upRen_vty_vrel zeta_vrel) (upRen_vty_crel zeta_crel)
           (up_vty_vty theta_vty) (up_vty_cty theta_cty)
           (up_vty_val theta_val) (up_vty_vrel theta_vrel)
           (up_vty_crel theta_crel) (up_subst_ren_vty_vty _ _ _ _ Eq_vty)
           (up_subst_ren_vty_cty _ _ _ _ Eq_cty)
           (up_subst_ren_vty_val _ _ _ _ _ Eq_val)
           (up_subst_ren_vty_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_ren_vty_crel _ _ _ _ _ _ _ Eq_crel) s0)
  | PAllCT s0 =>
      congr_PAllCT
        (compSubstRen_prop (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_val sigma_val) (up_cty_vrel sigma_vrel)
           (up_cty_crel sigma_crel) (upRen_cty_vty zeta_vty)
           (upRen_cty_cty zeta_cty) (upRen_cty_val zeta_val)
           (upRen_cty_vrel zeta_vrel) (upRen_cty_crel zeta_crel)
           (up_cty_vty theta_vty) (up_cty_cty theta_cty)
           (up_cty_val theta_val) (up_cty_vrel theta_vrel)
           (up_cty_crel theta_crel) (up_subst_ren_cty_vty _ _ _ _ Eq_vty)
           (up_subst_ren_cty_cty _ _ _ _ Eq_cty)
           (up_subst_ren_cty_val _ _ _ _ _ Eq_val)
           (up_subst_ren_cty_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_ren_cty_crel _ _ _ _ _ _ _ Eq_crel) s0)
  | PExCT s0 =>
      congr_PExCT
        (compSubstRen_prop (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_val sigma_val) (up_cty_vrel sigma_vrel)
           (up_cty_crel sigma_crel) (upRen_cty_vty zeta_vty)
           (upRen_cty_cty zeta_cty) (upRen_cty_val zeta_val)
           (upRen_cty_vrel zeta_vrel) (upRen_cty_crel zeta_crel)
           (up_cty_vty theta_vty) (up_cty_cty theta_cty)
           (up_cty_val theta_val) (up_cty_vrel theta_vrel)
           (up_cty_crel theta_crel) (up_subst_ren_cty_vty _ _ _ _ Eq_vty)
           (up_subst_ren_cty_cty _ _ _ _ Eq_cty)
           (up_subst_ren_cty_val _ _ _ _ _ Eq_val)
           (up_subst_ren_cty_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_ren_cty_crel _ _ _ _ _ _ _ Eq_crel) s0)
  | PAllR s0 s1 s2 =>
      congr_PAllR
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
        (compSubstRen_prop (up_vrel_vty sigma_vty) (up_vrel_cty sigma_cty)
           (up_vrel_val sigma_val) (up_vrel_vrel sigma_vrel)
           (up_vrel_crel sigma_crel) (upRen_vrel_vty zeta_vty)
           (upRen_vrel_cty zeta_cty) (upRen_vrel_val zeta_val)
           (upRen_vrel_vrel zeta_vrel) (upRen_vrel_crel zeta_crel)
           (up_vrel_vty theta_vty) (up_vrel_cty theta_cty)
           (up_vrel_val theta_val) (up_vrel_vrel theta_vrel)
           (up_vrel_crel theta_crel) (up_subst_ren_vrel_vty _ _ _ _ Eq_vty)
           (up_subst_ren_vrel_cty _ _ _ _ Eq_cty)
           (up_subst_ren_vrel_val _ _ _ _ _ Eq_val)
           (up_subst_ren_vrel_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_ren_vrel_crel _ _ _ _ _ _ _ Eq_crel) s2)
  | PExR s0 s1 s2 =>
      congr_PExR
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
        (compSubstRen_prop (up_vrel_vty sigma_vty) (up_vrel_cty sigma_cty)
           (up_vrel_val sigma_val) (up_vrel_vrel sigma_vrel)
           (up_vrel_crel sigma_crel) (upRen_vrel_vty zeta_vty)
           (upRen_vrel_cty zeta_cty) (upRen_vrel_val zeta_val)
           (upRen_vrel_vrel zeta_vrel) (upRen_vrel_crel zeta_crel)
           (up_vrel_vty theta_vty) (up_vrel_cty theta_cty)
           (up_vrel_val theta_val) (up_vrel_vrel theta_vrel)
           (up_vrel_crel theta_crel) (up_subst_ren_vrel_vty _ _ _ _ Eq_vty)
           (up_subst_ren_vrel_cty _ _ _ _ Eq_cty)
           (up_subst_ren_vrel_val _ _ _ _ _ Eq_val)
           (up_subst_ren_vrel_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_ren_vrel_crel _ _ _ _ _ _ _ Eq_crel) s2)
  | PAllCR s0 s1 s2 =>
      congr_PAllCR
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
        (compSubstRen_prop (up_crel_vty sigma_vty) (up_crel_cty sigma_cty)
           (up_crel_val sigma_val) (up_crel_vrel sigma_vrel)
           (up_crel_crel sigma_crel) (upRen_crel_vty zeta_vty)
           (upRen_crel_cty zeta_cty) (upRen_crel_val zeta_val)
           (upRen_crel_vrel zeta_vrel) (upRen_crel_crel zeta_crel)
           (up_crel_vty theta_vty) (up_crel_cty theta_cty)
           (up_crel_val theta_val) (up_crel_vrel theta_vrel)
           (up_crel_crel theta_crel) (up_subst_ren_crel_vty _ _ _ _ Eq_vty)
           (up_subst_ren_crel_cty _ _ _ _ Eq_cty)
           (up_subst_ren_crel_val _ _ _ _ _ Eq_val)
           (up_subst_ren_crel_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_ren_crel_crel _ _ _ _ _ _ _ Eq_crel) s2)
  | PExCR s0 s1 s2 =>
      congr_PExCR
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
        (compSubstRen_prop (up_crel_vty sigma_vty) (up_crel_cty sigma_cty)
           (up_crel_val sigma_val) (up_crel_vrel sigma_vrel)
           (up_crel_crel sigma_crel) (upRen_crel_vty zeta_vty)
           (upRen_crel_cty zeta_cty) (upRen_crel_val zeta_val)
           (upRen_crel_vrel zeta_vrel) (upRen_crel_crel zeta_crel)
           (up_crel_vty theta_vty) (up_crel_cty theta_cty)
           (up_crel_val theta_val) (up_crel_vrel theta_vrel)
           (up_crel_crel theta_crel) (up_subst_ren_crel_vty _ _ _ _ Eq_vty)
           (up_subst_ren_crel_cty _ _ _ _ Eq_cty)
           (up_subst_ren_crel_val _ _ _ _ _ Eq_val)
           (up_subst_ren_crel_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_ren_crel_crel _ _ _ _ _ _ _ Eq_crel) s2)
  end.

Lemma up_subst_subst_vty_vrel (sigma : nat -> vrel) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) (tau_vrel : nat -> vrel)
  (tau_crel : nat -> crel) (theta : nat -> vrel)
  (Eq : forall x,
        funcomp (subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel) sigma
          x = theta x) :
  forall x,
  funcomp
    (subst_vrel (up_vty_vty tau_vty) (up_vty_cty tau_cty)
       (up_vty_val tau_val) (up_vty_vrel tau_vrel) (up_vty_crel tau_crel))
    (up_vty_vrel sigma) x = up_vty_vrel theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_vrel shift id id id id (up_vty_vty tau_vty)
            (up_vty_cty tau_cty) (up_vty_val tau_val) (up_vty_vrel tau_vrel)
            (up_vty_crel tau_crel) (funcomp (up_vty_vty tau_vty) shift)
            (funcomp (up_vty_cty tau_cty) id)
            (funcomp (up_vty_val tau_val) id)
            (funcomp (up_vty_vrel tau_vrel) id)
            (funcomp (up_vty_crel tau_crel) id) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_vrel tau_vty tau_cty tau_val tau_vrel tau_crel
                  shift id id id id (funcomp (ren_vty shift id) tau_vty)
                  (funcomp (ren_cty shift id) tau_cty)
                  (funcomp (ren_val shift id id) tau_val)
                  (funcomp (ren_vrel shift id id id id) tau_vrel)
                  (funcomp (ren_crel shift id id id id) tau_crel)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_vrel shift id id id id) (Eq n)))).
Qed.

Lemma up_subst_subst_vty_crel (sigma : nat -> crel) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) (tau_vrel : nat -> vrel)
  (tau_crel : nat -> crel) (theta : nat -> crel)
  (Eq : forall x,
        funcomp (subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel) sigma
          x = theta x) :
  forall x,
  funcomp
    (subst_crel (up_vty_vty tau_vty) (up_vty_cty tau_cty)
       (up_vty_val tau_val) (up_vty_vrel tau_vrel) (up_vty_crel tau_crel))
    (up_vty_crel sigma) x = up_vty_crel theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_crel shift id id id id (up_vty_vty tau_vty)
            (up_vty_cty tau_cty) (up_vty_val tau_val) (up_vty_vrel tau_vrel)
            (up_vty_crel tau_crel) (funcomp (up_vty_vty tau_vty) shift)
            (funcomp (up_vty_cty tau_cty) id)
            (funcomp (up_vty_val tau_val) id)
            (funcomp (up_vty_vrel tau_vrel) id)
            (funcomp (up_vty_crel tau_crel) id) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_crel tau_vty tau_cty tau_val tau_vrel tau_crel
                  shift id id id id (funcomp (ren_vty shift id) tau_vty)
                  (funcomp (ren_cty shift id) tau_cty)
                  (funcomp (ren_val shift id id) tau_val)
                  (funcomp (ren_vrel shift id id id id) tau_vrel)
                  (funcomp (ren_crel shift id id id id) tau_crel)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_crel shift id id id id) (Eq n)))).
Qed.

Lemma up_subst_subst_cty_vrel (sigma : nat -> vrel) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) (tau_vrel : nat -> vrel)
  (tau_crel : nat -> crel) (theta : nat -> vrel)
  (Eq : forall x,
        funcomp (subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel) sigma
          x = theta x) :
  forall x,
  funcomp
    (subst_vrel (up_cty_vty tau_vty) (up_cty_cty tau_cty)
       (up_cty_val tau_val) (up_cty_vrel tau_vrel) (up_cty_crel tau_crel))
    (up_cty_vrel sigma) x = up_cty_vrel theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_vrel id shift id id id (up_cty_vty tau_vty)
            (up_cty_cty tau_cty) (up_cty_val tau_val) (up_cty_vrel tau_vrel)
            (up_cty_crel tau_crel) (funcomp (up_cty_vty tau_vty) id)
            (funcomp (up_cty_cty tau_cty) shift)
            (funcomp (up_cty_val tau_val) id)
            (funcomp (up_cty_vrel tau_vrel) id)
            (funcomp (up_cty_crel tau_crel) id) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_vrel tau_vty tau_cty tau_val tau_vrel tau_crel
                  id shift id id id (funcomp (ren_vty id shift) tau_vty)
                  (funcomp (ren_cty id shift) tau_cty)
                  (funcomp (ren_val id shift id) tau_val)
                  (funcomp (ren_vrel id shift id id id) tau_vrel)
                  (funcomp (ren_crel id shift id id id) tau_crel)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_vrel id shift id id id) (Eq n)))).
Qed.

Lemma up_subst_subst_cty_crel (sigma : nat -> crel) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) (tau_vrel : nat -> vrel)
  (tau_crel : nat -> crel) (theta : nat -> crel)
  (Eq : forall x,
        funcomp (subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel) sigma
          x = theta x) :
  forall x,
  funcomp
    (subst_crel (up_cty_vty tau_vty) (up_cty_cty tau_cty)
       (up_cty_val tau_val) (up_cty_vrel tau_vrel) (up_cty_crel tau_crel))
    (up_cty_crel sigma) x = up_cty_crel theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_crel id shift id id id (up_cty_vty tau_vty)
            (up_cty_cty tau_cty) (up_cty_val tau_val) (up_cty_vrel tau_vrel)
            (up_cty_crel tau_crel) (funcomp (up_cty_vty tau_vty) id)
            (funcomp (up_cty_cty tau_cty) shift)
            (funcomp (up_cty_val tau_val) id)
            (funcomp (up_cty_vrel tau_vrel) id)
            (funcomp (up_cty_crel tau_crel) id) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_crel tau_vty tau_cty tau_val tau_vrel tau_crel
                  id shift id id id (funcomp (ren_vty id shift) tau_vty)
                  (funcomp (ren_cty id shift) tau_cty)
                  (funcomp (ren_val id shift id) tau_val)
                  (funcomp (ren_vrel id shift id id id) tau_vrel)
                  (funcomp (ren_crel id shift id id id) tau_crel)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_crel id shift id id id) (Eq n)))).
Qed.

Lemma up_subst_subst_val_vrel (sigma : nat -> vrel) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) (tau_vrel : nat -> vrel)
  (tau_crel : nat -> crel) (theta : nat -> vrel)
  (Eq : forall x,
        funcomp (subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel) sigma
          x = theta x) :
  forall x,
  funcomp
    (subst_vrel (up_val_vty tau_vty) (up_val_cty tau_cty)
       (up_val_val tau_val) (up_val_vrel tau_vrel) (up_val_crel tau_crel))
    (up_val_vrel sigma) x = up_val_vrel theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_vrel id id shift id id (up_val_vty tau_vty)
            (up_val_cty tau_cty) (up_val_val tau_val) (up_val_vrel tau_vrel)
            (up_val_crel tau_crel) (funcomp (up_val_vty tau_vty) id)
            (funcomp (up_val_cty tau_cty) id)
            (funcomp (up_val_val tau_val) shift)
            (funcomp (up_val_vrel tau_vrel) id)
            (funcomp (up_val_crel tau_crel) id) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_vrel tau_vty tau_cty tau_val tau_vrel tau_crel
                  id id shift id id (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty)
                  (funcomp (ren_val id id shift) tau_val)
                  (funcomp (ren_vrel id id shift id id) tau_vrel)
                  (funcomp (ren_crel id id shift id id) tau_crel)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_vrel id id shift id id) (Eq n)))).
Qed.

Lemma up_subst_subst_val_crel (sigma : nat -> crel) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) (tau_vrel : nat -> vrel)
  (tau_crel : nat -> crel) (theta : nat -> crel)
  (Eq : forall x,
        funcomp (subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel) sigma
          x = theta x) :
  forall x,
  funcomp
    (subst_crel (up_val_vty tau_vty) (up_val_cty tau_cty)
       (up_val_val tau_val) (up_val_vrel tau_vrel) (up_val_crel tau_crel))
    (up_val_crel sigma) x = up_val_crel theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_crel id id shift id id (up_val_vty tau_vty)
            (up_val_cty tau_cty) (up_val_val tau_val) (up_val_vrel tau_vrel)
            (up_val_crel tau_crel) (funcomp (up_val_vty tau_vty) id)
            (funcomp (up_val_cty tau_cty) id)
            (funcomp (up_val_val tau_val) shift)
            (funcomp (up_val_vrel tau_vrel) id)
            (funcomp (up_val_crel tau_crel) id) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_crel tau_vty tau_cty tau_val tau_vrel tau_crel
                  id id shift id id (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty)
                  (funcomp (ren_val id id shift) tau_val)
                  (funcomp (ren_vrel id id shift id id) tau_vrel)
                  (funcomp (ren_crel id id shift id id) tau_crel)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_crel id id shift id id) (Eq n)))).
Qed.

Lemma up_subst_subst_vrel_vty (sigma : nat -> vty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> vty)
  (Eq : forall x, funcomp (subst_vty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_vty (up_vrel_vty tau_vty) (up_vrel_cty tau_cty))
    (up_vrel_vty sigma) x = up_vrel_vty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_vty id id (up_vrel_vty tau_vty) (up_vrel_cty tau_cty)
            (funcomp (up_vrel_vty tau_vty) id)
            (funcomp (up_vrel_cty tau_cty) id) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_vty tau_vty tau_cty id id
                  (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n))) (ap (ren_vty id id) (Eq n)))).
Qed.

Lemma up_subst_subst_vrel_cty (sigma : nat -> cty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> cty)
  (Eq : forall x, funcomp (subst_cty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_cty (up_vrel_vty tau_vty) (up_vrel_cty tau_cty))
    (up_vrel_cty sigma) x = up_vrel_cty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_cty id id (up_vrel_vty tau_vty) (up_vrel_cty tau_cty)
            (funcomp (up_vrel_vty tau_vty) id)
            (funcomp (up_vrel_cty tau_cty) id) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_cty tau_vty tau_cty id id
                  (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n))) (ap (ren_cty id id) (Eq n)))).
Qed.

Lemma up_subst_subst_vrel_val (sigma : nat -> val) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) (theta : nat -> val)
  (Eq : forall x,
        funcomp (subst_val tau_vty tau_cty tau_val) sigma x = theta x) :
  forall x,
  funcomp
    (subst_val (up_vrel_vty tau_vty) (up_vrel_cty tau_cty)
       (up_vrel_val tau_val)) (up_vrel_val sigma) x = up_vrel_val theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_val id id id (up_vrel_vty tau_vty)
            (up_vrel_cty tau_cty) (up_vrel_val tau_val)
            (funcomp (up_vrel_vty tau_vty) id)
            (funcomp (up_vrel_cty tau_cty) id)
            (funcomp (up_vrel_val tau_val) id) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_val tau_vty tau_cty tau_val id id id
                  (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty)
                  (funcomp (ren_val id id id) tau_val) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_val id id id) (Eq n)))).
Qed.

Lemma up_subst_subst_vrel_vrel (sigma : nat -> vrel) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) (tau_vrel : nat -> vrel)
  (tau_crel : nat -> crel) (theta : nat -> vrel)
  (Eq : forall x,
        funcomp (subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel) sigma
          x = theta x) :
  forall x,
  funcomp
    (subst_vrel (up_vrel_vty tau_vty) (up_vrel_cty tau_cty)
       (up_vrel_val tau_val) (up_vrel_vrel tau_vrel) (up_vrel_crel tau_crel))
    (up_vrel_vrel sigma) x = up_vrel_vrel theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_vrel id id id shift id (up_vrel_vty tau_vty)
                (up_vrel_cty tau_cty) (up_vrel_val tau_val)
                (up_vrel_vrel tau_vrel) (up_vrel_crel tau_crel)
                (funcomp (up_vrel_vty tau_vty) id)
                (funcomp (up_vrel_cty tau_cty) id)
                (funcomp (up_vrel_val tau_val) id)
                (funcomp (up_vrel_vrel tau_vrel) shift)
                (funcomp (up_vrel_crel tau_crel) id) (fun x => eq_refl)
                (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_vrel tau_vty tau_cty tau_val tau_vrel
                      tau_crel id id id shift id
                      (funcomp (ren_vty id id) tau_vty)
                      (funcomp (ren_cty id id) tau_cty)
                      (funcomp (ren_val id id id) tau_val)
                      (funcomp (ren_vrel id id id shift id) tau_vrel)
                      (funcomp (ren_crel id id id shift id) tau_crel)
                      (fun x => eq_refl) (fun x => eq_refl)
                      (fun x => eq_refl) (fun x => eq_refl)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_vrel id id id shift id) (Eq n')))
       | O => eq_refl
       end).
Qed.

Lemma up_subst_subst_vrel_crel (sigma : nat -> crel) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) (tau_vrel : nat -> vrel)
  (tau_crel : nat -> crel) (theta : nat -> crel)
  (Eq : forall x,
        funcomp (subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel) sigma
          x = theta x) :
  forall x,
  funcomp
    (subst_crel (up_vrel_vty tau_vty) (up_vrel_cty tau_cty)
       (up_vrel_val tau_val) (up_vrel_vrel tau_vrel) (up_vrel_crel tau_crel))
    (up_vrel_crel sigma) x = up_vrel_crel theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_crel id id id shift id (up_vrel_vty tau_vty)
            (up_vrel_cty tau_cty) (up_vrel_val tau_val)
            (up_vrel_vrel tau_vrel) (up_vrel_crel tau_crel)
            (funcomp (up_vrel_vty tau_vty) id)
            (funcomp (up_vrel_cty tau_cty) id)
            (funcomp (up_vrel_val tau_val) id)
            (funcomp (up_vrel_vrel tau_vrel) shift)
            (funcomp (up_vrel_crel tau_crel) id) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_crel tau_vty tau_cty tau_val tau_vrel tau_crel
                  id id id shift id (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty)
                  (funcomp (ren_val id id id) tau_val)
                  (funcomp (ren_vrel id id id shift id) tau_vrel)
                  (funcomp (ren_crel id id id shift id) tau_crel)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_crel id id id shift id) (Eq n)))).
Qed.

Lemma up_subst_subst_crel_vty (sigma : nat -> vty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> vty)
  (Eq : forall x, funcomp (subst_vty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_vty (up_crel_vty tau_vty) (up_crel_cty tau_cty))
    (up_crel_vty sigma) x = up_crel_vty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_vty id id (up_crel_vty tau_vty) (up_crel_cty tau_cty)
            (funcomp (up_crel_vty tau_vty) id)
            (funcomp (up_crel_cty tau_cty) id) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_vty tau_vty tau_cty id id
                  (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n))) (ap (ren_vty id id) (Eq n)))).
Qed.

Lemma up_subst_subst_crel_cty (sigma : nat -> cty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> cty)
  (Eq : forall x, funcomp (subst_cty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_cty (up_crel_vty tau_vty) (up_crel_cty tau_cty))
    (up_crel_cty sigma) x = up_crel_cty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_cty id id (up_crel_vty tau_vty) (up_crel_cty tau_cty)
            (funcomp (up_crel_vty tau_vty) id)
            (funcomp (up_crel_cty tau_cty) id) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_cty tau_vty tau_cty id id
                  (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n))) (ap (ren_cty id id) (Eq n)))).
Qed.

Lemma up_subst_subst_crel_val (sigma : nat -> val) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) (theta : nat -> val)
  (Eq : forall x,
        funcomp (subst_val tau_vty tau_cty tau_val) sigma x = theta x) :
  forall x,
  funcomp
    (subst_val (up_crel_vty tau_vty) (up_crel_cty tau_cty)
       (up_crel_val tau_val)) (up_crel_val sigma) x = up_crel_val theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_val id id id (up_crel_vty tau_vty)
            (up_crel_cty tau_cty) (up_crel_val tau_val)
            (funcomp (up_crel_vty tau_vty) id)
            (funcomp (up_crel_cty tau_cty) id)
            (funcomp (up_crel_val tau_val) id) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_val tau_vty tau_cty tau_val id id id
                  (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty)
                  (funcomp (ren_val id id id) tau_val) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_val id id id) (Eq n)))).
Qed.

Lemma up_subst_subst_crel_vrel (sigma : nat -> vrel) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) (tau_vrel : nat -> vrel)
  (tau_crel : nat -> crel) (theta : nat -> vrel)
  (Eq : forall x,
        funcomp (subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel) sigma
          x = theta x) :
  forall x,
  funcomp
    (subst_vrel (up_crel_vty tau_vty) (up_crel_cty tau_cty)
       (up_crel_val tau_val) (up_crel_vrel tau_vrel) (up_crel_crel tau_crel))
    (up_crel_vrel sigma) x = up_crel_vrel theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_vrel id id id id shift (up_crel_vty tau_vty)
            (up_crel_cty tau_cty) (up_crel_val tau_val)
            (up_crel_vrel tau_vrel) (up_crel_crel tau_crel)
            (funcomp (up_crel_vty tau_vty) id)
            (funcomp (up_crel_cty tau_cty) id)
            (funcomp (up_crel_val tau_val) id)
            (funcomp (up_crel_vrel tau_vrel) id)
            (funcomp (up_crel_crel tau_crel) shift) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_vrel tau_vty tau_cty tau_val tau_vrel tau_crel
                  id id id id shift (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty)
                  (funcomp (ren_val id id id) tau_val)
                  (funcomp (ren_vrel id id id id shift) tau_vrel)
                  (funcomp (ren_crel id id id id shift) tau_crel)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_vrel id id id id shift) (Eq n)))).
Qed.

Lemma up_subst_subst_crel_crel (sigma : nat -> crel) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_val : nat -> val) (tau_vrel : nat -> vrel)
  (tau_crel : nat -> crel) (theta : nat -> crel)
  (Eq : forall x,
        funcomp (subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel) sigma
          x = theta x) :
  forall x,
  funcomp
    (subst_crel (up_crel_vty tau_vty) (up_crel_cty tau_cty)
       (up_crel_val tau_val) (up_crel_vrel tau_vrel) (up_crel_crel tau_crel))
    (up_crel_crel sigma) x = up_crel_crel theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_crel id id id id shift (up_crel_vty tau_vty)
                (up_crel_cty tau_cty) (up_crel_val tau_val)
                (up_crel_vrel tau_vrel) (up_crel_crel tau_crel)
                (funcomp (up_crel_vty tau_vty) id)
                (funcomp (up_crel_cty tau_cty) id)
                (funcomp (up_crel_val tau_val) id)
                (funcomp (up_crel_vrel tau_vrel) id)
                (funcomp (up_crel_crel tau_crel) shift) (fun x => eq_refl)
                (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_crel tau_vty tau_cty tau_val tau_vrel
                      tau_crel id id id id shift
                      (funcomp (ren_vty id id) tau_vty)
                      (funcomp (ren_cty id id) tau_cty)
                      (funcomp (ren_val id id id) tau_val)
                      (funcomp (ren_vrel id id id id shift) tau_vrel)
                      (funcomp (ren_crel id id id id shift) tau_crel)
                      (fun x => eq_refl) (fun x => eq_refl)
                      (fun x => eq_refl) (fun x => eq_refl)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_crel id id id id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_vrel (sigma_vty : nat -> vty)
(sigma_cty : nat -> cty) (sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
(sigma_crel : nat -> crel) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_val : nat -> val) (tau_vrel : nat -> vrel) (tau_crel : nat -> crel)
(theta_vty : nat -> vty) (theta_cty : nat -> cty) (theta_val : nat -> val)
(theta_vrel : nat -> vrel) (theta_crel : nat -> crel)
(Eq_vty : forall x,
          funcomp (subst_vty tau_vty tau_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (subst_cty tau_vty tau_cty) sigma_cty x = theta_cty x)
(Eq_val : forall x,
          funcomp (subst_val tau_vty tau_cty tau_val) sigma_val x =
          theta_val x)
(Eq_vrel : forall x,
           funcomp (subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel)
             sigma_vrel x = theta_vrel x)
(Eq_crel : forall x,
           funcomp (subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel)
             sigma_crel x = theta_crel x) (s : vrel) {struct s} :
subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel
  (subst_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s) =
subst_vrel theta_vty theta_cty theta_val theta_vrel theta_crel s :=
  match s with
  | var_vrel s0 => Eq_vrel s0
  | VComp s0 s1 s2 =>
      congr_VComp
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
        (compSubstSubst_prop (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (up_val_vrel (up_val_vrel sigma_vrel))
           (up_val_crel (up_val_crel sigma_crel))
           (up_val_vty (up_val_vty tau_vty))
           (up_val_cty (up_val_cty tau_cty))
           (up_val_val (up_val_val tau_val))
           (up_val_vrel (up_val_vrel tau_vrel))
           (up_val_crel (up_val_crel tau_crel))
           (up_val_vty (up_val_vty theta_vty))
           (up_val_cty (up_val_cty theta_cty))
           (up_val_val (up_val_val theta_val))
           (up_val_vrel (up_val_vrel theta_vrel))
           (up_val_crel (up_val_crel theta_crel))
           (up_subst_subst_val_vty _ _ _ _
              (up_subst_subst_val_vty _ _ _ _ Eq_vty))
           (up_subst_subst_val_cty _ _ _ _
              (up_subst_subst_val_cty _ _ _ _ Eq_cty))
           (up_subst_subst_val_val _ _ _ _ _
              (up_subst_subst_val_val _ _ _ _ _ Eq_val))
           (up_subst_subst_val_vrel _ _ _ _ _ _ _
              (up_subst_subst_val_vrel _ _ _ _ _ _ _ Eq_vrel))
           (up_subst_subst_val_crel _ _ _ _ _ _ _
              (up_subst_subst_val_crel _ _ _ _ _ _ _ Eq_crel)) s2)
  end
with compSubstSubst_crel (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
(sigma_crel : nat -> crel) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_val : nat -> val) (tau_vrel : nat -> vrel) (tau_crel : nat -> crel)
(theta_vty : nat -> vty) (theta_cty : nat -> cty) (theta_val : nat -> val)
(theta_vrel : nat -> vrel) (theta_crel : nat -> crel)
(Eq_vty : forall x,
          funcomp (subst_vty tau_vty tau_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (subst_cty tau_vty tau_cty) sigma_cty x = theta_cty x)
(Eq_val : forall x,
          funcomp (subst_val tau_vty tau_cty tau_val) sigma_val x =
          theta_val x)
(Eq_vrel : forall x,
           funcomp (subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel)
             sigma_vrel x = theta_vrel x)
(Eq_crel : forall x,
           funcomp (subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel)
             sigma_crel x = theta_crel x) (s : crel) {struct s} :
subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel
  (subst_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s) =
subst_crel theta_vty theta_cty theta_val theta_vrel theta_crel s :=
  match s with
  | var_crel s0 => Eq_crel s0
  | CComp s0 s1 s2 =>
      congr_CComp
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
        (compSubstSubst_prop (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (up_val_vrel (up_val_vrel sigma_vrel))
           (up_val_crel (up_val_crel sigma_crel))
           (up_val_vty (up_val_vty tau_vty))
           (up_val_cty (up_val_cty tau_cty))
           (up_val_val (up_val_val tau_val))
           (up_val_vrel (up_val_vrel tau_vrel))
           (up_val_crel (up_val_crel tau_crel))
           (up_val_vty (up_val_vty theta_vty))
           (up_val_cty (up_val_cty theta_cty))
           (up_val_val (up_val_val theta_val))
           (up_val_vrel (up_val_vrel theta_vrel))
           (up_val_crel (up_val_crel theta_crel))
           (up_subst_subst_val_vty _ _ _ _
              (up_subst_subst_val_vty _ _ _ _ Eq_vty))
           (up_subst_subst_val_cty _ _ _ _
              (up_subst_subst_val_cty _ _ _ _ Eq_cty))
           (up_subst_subst_val_val _ _ _ _ _
              (up_subst_subst_val_val _ _ _ _ _ Eq_val))
           (up_subst_subst_val_vrel _ _ _ _ _ _ _
              (up_subst_subst_val_vrel _ _ _ _ _ _ _ Eq_vrel))
           (up_subst_subst_val_crel _ _ _ _ _ _ _
              (up_subst_subst_val_crel _ _ _ _ _ _ _ Eq_crel)) s2)
  end
with compSubstSubst_prop (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
(sigma_crel : nat -> crel) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_val : nat -> val) (tau_vrel : nat -> vrel) (tau_crel : nat -> crel)
(theta_vty : nat -> vty) (theta_cty : nat -> cty) (theta_val : nat -> val)
(theta_vrel : nat -> vrel) (theta_crel : nat -> crel)
(Eq_vty : forall x,
          funcomp (subst_vty tau_vty tau_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (subst_cty tau_vty tau_cty) sigma_cty x = theta_cty x)
(Eq_val : forall x,
          funcomp (subst_val tau_vty tau_cty tau_val) sigma_val x =
          theta_val x)
(Eq_vrel : forall x,
           funcomp (subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel)
             sigma_vrel x = theta_vrel x)
(Eq_crel : forall x,
           funcomp (subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel)
             sigma_crel x = theta_crel x) (s : prop) {struct s} :
subst_prop tau_vty tau_cty tau_val tau_vrel tau_crel
  (subst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s) =
subst_prop theta_vty theta_cty theta_val theta_vrel theta_crel s :=
  match s with
  | PFalse => congr_PFalse
  | PAnd s0 s1 =>
      congr_PAnd
        (compSubstSubst_prop sigma_vty sigma_cty sigma_val sigma_vrel
           sigma_crel tau_vty tau_cty tau_val tau_vrel tau_crel theta_vty
           theta_cty theta_val theta_vrel theta_crel Eq_vty Eq_cty Eq_val
           Eq_vrel Eq_crel s0)
        (compSubstSubst_prop sigma_vty sigma_cty sigma_val sigma_vrel
           sigma_crel tau_vty tau_cty tau_val tau_vrel tau_crel theta_vty
           theta_cty theta_val theta_vrel theta_crel Eq_vty Eq_cty Eq_val
           Eq_vrel Eq_crel s1)
  | POr s0 s1 =>
      congr_POr
        (compSubstSubst_prop sigma_vty sigma_cty sigma_val sigma_vrel
           sigma_crel tau_vty tau_cty tau_val tau_vrel tau_crel theta_vty
           theta_cty theta_val theta_vrel theta_crel Eq_vty Eq_cty Eq_val
           Eq_vrel Eq_crel s0)
        (compSubstSubst_prop sigma_vty sigma_cty sigma_val sigma_vrel
           sigma_crel tau_vty tau_cty tau_val tau_vrel tau_crel theta_vty
           theta_cty theta_val theta_vrel theta_crel Eq_vty Eq_cty Eq_val
           Eq_vrel Eq_crel s1)
  | PImp s0 s1 =>
      congr_PImp
        (compSubstSubst_prop sigma_vty sigma_cty sigma_val sigma_vrel
           sigma_crel tau_vty tau_cty tau_val tau_vrel tau_crel theta_vty
           theta_cty theta_val theta_vrel theta_crel Eq_vty Eq_cty Eq_val
           Eq_vrel Eq_crel s0)
        (compSubstSubst_prop sigma_vty sigma_cty sigma_val sigma_vrel
           sigma_crel tau_vty tau_cty tau_val tau_vrel tau_crel theta_vty
           theta_cty theta_val theta_vrel theta_crel Eq_vty Eq_cty Eq_val
           Eq_vrel Eq_crel s1)
  | PEqV s0 s1 s2 =>
      congr_PEqV
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_val sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compSubstSubst_val sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s2)
  | PEqC s0 s1 s2 =>
      congr_PEqC
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compSubstSubst_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s2)
  | PRelV s0 s1 s2 =>
      congr_PRelV
        (compSubstSubst_vrel sigma_vty sigma_cty sigma_val sigma_vrel
           sigma_crel tau_vty tau_cty tau_val tau_vrel tau_crel theta_vty
           theta_cty theta_val theta_vrel theta_crel Eq_vty Eq_cty Eq_val
           Eq_vrel Eq_crel s0)
        (compSubstSubst_val sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compSubstSubst_val sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s2)
  | PRelC s0 s1 s2 =>
      congr_PRelC
        (compSubstSubst_crel sigma_vty sigma_cty sigma_val sigma_vrel
           sigma_crel tau_vty tau_cty tau_val tau_vrel tau_crel theta_vty
           theta_cty theta_val theta_vrel theta_crel Eq_vty Eq_cty Eq_val
           Eq_vrel Eq_crel s0)
        (compSubstSubst_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s1)
        (compSubstSubst_comp sigma_vty sigma_cty sigma_val tau_vty tau_cty
           tau_val theta_vty theta_cty theta_val Eq_vty Eq_cty Eq_val s2)
  | PAllV s0 s1 =>
      congr_PAllV
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_prop (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (up_val_vrel sigma_vrel)
           (up_val_crel sigma_crel) (up_val_vty tau_vty) (up_val_cty tau_cty)
           (up_val_val tau_val) (up_val_vrel tau_vrel) (up_val_crel tau_crel)
           (up_val_vty theta_vty) (up_val_cty theta_cty)
           (up_val_val theta_val) (up_val_vrel theta_vrel)
           (up_val_crel theta_crel) (up_subst_subst_val_vty _ _ _ _ Eq_vty)
           (up_subst_subst_val_cty _ _ _ _ Eq_cty)
           (up_subst_subst_val_val _ _ _ _ _ Eq_val)
           (up_subst_subst_val_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_subst_val_crel _ _ _ _ _ _ _ Eq_crel) s1)
  | PExV s0 s1 =>
      congr_PExV
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_prop (up_val_vty sigma_vty) (up_val_cty sigma_cty)
           (up_val_val sigma_val) (up_val_vrel sigma_vrel)
           (up_val_crel sigma_crel) (up_val_vty tau_vty) (up_val_cty tau_cty)
           (up_val_val tau_val) (up_val_vrel tau_vrel) (up_val_crel tau_crel)
           (up_val_vty theta_vty) (up_val_cty theta_cty)
           (up_val_val theta_val) (up_val_vrel theta_vrel)
           (up_val_crel theta_crel) (up_subst_subst_val_vty _ _ _ _ Eq_vty)
           (up_subst_subst_val_cty _ _ _ _ Eq_cty)
           (up_subst_subst_val_val _ _ _ _ _ Eq_val)
           (up_subst_subst_val_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_subst_val_crel _ _ _ _ _ _ _ Eq_crel) s1)
  | PAllT s0 =>
      congr_PAllT
        (compSubstSubst_prop (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_val sigma_val) (up_vty_vrel sigma_vrel)
           (up_vty_crel sigma_crel) (up_vty_vty tau_vty) (up_vty_cty tau_cty)
           (up_vty_val tau_val) (up_vty_vrel tau_vrel) (up_vty_crel tau_crel)
           (up_vty_vty theta_vty) (up_vty_cty theta_cty)
           (up_vty_val theta_val) (up_vty_vrel theta_vrel)
           (up_vty_crel theta_crel) (up_subst_subst_vty_vty _ _ _ _ Eq_vty)
           (up_subst_subst_vty_cty _ _ _ _ Eq_cty)
           (up_subst_subst_vty_val _ _ _ _ _ Eq_val)
           (up_subst_subst_vty_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_subst_vty_crel _ _ _ _ _ _ _ Eq_crel) s0)
  | PExT s0 =>
      congr_PExT
        (compSubstSubst_prop (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_val sigma_val) (up_vty_vrel sigma_vrel)
           (up_vty_crel sigma_crel) (up_vty_vty tau_vty) (up_vty_cty tau_cty)
           (up_vty_val tau_val) (up_vty_vrel tau_vrel) (up_vty_crel tau_crel)
           (up_vty_vty theta_vty) (up_vty_cty theta_cty)
           (up_vty_val theta_val) (up_vty_vrel theta_vrel)
           (up_vty_crel theta_crel) (up_subst_subst_vty_vty _ _ _ _ Eq_vty)
           (up_subst_subst_vty_cty _ _ _ _ Eq_cty)
           (up_subst_subst_vty_val _ _ _ _ _ Eq_val)
           (up_subst_subst_vty_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_subst_vty_crel _ _ _ _ _ _ _ Eq_crel) s0)
  | PAllCT s0 =>
      congr_PAllCT
        (compSubstSubst_prop (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_val sigma_val) (up_cty_vrel sigma_vrel)
           (up_cty_crel sigma_crel) (up_cty_vty tau_vty) (up_cty_cty tau_cty)
           (up_cty_val tau_val) (up_cty_vrel tau_vrel) (up_cty_crel tau_crel)
           (up_cty_vty theta_vty) (up_cty_cty theta_cty)
           (up_cty_val theta_val) (up_cty_vrel theta_vrel)
           (up_cty_crel theta_crel) (up_subst_subst_cty_vty _ _ _ _ Eq_vty)
           (up_subst_subst_cty_cty _ _ _ _ Eq_cty)
           (up_subst_subst_cty_val _ _ _ _ _ Eq_val)
           (up_subst_subst_cty_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_subst_cty_crel _ _ _ _ _ _ _ Eq_crel) s0)
  | PExCT s0 =>
      congr_PExCT
        (compSubstSubst_prop (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_val sigma_val) (up_cty_vrel sigma_vrel)
           (up_cty_crel sigma_crel) (up_cty_vty tau_vty) (up_cty_cty tau_cty)
           (up_cty_val tau_val) (up_cty_vrel tau_vrel) (up_cty_crel tau_crel)
           (up_cty_vty theta_vty) (up_cty_cty theta_cty)
           (up_cty_val theta_val) (up_cty_vrel theta_vrel)
           (up_cty_crel theta_crel) (up_subst_subst_cty_vty _ _ _ _ Eq_vty)
           (up_subst_subst_cty_cty _ _ _ _ Eq_cty)
           (up_subst_subst_cty_val _ _ _ _ _ Eq_val)
           (up_subst_subst_cty_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_subst_cty_crel _ _ _ _ _ _ _ Eq_crel) s0)
  | PAllR s0 s1 s2 =>
      congr_PAllR
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
        (compSubstSubst_prop (up_vrel_vty sigma_vty) (up_vrel_cty sigma_cty)
           (up_vrel_val sigma_val) (up_vrel_vrel sigma_vrel)
           (up_vrel_crel sigma_crel) (up_vrel_vty tau_vty)
           (up_vrel_cty tau_cty) (up_vrel_val tau_val)
           (up_vrel_vrel tau_vrel) (up_vrel_crel tau_crel)
           (up_vrel_vty theta_vty) (up_vrel_cty theta_cty)
           (up_vrel_val theta_val) (up_vrel_vrel theta_vrel)
           (up_vrel_crel theta_crel) (up_subst_subst_vrel_vty _ _ _ _ Eq_vty)
           (up_subst_subst_vrel_cty _ _ _ _ Eq_cty)
           (up_subst_subst_vrel_val _ _ _ _ _ Eq_val)
           (up_subst_subst_vrel_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_subst_vrel_crel _ _ _ _ _ _ _ Eq_crel) s2)
  | PExR s0 s1 s2 =>
      congr_PExR
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
        (compSubstSubst_prop (up_vrel_vty sigma_vty) (up_vrel_cty sigma_cty)
           (up_vrel_val sigma_val) (up_vrel_vrel sigma_vrel)
           (up_vrel_crel sigma_crel) (up_vrel_vty tau_vty)
           (up_vrel_cty tau_cty) (up_vrel_val tau_val)
           (up_vrel_vrel tau_vrel) (up_vrel_crel tau_crel)
           (up_vrel_vty theta_vty) (up_vrel_cty theta_cty)
           (up_vrel_val theta_val) (up_vrel_vrel theta_vrel)
           (up_vrel_crel theta_crel) (up_subst_subst_vrel_vty _ _ _ _ Eq_vty)
           (up_subst_subst_vrel_cty _ _ _ _ Eq_cty)
           (up_subst_subst_vrel_val _ _ _ _ _ Eq_val)
           (up_subst_subst_vrel_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_subst_vrel_crel _ _ _ _ _ _ _ Eq_crel) s2)
  | PAllCR s0 s1 s2 =>
      congr_PAllCR
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
        (compSubstSubst_prop (up_crel_vty sigma_vty) (up_crel_cty sigma_cty)
           (up_crel_val sigma_val) (up_crel_vrel sigma_vrel)
           (up_crel_crel sigma_crel) (up_crel_vty tau_vty)
           (up_crel_cty tau_cty) (up_crel_val tau_val)
           (up_crel_vrel tau_vrel) (up_crel_crel tau_crel)
           (up_crel_vty theta_vty) (up_crel_cty theta_cty)
           (up_crel_val theta_val) (up_crel_vrel theta_vrel)
           (up_crel_crel theta_crel) (up_subst_subst_crel_vty _ _ _ _ Eq_vty)
           (up_subst_subst_crel_cty _ _ _ _ Eq_cty)
           (up_subst_subst_crel_val _ _ _ _ _ Eq_val)
           (up_subst_subst_crel_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_subst_crel_crel _ _ _ _ _ _ _ Eq_crel) s2)
  | PExCR s0 s1 s2 =>
      congr_PExCR
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
        (compSubstSubst_prop (up_crel_vty sigma_vty) (up_crel_cty sigma_cty)
           (up_crel_val sigma_val) (up_crel_vrel sigma_vrel)
           (up_crel_crel sigma_crel) (up_crel_vty tau_vty)
           (up_crel_cty tau_cty) (up_crel_val tau_val)
           (up_crel_vrel tau_vrel) (up_crel_crel tau_crel)
           (up_crel_vty theta_vty) (up_crel_cty theta_cty)
           (up_crel_val theta_val) (up_crel_vrel theta_vrel)
           (up_crel_crel theta_crel) (up_subst_subst_crel_vty _ _ _ _ Eq_vty)
           (up_subst_subst_crel_cty _ _ _ _ Eq_cty)
           (up_subst_subst_crel_val _ _ _ _ _ Eq_val)
           (up_subst_subst_crel_vrel _ _ _ _ _ _ _ Eq_vrel)
           (up_subst_subst_crel_crel _ _ _ _ _ _ _ Eq_crel) s2)
  end.

Lemma renRen_vrel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (zeta_val : nat -> nat)
  (zeta_vrel : nat -> nat) (zeta_crel : nat -> nat) (s : vrel) :
  ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
    (ren_vrel xi_vty xi_cty xi_val xi_vrel xi_crel s) =
  ren_vrel (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)
    (funcomp zeta_val xi_val) (funcomp zeta_vrel xi_vrel)
    (funcomp zeta_crel xi_crel) s.
Proof.
exact (compRenRen_vrel xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty zeta_cty
         zeta_val zeta_vrel zeta_crel _ _ _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen'_vrel_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (zeta_val : nat -> nat)
  (zeta_vrel : nat -> nat) (zeta_crel : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
       (ren_vrel xi_vty xi_cty xi_val xi_vrel xi_crel))
    (ren_vrel (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)
       (funcomp zeta_val xi_val) (funcomp zeta_vrel xi_vrel)
       (funcomp zeta_crel xi_crel)).
Proof.
exact (fun s =>
       compRenRen_vrel xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty zeta_cty
         zeta_val zeta_vrel zeta_crel _ _ _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen_crel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (zeta_val : nat -> nat)
  (zeta_vrel : nat -> nat) (zeta_crel : nat -> nat) (s : crel) :
  ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
    (ren_crel xi_vty xi_cty xi_val xi_vrel xi_crel s) =
  ren_crel (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)
    (funcomp zeta_val xi_val) (funcomp zeta_vrel xi_vrel)
    (funcomp zeta_crel xi_crel) s.
Proof.
exact (compRenRen_crel xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty zeta_cty
         zeta_val zeta_vrel zeta_crel _ _ _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen'_crel_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (zeta_val : nat -> nat)
  (zeta_vrel : nat -> nat) (zeta_crel : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
       (ren_crel xi_vty xi_cty xi_val xi_vrel xi_crel))
    (ren_crel (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)
       (funcomp zeta_val xi_val) (funcomp zeta_vrel xi_vrel)
       (funcomp zeta_crel xi_crel)).
Proof.
exact (fun s =>
       compRenRen_crel xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty zeta_cty
         zeta_val zeta_vrel zeta_crel _ _ _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen_prop (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (zeta_val : nat -> nat)
  (zeta_vrel : nat -> nat) (zeta_crel : nat -> nat) (s : prop) :
  ren_prop zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
    (ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel s) =
  ren_prop (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)
    (funcomp zeta_val xi_val) (funcomp zeta_vrel xi_vrel)
    (funcomp zeta_crel xi_crel) s.
Proof.
exact (compRenRen_prop xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty zeta_cty
         zeta_val zeta_vrel zeta_crel _ _ _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen'_prop_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (zeta_val : nat -> nat)
  (zeta_vrel : nat -> nat) (zeta_crel : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_prop zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
       (ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel))
    (ren_prop (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)
       (funcomp zeta_val xi_val) (funcomp zeta_vrel xi_vrel)
       (funcomp zeta_crel xi_crel)).
Proof.
exact (fun s =>
       compRenRen_prop xi_vty xi_cty xi_val xi_vrel xi_crel zeta_vty zeta_cty
         zeta_val zeta_vrel zeta_crel _ _ _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_vrel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (tau_val : nat -> val)
  (tau_vrel : nat -> vrel) (tau_crel : nat -> crel) (s : vrel) :
  subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel
    (ren_vrel xi_vty xi_cty xi_val xi_vrel xi_crel s) =
  subst_vrel (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)
    (funcomp tau_val xi_val) (funcomp tau_vrel xi_vrel)
    (funcomp tau_crel xi_crel) s.
Proof.
exact (compRenSubst_vrel xi_vty xi_cty xi_val xi_vrel xi_crel tau_vty tau_cty
         tau_val tau_vrel tau_crel _ _ _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_vrel_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (tau_val : nat -> val)
  (tau_vrel : nat -> vrel) (tau_crel : nat -> crel) :
  pointwise_relation _ eq
    (funcomp (subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel)
       (ren_vrel xi_vty xi_cty xi_val xi_vrel xi_crel))
    (subst_vrel (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)
       (funcomp tau_val xi_val) (funcomp tau_vrel xi_vrel)
       (funcomp tau_crel xi_crel)).
Proof.
exact (fun s =>
       compRenSubst_vrel xi_vty xi_cty xi_val xi_vrel xi_crel tau_vty tau_cty
         tau_val tau_vrel tau_crel _ _ _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_crel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (tau_val : nat -> val)
  (tau_vrel : nat -> vrel) (tau_crel : nat -> crel) (s : crel) :
  subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel
    (ren_crel xi_vty xi_cty xi_val xi_vrel xi_crel s) =
  subst_crel (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)
    (funcomp tau_val xi_val) (funcomp tau_vrel xi_vrel)
    (funcomp tau_crel xi_crel) s.
Proof.
exact (compRenSubst_crel xi_vty xi_cty xi_val xi_vrel xi_crel tau_vty tau_cty
         tau_val tau_vrel tau_crel _ _ _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_crel_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (tau_val : nat -> val)
  (tau_vrel : nat -> vrel) (tau_crel : nat -> crel) :
  pointwise_relation _ eq
    (funcomp (subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel)
       (ren_crel xi_vty xi_cty xi_val xi_vrel xi_crel))
    (subst_crel (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)
       (funcomp tau_val xi_val) (funcomp tau_vrel xi_vrel)
       (funcomp tau_crel xi_crel)).
Proof.
exact (fun s =>
       compRenSubst_crel xi_vty xi_cty xi_val xi_vrel xi_crel tau_vty tau_cty
         tau_val tau_vrel tau_crel _ _ _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_prop (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (tau_val : nat -> val)
  (tau_vrel : nat -> vrel) (tau_crel : nat -> crel) (s : prop) :
  subst_prop tau_vty tau_cty tau_val tau_vrel tau_crel
    (ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel s) =
  subst_prop (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)
    (funcomp tau_val xi_val) (funcomp tau_vrel xi_vrel)
    (funcomp tau_crel xi_crel) s.
Proof.
exact (compRenSubst_prop xi_vty xi_cty xi_val xi_vrel xi_crel tau_vty tau_cty
         tau_val tau_vrel tau_crel _ _ _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_prop_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (tau_val : nat -> val)
  (tau_vrel : nat -> vrel) (tau_crel : nat -> crel) :
  pointwise_relation _ eq
    (funcomp (subst_prop tau_vty tau_cty tau_val tau_vrel tau_crel)
       (ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel))
    (subst_prop (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)
       (funcomp tau_val xi_val) (funcomp tau_vrel xi_vrel)
       (funcomp tau_crel xi_crel)).
Proof.
exact (fun s =>
       compRenSubst_prop xi_vty xi_cty xi_val xi_vrel xi_crel tau_vty tau_cty
         tau_val tau_vrel tau_crel _ _ _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma substRen_vrel (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
  (sigma_crel : nat -> crel) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_val : nat -> nat) (zeta_vrel : nat -> nat) (zeta_crel : nat -> nat)
  (s : vrel) :
  ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
    (subst_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s) =
  subst_vrel (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
    (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)
    (funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma_val)
    (funcomp (ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
       sigma_vrel)
    (funcomp (ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
       sigma_crel) s.
Proof.
exact (compSubstRen_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel
         zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_vrel_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (sigma_val : nat -> val)
  (sigma_vrel : nat -> vrel) (sigma_crel : nat -> crel)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (zeta_val : nat -> nat)
  (zeta_vrel : nat -> nat) (zeta_crel : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
       (subst_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel))
    (subst_vrel (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
       (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)
       (funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma_val)
       (funcomp (ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
          sigma_vrel)
       (funcomp (ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
          sigma_crel)).
Proof.
exact (fun s =>
       compSubstRen_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel
         zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_crel (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
  (sigma_crel : nat -> crel) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_val : nat -> nat) (zeta_vrel : nat -> nat) (zeta_crel : nat -> nat)
  (s : crel) :
  ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
    (subst_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s) =
  subst_crel (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
    (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)
    (funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma_val)
    (funcomp (ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
       sigma_vrel)
    (funcomp (ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
       sigma_crel) s.
Proof.
exact (compSubstRen_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel
         zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_crel_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (sigma_val : nat -> val)
  (sigma_vrel : nat -> vrel) (sigma_crel : nat -> crel)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (zeta_val : nat -> nat)
  (zeta_vrel : nat -> nat) (zeta_crel : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
       (subst_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel))
    (subst_crel (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
       (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)
       (funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma_val)
       (funcomp (ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
          sigma_vrel)
       (funcomp (ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
          sigma_crel)).
Proof.
exact (fun s =>
       compSubstRen_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel
         zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_prop (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
  (sigma_crel : nat -> crel) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_val : nat -> nat) (zeta_vrel : nat -> nat) (zeta_crel : nat -> nat)
  (s : prop) :
  ren_prop zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel
    (subst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s) =
  subst_prop (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
    (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)
    (funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma_val)
    (funcomp (ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
       sigma_vrel)
    (funcomp (ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
       sigma_crel) s.
Proof.
exact (compSubstRen_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel
         zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_prop_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (sigma_val : nat -> val)
  (sigma_vrel : nat -> vrel) (sigma_crel : nat -> crel)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (zeta_val : nat -> nat)
  (zeta_vrel : nat -> nat) (zeta_crel : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_prop zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
       (subst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel))
    (subst_prop (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
       (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)
       (funcomp (ren_val zeta_vty zeta_cty zeta_val) sigma_val)
       (funcomp (ren_vrel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
          sigma_vrel)
       (funcomp (ren_crel zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel)
          sigma_crel)).
Proof.
exact (fun s =>
       compSubstRen_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel
         zeta_vty zeta_cty zeta_val zeta_vrel zeta_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_vrel (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
  (sigma_crel : nat -> crel) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
  (tau_val : nat -> val) (tau_vrel : nat -> vrel) (tau_crel : nat -> crel)
  (s : vrel) :
  subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel
    (subst_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s) =
  subst_vrel (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
    (funcomp (subst_cty tau_vty tau_cty) sigma_cty)
    (funcomp (subst_val tau_vty tau_cty tau_val) sigma_val)
    (funcomp (subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel)
       sigma_vrel)
    (funcomp (subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel)
       sigma_crel) s.
Proof.
exact (compSubstSubst_vrel sigma_vty sigma_cty sigma_val sigma_vrel
         sigma_crel tau_vty tau_cty tau_val tau_vrel tau_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_vrel_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (sigma_val : nat -> val)
  (sigma_vrel : nat -> vrel) (sigma_crel : nat -> crel)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (tau_val : nat -> val)
  (tau_vrel : nat -> vrel) (tau_crel : nat -> crel) :
  pointwise_relation _ eq
    (funcomp (subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel)
       (subst_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel))
    (subst_vrel (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
       (funcomp (subst_cty tau_vty tau_cty) sigma_cty)
       (funcomp (subst_val tau_vty tau_cty tau_val) sigma_val)
       (funcomp (subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel)
          sigma_vrel)
       (funcomp (subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel)
          sigma_crel)).
Proof.
exact (fun s =>
       compSubstSubst_vrel sigma_vty sigma_cty sigma_val sigma_vrel
         sigma_crel tau_vty tau_cty tau_val tau_vrel tau_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_crel (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
  (sigma_crel : nat -> crel) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
  (tau_val : nat -> val) (tau_vrel : nat -> vrel) (tau_crel : nat -> crel)
  (s : crel) :
  subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel
    (subst_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s) =
  subst_crel (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
    (funcomp (subst_cty tau_vty tau_cty) sigma_cty)
    (funcomp (subst_val tau_vty tau_cty tau_val) sigma_val)
    (funcomp (subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel)
       sigma_vrel)
    (funcomp (subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel)
       sigma_crel) s.
Proof.
exact (compSubstSubst_crel sigma_vty sigma_cty sigma_val sigma_vrel
         sigma_crel tau_vty tau_cty tau_val tau_vrel tau_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_crel_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (sigma_val : nat -> val)
  (sigma_vrel : nat -> vrel) (sigma_crel : nat -> crel)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (tau_val : nat -> val)
  (tau_vrel : nat -> vrel) (tau_crel : nat -> crel) :
  pointwise_relation _ eq
    (funcomp (subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel)
       (subst_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel))
    (subst_crel (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
       (funcomp (subst_cty tau_vty tau_cty) sigma_cty)
       (funcomp (subst_val tau_vty tau_cty tau_val) sigma_val)
       (funcomp (subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel)
          sigma_vrel)
       (funcomp (subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel)
          sigma_crel)).
Proof.
exact (fun s =>
       compSubstSubst_crel sigma_vty sigma_cty sigma_val sigma_vrel
         sigma_crel tau_vty tau_cty tau_val tau_vrel tau_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_prop (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
  (sigma_crel : nat -> crel) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
  (tau_val : nat -> val) (tau_vrel : nat -> vrel) (tau_crel : nat -> crel)
  (s : prop) :
  subst_prop tau_vty tau_cty tau_val tau_vrel tau_crel
    (subst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s) =
  subst_prop (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
    (funcomp (subst_cty tau_vty tau_cty) sigma_cty)
    (funcomp (subst_val tau_vty tau_cty tau_val) sigma_val)
    (funcomp (subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel)
       sigma_vrel)
    (funcomp (subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel)
       sigma_crel) s.
Proof.
exact (compSubstSubst_prop sigma_vty sigma_cty sigma_val sigma_vrel
         sigma_crel tau_vty tau_cty tau_val tau_vrel tau_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_prop_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (sigma_val : nat -> val)
  (sigma_vrel : nat -> vrel) (sigma_crel : nat -> crel)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (tau_val : nat -> val)
  (tau_vrel : nat -> vrel) (tau_crel : nat -> crel) :
  pointwise_relation _ eq
    (funcomp (subst_prop tau_vty tau_cty tau_val tau_vrel tau_crel)
       (subst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel))
    (subst_prop (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
       (funcomp (subst_cty tau_vty tau_cty) sigma_cty)
       (funcomp (subst_val tau_vty tau_cty tau_val) sigma_val)
       (funcomp (subst_vrel tau_vty tau_cty tau_val tau_vrel tau_crel)
          sigma_vrel)
       (funcomp (subst_crel tau_vty tau_cty tau_val tau_vrel tau_crel)
          sigma_crel)).
Proof.
exact (fun s =>
       compSubstSubst_prop sigma_vty sigma_cty sigma_val sigma_vrel
         sigma_crel tau_vty tau_cty tau_val tau_vrel tau_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_vty_vrel (xi : nat -> nat) (sigma : nat -> vrel)
  (Eq : forall x, funcomp (var_vrel) xi x = sigma x) :
  forall x, funcomp (var_vrel) (upRen_vty_vrel xi) x = up_vty_vrel sigma x.
Proof.
exact (fun n => ap (ren_vrel shift id id id id) (Eq n)).
Qed.

Lemma rinstInst_up_vty_crel (xi : nat -> nat) (sigma : nat -> crel)
  (Eq : forall x, funcomp (var_crel) xi x = sigma x) :
  forall x, funcomp (var_crel) (upRen_vty_crel xi) x = up_vty_crel sigma x.
Proof.
exact (fun n => ap (ren_crel shift id id id id) (Eq n)).
Qed.

Lemma rinstInst_up_cty_vrel (xi : nat -> nat) (sigma : nat -> vrel)
  (Eq : forall x, funcomp (var_vrel) xi x = sigma x) :
  forall x, funcomp (var_vrel) (upRen_cty_vrel xi) x = up_cty_vrel sigma x.
Proof.
exact (fun n => ap (ren_vrel id shift id id id) (Eq n)).
Qed.

Lemma rinstInst_up_cty_crel (xi : nat -> nat) (sigma : nat -> crel)
  (Eq : forall x, funcomp (var_crel) xi x = sigma x) :
  forall x, funcomp (var_crel) (upRen_cty_crel xi) x = up_cty_crel sigma x.
Proof.
exact (fun n => ap (ren_crel id shift id id id) (Eq n)).
Qed.

Lemma rinstInst_up_val_vrel (xi : nat -> nat) (sigma : nat -> vrel)
  (Eq : forall x, funcomp (var_vrel) xi x = sigma x) :
  forall x, funcomp (var_vrel) (upRen_val_vrel xi) x = up_val_vrel sigma x.
Proof.
exact (fun n => ap (ren_vrel id id shift id id) (Eq n)).
Qed.

Lemma rinstInst_up_val_crel (xi : nat -> nat) (sigma : nat -> crel)
  (Eq : forall x, funcomp (var_crel) xi x = sigma x) :
  forall x, funcomp (var_crel) (upRen_val_crel xi) x = up_val_crel sigma x.
Proof.
exact (fun n => ap (ren_crel id id shift id id) (Eq n)).
Qed.

Lemma rinstInst_up_vrel_vty (xi : nat -> nat) (sigma : nat -> vty)
  (Eq : forall x, funcomp (var_vty) xi x = sigma x) :
  forall x, funcomp (var_vty) (upRen_vrel_vty xi) x = up_vrel_vty sigma x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma rinstInst_up_vrel_cty (xi : nat -> nat) (sigma : nat -> cty)
  (Eq : forall x, funcomp (var_cty) xi x = sigma x) :
  forall x, funcomp (var_cty) (upRen_vrel_cty xi) x = up_vrel_cty sigma x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma rinstInst_up_vrel_val (xi : nat -> nat) (sigma : nat -> val)
  (Eq : forall x, funcomp (var_val) xi x = sigma x) :
  forall x, funcomp (var_val) (upRen_vrel_val xi) x = up_vrel_val sigma x.
Proof.
exact (fun n => ap (ren_val id id id) (Eq n)).
Qed.

Lemma rinstInst_up_vrel_vrel (xi : nat -> nat) (sigma : nat -> vrel)
  (Eq : forall x, funcomp (var_vrel) xi x = sigma x) :
  forall x, funcomp (var_vrel) (upRen_vrel_vrel xi) x = up_vrel_vrel sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_vrel id id id shift id) (Eq n')
       | O => eq_refl
       end).
Qed.

Lemma rinstInst_up_vrel_crel (xi : nat -> nat) (sigma : nat -> crel)
  (Eq : forall x, funcomp (var_crel) xi x = sigma x) :
  forall x, funcomp (var_crel) (upRen_vrel_crel xi) x = up_vrel_crel sigma x.
Proof.
exact (fun n => ap (ren_crel id id id shift id) (Eq n)).
Qed.

Lemma rinstInst_up_crel_vty (xi : nat -> nat) (sigma : nat -> vty)
  (Eq : forall x, funcomp (var_vty) xi x = sigma x) :
  forall x, funcomp (var_vty) (upRen_crel_vty xi) x = up_crel_vty sigma x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma rinstInst_up_crel_cty (xi : nat -> nat) (sigma : nat -> cty)
  (Eq : forall x, funcomp (var_cty) xi x = sigma x) :
  forall x, funcomp (var_cty) (upRen_crel_cty xi) x = up_crel_cty sigma x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma rinstInst_up_crel_val (xi : nat -> nat) (sigma : nat -> val)
  (Eq : forall x, funcomp (var_val) xi x = sigma x) :
  forall x, funcomp (var_val) (upRen_crel_val xi) x = up_crel_val sigma x.
Proof.
exact (fun n => ap (ren_val id id id) (Eq n)).
Qed.

Lemma rinstInst_up_crel_vrel (xi : nat -> nat) (sigma : nat -> vrel)
  (Eq : forall x, funcomp (var_vrel) xi x = sigma x) :
  forall x, funcomp (var_vrel) (upRen_crel_vrel xi) x = up_crel_vrel sigma x.
Proof.
exact (fun n => ap (ren_vrel id id id id shift) (Eq n)).
Qed.

Lemma rinstInst_up_crel_crel (xi : nat -> nat) (sigma : nat -> crel)
  (Eq : forall x, funcomp (var_crel) xi x = sigma x) :
  forall x, funcomp (var_crel) (upRen_crel_crel xi) x = up_crel_crel sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_crel id id id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_vrel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
(sigma_vty : nat -> vty) (sigma_cty : nat -> cty) (sigma_val : nat -> val)
(sigma_vrel : nat -> vrel) (sigma_crel : nat -> crel)
(Eq_vty : forall x, funcomp (var_vty) xi_vty x = sigma_vty x)
(Eq_cty : forall x, funcomp (var_cty) xi_cty x = sigma_cty x)
(Eq_val : forall x, funcomp (var_val) xi_val x = sigma_val x)
(Eq_vrel : forall x, funcomp (var_vrel) xi_vrel x = sigma_vrel x)
(Eq_crel : forall x, funcomp (var_crel) xi_crel x = sigma_crel x) (s : vrel)
{struct s} :
ren_vrel xi_vty xi_cty xi_val xi_vrel xi_crel s =
subst_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s :=
  match s with
  | var_vrel s0 => Eq_vrel s0
  | VComp s0 s1 s2 =>
      congr_VComp
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
        (rinst_inst_prop (upRen_val_vty (upRen_val_vty xi_vty))
           (upRen_val_cty (upRen_val_cty xi_cty))
           (upRen_val_val (upRen_val_val xi_val))
           (upRen_val_vrel (upRen_val_vrel xi_vrel))
           (upRen_val_crel (upRen_val_crel xi_crel))
           (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (up_val_vrel (up_val_vrel sigma_vrel))
           (up_val_crel (up_val_crel sigma_crel))
           (rinstInst_up_val_vty _ _ (rinstInst_up_val_vty _ _ Eq_vty))
           (rinstInst_up_val_cty _ _ (rinstInst_up_val_cty _ _ Eq_cty))
           (rinstInst_up_val_val _ _ (rinstInst_up_val_val _ _ Eq_val))
           (rinstInst_up_val_vrel _ _ (rinstInst_up_val_vrel _ _ Eq_vrel))
           (rinstInst_up_val_crel _ _ (rinstInst_up_val_crel _ _ Eq_crel)) s2)
  end
with rinst_inst_crel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
(sigma_vty : nat -> vty) (sigma_cty : nat -> cty) (sigma_val : nat -> val)
(sigma_vrel : nat -> vrel) (sigma_crel : nat -> crel)
(Eq_vty : forall x, funcomp (var_vty) xi_vty x = sigma_vty x)
(Eq_cty : forall x, funcomp (var_cty) xi_cty x = sigma_cty x)
(Eq_val : forall x, funcomp (var_val) xi_val x = sigma_val x)
(Eq_vrel : forall x, funcomp (var_vrel) xi_vrel x = sigma_vrel x)
(Eq_crel : forall x, funcomp (var_crel) xi_crel x = sigma_crel x) (s : crel)
{struct s} :
ren_crel xi_vty xi_cty xi_val xi_vrel xi_crel s =
subst_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s :=
  match s with
  | var_crel s0 => Eq_crel s0
  | CComp s0 s1 s2 =>
      congr_CComp
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
        (rinst_inst_prop (upRen_val_vty (upRen_val_vty xi_vty))
           (upRen_val_cty (upRen_val_cty xi_cty))
           (upRen_val_val (upRen_val_val xi_val))
           (upRen_val_vrel (upRen_val_vrel xi_vrel))
           (upRen_val_crel (upRen_val_crel xi_crel))
           (up_val_vty (up_val_vty sigma_vty))
           (up_val_cty (up_val_cty sigma_cty))
           (up_val_val (up_val_val sigma_val))
           (up_val_vrel (up_val_vrel sigma_vrel))
           (up_val_crel (up_val_crel sigma_crel))
           (rinstInst_up_val_vty _ _ (rinstInst_up_val_vty _ _ Eq_vty))
           (rinstInst_up_val_cty _ _ (rinstInst_up_val_cty _ _ Eq_cty))
           (rinstInst_up_val_val _ _ (rinstInst_up_val_val _ _ Eq_val))
           (rinstInst_up_val_vrel _ _ (rinstInst_up_val_vrel _ _ Eq_vrel))
           (rinstInst_up_val_crel _ _ (rinstInst_up_val_crel _ _ Eq_crel)) s2)
  end
with rinst_inst_prop (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
(sigma_vty : nat -> vty) (sigma_cty : nat -> cty) (sigma_val : nat -> val)
(sigma_vrel : nat -> vrel) (sigma_crel : nat -> crel)
(Eq_vty : forall x, funcomp (var_vty) xi_vty x = sigma_vty x)
(Eq_cty : forall x, funcomp (var_cty) xi_cty x = sigma_cty x)
(Eq_val : forall x, funcomp (var_val) xi_val x = sigma_val x)
(Eq_vrel : forall x, funcomp (var_vrel) xi_vrel x = sigma_vrel x)
(Eq_crel : forall x, funcomp (var_crel) xi_crel x = sigma_crel x) (s : prop)
{struct s} :
ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel s =
subst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s :=
  match s with
  | PFalse => congr_PFalse
  | PAnd s0 s1 =>
      congr_PAnd
        (rinst_inst_prop xi_vty xi_cty xi_val xi_vrel xi_crel sigma_vty
           sigma_cty sigma_val sigma_vrel sigma_crel Eq_vty Eq_cty Eq_val
           Eq_vrel Eq_crel s0)
        (rinst_inst_prop xi_vty xi_cty xi_val xi_vrel xi_crel sigma_vty
           sigma_cty sigma_val sigma_vrel sigma_crel Eq_vty Eq_cty Eq_val
           Eq_vrel Eq_crel s1)
  | POr s0 s1 =>
      congr_POr
        (rinst_inst_prop xi_vty xi_cty xi_val xi_vrel xi_crel sigma_vty
           sigma_cty sigma_val sigma_vrel sigma_crel Eq_vty Eq_cty Eq_val
           Eq_vrel Eq_crel s0)
        (rinst_inst_prop xi_vty xi_cty xi_val xi_vrel xi_crel sigma_vty
           sigma_cty sigma_val sigma_vrel sigma_crel Eq_vty Eq_cty Eq_val
           Eq_vrel Eq_crel s1)
  | PImp s0 s1 =>
      congr_PImp
        (rinst_inst_prop xi_vty xi_cty xi_val xi_vrel xi_crel sigma_vty
           sigma_cty sigma_val sigma_vrel sigma_crel Eq_vty Eq_cty Eq_val
           Eq_vrel Eq_crel s0)
        (rinst_inst_prop xi_vty xi_cty xi_val xi_vrel xi_crel sigma_vty
           sigma_cty sigma_val sigma_vrel sigma_crel Eq_vty Eq_cty Eq_val
           Eq_vrel Eq_crel s1)
  | PEqV s0 s1 s2 =>
      congr_PEqV
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_val xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s1)
        (rinst_inst_val xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s2)
  | PEqC s0 s1 s2 =>
      congr_PEqC
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_comp xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s1)
        (rinst_inst_comp xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s2)
  | PRelV s0 s1 s2 =>
      congr_PRelV
        (rinst_inst_vrel xi_vty xi_cty xi_val xi_vrel xi_crel sigma_vty
           sigma_cty sigma_val sigma_vrel sigma_crel Eq_vty Eq_cty Eq_val
           Eq_vrel Eq_crel s0)
        (rinst_inst_val xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s1)
        (rinst_inst_val xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s2)
  | PRelC s0 s1 s2 =>
      congr_PRelC
        (rinst_inst_crel xi_vty xi_cty xi_val xi_vrel xi_crel sigma_vty
           sigma_cty sigma_val sigma_vrel sigma_crel Eq_vty Eq_cty Eq_val
           Eq_vrel Eq_crel s0)
        (rinst_inst_comp xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s1)
        (rinst_inst_comp xi_vty xi_cty xi_val sigma_vty sigma_cty sigma_val
           Eq_vty Eq_cty Eq_val s2)
  | PAllV s0 s1 =>
      congr_PAllV
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_prop (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (upRen_val_vrel xi_vrel)
           (upRen_val_crel xi_crel) (up_val_vty sigma_vty)
           (up_val_cty sigma_cty) (up_val_val sigma_val)
           (up_val_vrel sigma_vrel) (up_val_crel sigma_crel)
           (rinstInst_up_val_vty _ _ Eq_vty)
           (rinstInst_up_val_cty _ _ Eq_cty)
           (rinstInst_up_val_val _ _ Eq_val)
           (rinstInst_up_val_vrel _ _ Eq_vrel)
           (rinstInst_up_val_crel _ _ Eq_crel) s1)
  | PExV s0 s1 =>
      congr_PExV
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_prop (upRen_val_vty xi_vty) (upRen_val_cty xi_cty)
           (upRen_val_val xi_val) (upRen_val_vrel xi_vrel)
           (upRen_val_crel xi_crel) (up_val_vty sigma_vty)
           (up_val_cty sigma_cty) (up_val_val sigma_val)
           (up_val_vrel sigma_vrel) (up_val_crel sigma_crel)
           (rinstInst_up_val_vty _ _ Eq_vty)
           (rinstInst_up_val_cty _ _ Eq_cty)
           (rinstInst_up_val_val _ _ Eq_val)
           (rinstInst_up_val_vrel _ _ Eq_vrel)
           (rinstInst_up_val_crel _ _ Eq_crel) s1)
  | PAllT s0 =>
      congr_PAllT
        (rinst_inst_prop (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_val xi_val) (upRen_vty_vrel xi_vrel)
           (upRen_vty_crel xi_crel) (up_vty_vty sigma_vty)
           (up_vty_cty sigma_cty) (up_vty_val sigma_val)
           (up_vty_vrel sigma_vrel) (up_vty_crel sigma_crel)
           (rinstInst_up_vty_vty _ _ Eq_vty)
           (rinstInst_up_vty_cty _ _ Eq_cty)
           (rinstInst_up_vty_val _ _ Eq_val)
           (rinstInst_up_vty_vrel _ _ Eq_vrel)
           (rinstInst_up_vty_crel _ _ Eq_crel) s0)
  | PExT s0 =>
      congr_PExT
        (rinst_inst_prop (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_val xi_val) (upRen_vty_vrel xi_vrel)
           (upRen_vty_crel xi_crel) (up_vty_vty sigma_vty)
           (up_vty_cty sigma_cty) (up_vty_val sigma_val)
           (up_vty_vrel sigma_vrel) (up_vty_crel sigma_crel)
           (rinstInst_up_vty_vty _ _ Eq_vty)
           (rinstInst_up_vty_cty _ _ Eq_cty)
           (rinstInst_up_vty_val _ _ Eq_val)
           (rinstInst_up_vty_vrel _ _ Eq_vrel)
           (rinstInst_up_vty_crel _ _ Eq_crel) s0)
  | PAllCT s0 =>
      congr_PAllCT
        (rinst_inst_prop (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_val xi_val) (upRen_cty_vrel xi_vrel)
           (upRen_cty_crel xi_crel) (up_cty_vty sigma_vty)
           (up_cty_cty sigma_cty) (up_cty_val sigma_val)
           (up_cty_vrel sigma_vrel) (up_cty_crel sigma_crel)
           (rinstInst_up_cty_vty _ _ Eq_vty)
           (rinstInst_up_cty_cty _ _ Eq_cty)
           (rinstInst_up_cty_val _ _ Eq_val)
           (rinstInst_up_cty_vrel _ _ Eq_vrel)
           (rinstInst_up_cty_crel _ _ Eq_crel) s0)
  | PExCT s0 =>
      congr_PExCT
        (rinst_inst_prop (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_val xi_val) (upRen_cty_vrel xi_vrel)
           (upRen_cty_crel xi_crel) (up_cty_vty sigma_vty)
           (up_cty_cty sigma_cty) (up_cty_val sigma_val)
           (up_cty_vrel sigma_vrel) (up_cty_crel sigma_crel)
           (rinstInst_up_cty_vty _ _ Eq_vty)
           (rinstInst_up_cty_cty _ _ Eq_cty)
           (rinstInst_up_cty_val _ _ Eq_val)
           (rinstInst_up_cty_vrel _ _ Eq_vrel)
           (rinstInst_up_cty_crel _ _ Eq_crel) s0)
  | PAllR s0 s1 s2 =>
      congr_PAllR
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
        (rinst_inst_prop (upRen_vrel_vty xi_vty) (upRen_vrel_cty xi_cty)
           (upRen_vrel_val xi_val) (upRen_vrel_vrel xi_vrel)
           (upRen_vrel_crel xi_crel) (up_vrel_vty sigma_vty)
           (up_vrel_cty sigma_cty) (up_vrel_val sigma_val)
           (up_vrel_vrel sigma_vrel) (up_vrel_crel sigma_crel)
           (rinstInst_up_vrel_vty _ _ Eq_vty)
           (rinstInst_up_vrel_cty _ _ Eq_cty)
           (rinstInst_up_vrel_val _ _ Eq_val)
           (rinstInst_up_vrel_vrel _ _ Eq_vrel)
           (rinstInst_up_vrel_crel _ _ Eq_crel) s2)
  | PExR s0 s1 s2 =>
      congr_PExR
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
        (rinst_inst_prop (upRen_vrel_vty xi_vty) (upRen_vrel_cty xi_cty)
           (upRen_vrel_val xi_val) (upRen_vrel_vrel xi_vrel)
           (upRen_vrel_crel xi_crel) (up_vrel_vty sigma_vty)
           (up_vrel_cty sigma_cty) (up_vrel_val sigma_val)
           (up_vrel_vrel sigma_vrel) (up_vrel_crel sigma_crel)
           (rinstInst_up_vrel_vty _ _ Eq_vty)
           (rinstInst_up_vrel_cty _ _ Eq_cty)
           (rinstInst_up_vrel_val _ _ Eq_val)
           (rinstInst_up_vrel_vrel _ _ Eq_vrel)
           (rinstInst_up_vrel_crel _ _ Eq_crel) s2)
  | PAllCR s0 s1 s2 =>
      congr_PAllCR
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
        (rinst_inst_prop (upRen_crel_vty xi_vty) (upRen_crel_cty xi_cty)
           (upRen_crel_val xi_val) (upRen_crel_vrel xi_vrel)
           (upRen_crel_crel xi_crel) (up_crel_vty sigma_vty)
           (up_crel_cty sigma_cty) (up_crel_val sigma_val)
           (up_crel_vrel sigma_vrel) (up_crel_crel sigma_crel)
           (rinstInst_up_crel_vty _ _ Eq_vty)
           (rinstInst_up_crel_cty _ _ Eq_cty)
           (rinstInst_up_crel_val _ _ Eq_val)
           (rinstInst_up_crel_vrel _ _ Eq_vrel)
           (rinstInst_up_crel_crel _ _ Eq_crel) s2)
  | PExCR s0 s1 s2 =>
      congr_PExCR
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
        (rinst_inst_prop (upRen_crel_vty xi_vty) (upRen_crel_cty xi_cty)
           (upRen_crel_val xi_val) (upRen_crel_vrel xi_vrel)
           (upRen_crel_crel xi_crel) (up_crel_vty sigma_vty)
           (up_crel_cty sigma_cty) (up_crel_val sigma_val)
           (up_crel_vrel sigma_vrel) (up_crel_crel sigma_crel)
           (rinstInst_up_crel_vty _ _ Eq_vty)
           (rinstInst_up_crel_cty _ _ Eq_cty)
           (rinstInst_up_crel_val _ _ Eq_val)
           (rinstInst_up_crel_vrel _ _ Eq_vrel)
           (rinstInst_up_crel_crel _ _ Eq_crel) s2)
  end.

Lemma rinstInst'_vrel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (s : vrel) :
  ren_vrel xi_vty xi_cty xi_val xi_vrel xi_crel s =
  subst_vrel (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)
    (funcomp (var_val) xi_val) (funcomp (var_vrel) xi_vrel)
    (funcomp (var_crel) xi_crel) s.
Proof.
exact (rinst_inst_vrel xi_vty xi_cty xi_val xi_vrel xi_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_vrel_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat) :
  pointwise_relation _ eq (ren_vrel xi_vty xi_cty xi_val xi_vrel xi_crel)
    (subst_vrel (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)
       (funcomp (var_val) xi_val) (funcomp (var_vrel) xi_vrel)
       (funcomp (var_crel) xi_crel)).
Proof.
exact (fun s =>
       rinst_inst_vrel xi_vty xi_cty xi_val xi_vrel xi_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_crel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (s : crel) :
  ren_crel xi_vty xi_cty xi_val xi_vrel xi_crel s =
  subst_crel (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)
    (funcomp (var_val) xi_val) (funcomp (var_vrel) xi_vrel)
    (funcomp (var_crel) xi_crel) s.
Proof.
exact (rinst_inst_crel xi_vty xi_cty xi_val xi_vrel xi_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_crel_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat) :
  pointwise_relation _ eq (ren_crel xi_vty xi_cty xi_val xi_vrel xi_crel)
    (subst_crel (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)
       (funcomp (var_val) xi_val) (funcomp (var_vrel) xi_vrel)
       (funcomp (var_crel) xi_crel)).
Proof.
exact (fun s =>
       rinst_inst_crel xi_vty xi_cty xi_val xi_vrel xi_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_prop (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (s : prop) :
  ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel s =
  subst_prop (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)
    (funcomp (var_val) xi_val) (funcomp (var_vrel) xi_vrel)
    (funcomp (var_crel) xi_crel) s.
Proof.
exact (rinst_inst_prop xi_vty xi_cty xi_val xi_vrel xi_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_prop_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat) :
  pointwise_relation _ eq (ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel)
    (subst_prop (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)
       (funcomp (var_val) xi_val) (funcomp (var_vrel) xi_vrel)
       (funcomp (var_crel) xi_crel)).
Proof.
exact (fun s =>
       rinst_inst_prop xi_vty xi_cty xi_val xi_vrel xi_crel _ _ _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_vrel (s : vrel) :
  subst_vrel (var_vty) (var_cty) (var_val) (var_vrel) (var_crel) s = s.
Proof.
exact (idSubst_vrel (var_vty) (var_cty) (var_val) (var_vrel) (var_crel)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_vrel_pointwise :
  pointwise_relation _ eq
    (subst_vrel (var_vty) (var_cty) (var_val) (var_vrel) (var_crel)) id.
Proof.
exact (fun s =>
       idSubst_vrel (var_vty) (var_cty) (var_val) (var_vrel) (var_crel)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_crel (s : crel) :
  subst_crel (var_vty) (var_cty) (var_val) (var_vrel) (var_crel) s = s.
Proof.
exact (idSubst_crel (var_vty) (var_cty) (var_val) (var_vrel) (var_crel)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_crel_pointwise :
  pointwise_relation _ eq
    (subst_crel (var_vty) (var_cty) (var_val) (var_vrel) (var_crel)) id.
Proof.
exact (fun s =>
       idSubst_crel (var_vty) (var_cty) (var_val) (var_vrel) (var_crel)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_prop (s : prop) :
  subst_prop (var_vty) (var_cty) (var_val) (var_vrel) (var_crel) s = s.
Proof.
exact (idSubst_prop (var_vty) (var_cty) (var_val) (var_vrel) (var_crel)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_prop_pointwise :
  pointwise_relation _ eq
    (subst_prop (var_vty) (var_cty) (var_val) (var_vrel) (var_crel)) id.
Proof.
exact (fun s =>
       idSubst_prop (var_vty) (var_cty) (var_val) (var_vrel) (var_crel)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_vrel (s : vrel) : ren_vrel id id id id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_vrel s)
         (rinstInst'_vrel id id id id id s)).
Qed.

Lemma rinstId'_vrel_pointwise :
  pointwise_relation _ eq (@ren_vrel id id id id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_vrel s)
         (rinstInst'_vrel id id id id id s)).
Qed.

Lemma rinstId'_crel (s : crel) : ren_crel id id id id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_crel s)
         (rinstInst'_crel id id id id id s)).
Qed.

Lemma rinstId'_crel_pointwise :
  pointwise_relation _ eq (@ren_crel id id id id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_crel s)
         (rinstInst'_crel id id id id id s)).
Qed.

Lemma rinstId'_prop (s : prop) : ren_prop id id id id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_prop s)
         (rinstInst'_prop id id id id id s)).
Qed.

Lemma rinstId'_prop_pointwise :
  pointwise_relation _ eq (@ren_prop id id id id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_prop s)
         (rinstInst'_prop id id id id id s)).
Qed.

Lemma varL'_vrel (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
  (sigma_crel : nat -> crel) (x : nat) :
  subst_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel (var_vrel x) =
  sigma_vrel x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_vrel_pointwise (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
  (sigma_crel : nat -> crel) :
  pointwise_relation _ eq
    (funcomp (subst_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel)
       (var_vrel)) sigma_vrel.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varL'_crel (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
  (sigma_crel : nat -> crel) (x : nat) :
  subst_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel (var_crel x) =
  sigma_crel x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_crel_pointwise (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_val : nat -> val) (sigma_vrel : nat -> vrel)
  (sigma_crel : nat -> crel) :
  pointwise_relation _ eq
    (funcomp (subst_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel)
       (var_crel)) sigma_crel.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_vrel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (x : nat) :
  ren_vrel xi_vty xi_cty xi_val xi_vrel xi_crel (var_vrel x) =
  var_vrel (xi_vrel x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_vrel_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_vrel xi_vty xi_cty xi_val xi_vrel xi_crel) (var_vrel))
    (funcomp (var_vrel) xi_vrel).
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_crel (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat)
  (x : nat) :
  ren_crel xi_vty xi_cty xi_val xi_vrel xi_crel (var_crel x) =
  var_crel (xi_crel x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_crel_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_val : nat -> nat) (xi_vrel : nat -> nat) (xi_crel : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_crel xi_vty xi_cty xi_val xi_vrel xi_crel) (var_crel))
    (funcomp (var_crel) xi_crel).
Proof.
exact (fun x => eq_refl).
Qed.

Class Up_prop X Y :=
    up_prop : X -> Y.

Class Up_crel X Y :=
    up_crel : X -> Y.

Class Up_vrel X Y :=
    up_vrel : X -> Y.

Class Up_comp X Y :=
    up_comp : X -> Y.

Class Up_val X Y :=
    up_val : X -> Y.

Class Up_cty X Y :=
    up_cty : X -> Y.

Class Up_vty X Y :=
    up_vty : X -> Y.

#[global]
Instance Subst_prop : (Subst5 _ _ _ _ _ _ _) := @subst_prop.

#[global]
Instance Subst_crel : (Subst5 _ _ _ _ _ _ _) := @subst_crel.

#[global]
Instance Subst_vrel : (Subst5 _ _ _ _ _ _ _) := @subst_vrel.

#[global] Instance Up_crel_crel : (Up_crel _ _) := @up_crel_crel.

#[global] Instance Up_crel_vrel : (Up_vrel _ _) := @up_crel_vrel.

#[global] Instance Up_crel_val : (Up_val _ _) := @up_crel_val.

#[global] Instance Up_crel_cty : (Up_cty _ _) := @up_crel_cty.

#[global] Instance Up_crel_vty : (Up_vty _ _) := @up_crel_vty.

#[global] Instance Up_vrel_crel : (Up_crel _ _) := @up_vrel_crel.

#[global] Instance Up_vrel_vrel : (Up_vrel _ _) := @up_vrel_vrel.

#[global] Instance Up_vrel_val : (Up_val _ _) := @up_vrel_val.

#[global] Instance Up_vrel_cty : (Up_cty _ _) := @up_vrel_cty.

#[global] Instance Up_vrel_vty : (Up_vty _ _) := @up_vrel_vty.

#[global] Instance Up_val_crel : (Up_crel _ _) := @up_val_crel.

#[global] Instance Up_val_vrel : (Up_vrel _ _) := @up_val_vrel.

#[global] Instance Up_cty_crel : (Up_crel _ _) := @up_cty_crel.

#[global] Instance Up_cty_vrel : (Up_vrel _ _) := @up_cty_vrel.

#[global] Instance Up_vty_crel : (Up_crel _ _) := @up_vty_crel.

#[global] Instance Up_vty_vrel : (Up_vrel _ _) := @up_vty_vrel.

#[global] Instance Ren_prop : (Ren5 _ _ _ _ _ _ _) := @ren_prop.

#[global] Instance Ren_crel : (Ren5 _ _ _ _ _ _ _) := @ren_crel.

#[global] Instance Ren_vrel : (Ren5 _ _ _ _ _ _ _) := @ren_vrel.

#[global] Instance VarInstance_crel : (Var _ _) := @var_crel.

#[global] Instance VarInstance_vrel : (Var _ _) := @var_vrel.

#[global] Instance Subst_comp : (Subst3 _ _ _ _ _) := @subst_comp.

#[global] Instance Subst_val : (Subst3 _ _ _ _ _) := @subst_val.

#[global] Instance Up_val_val : (Up_val _ _) := @up_val_val.

#[global] Instance Up_val_cty : (Up_cty _ _) := @up_val_cty.

#[global] Instance Up_val_vty : (Up_vty _ _) := @up_val_vty.

#[global] Instance Up_cty_val : (Up_val _ _) := @up_cty_val.

#[global] Instance Up_vty_val : (Up_val _ _) := @up_vty_val.

#[global] Instance Ren_comp : (Ren3 _ _ _ _ _) := @ren_comp.

#[global] Instance Ren_val : (Ren3 _ _ _ _ _) := @ren_val.

#[global] Instance VarInstance_val : (Var _ _) := @var_val.

#[global] Instance Subst_cty : (Subst2 _ _ _ _) := @subst_cty.

#[global] Instance Subst_vty : (Subst2 _ _ _ _) := @subst_vty.

#[global] Instance Up_cty_cty : (Up_cty _ _) := @up_cty_cty.

#[global] Instance Up_cty_vty : (Up_vty _ _) := @up_cty_vty.

#[global] Instance Up_vty_cty : (Up_cty _ _) := @up_vty_cty.

#[global] Instance Up_vty_vty : (Up_vty _ _) := @up_vty_vty.

#[global] Instance Ren_cty : (Ren2 _ _ _ _) := @ren_cty.

#[global] Instance Ren_vty : (Ren2 _ _ _ _) := @ren_vty.

#[global] Instance VarInstance_cty : (Var _ _) := @var_cty.

#[global]
Instance VarInstance_vty : (Var _ _) := @var_vty.

Notation "s [ sigma_vty ; sigma_cty ; sigma_val ; sigma_vrel ; sigma_crel ]"
:= (subst_prop sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__prop" := up_prop (only printing)  : subst_scope.

Notation "s [ sigma_vty ; sigma_cty ; sigma_val ; sigma_vrel ; sigma_crel ]"
:= (subst_crel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__crel" := up_crel (only printing)  : subst_scope.

Notation "s [ sigma_vty ; sigma_cty ; sigma_val ; sigma_vrel ; sigma_crel ]"
:= (subst_vrel sigma_vty sigma_cty sigma_val sigma_vrel sigma_crel s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__vrel" := up_vrel (only printing)  : subst_scope.

Notation "↑__crel" := up_crel_crel (only printing)  : subst_scope.

Notation "↑__vrel" := up_crel_vrel (only printing)  : subst_scope.

Notation "↑__val" := up_crel_val (only printing)  : subst_scope.

Notation "↑__cty" := up_crel_cty (only printing)  : subst_scope.

Notation "↑__vty" := up_crel_vty (only printing)  : subst_scope.

Notation "↑__crel" := up_vrel_crel (only printing)  : subst_scope.

Notation "↑__vrel" := up_vrel_vrel (only printing)  : subst_scope.

Notation "↑__val" := up_vrel_val (only printing)  : subst_scope.

Notation "↑__cty" := up_vrel_cty (only printing)  : subst_scope.

Notation "↑__vty" := up_vrel_vty (only printing)  : subst_scope.

Notation "↑__crel" := up_val_crel (only printing)  : subst_scope.

Notation "↑__vrel" := up_val_vrel (only printing)  : subst_scope.

Notation "↑__crel" := up_cty_crel (only printing)  : subst_scope.

Notation "↑__vrel" := up_cty_vrel (only printing)  : subst_scope.

Notation "↑__crel" := up_vty_crel (only printing)  : subst_scope.

Notation "↑__vrel" := up_vty_vrel (only printing)  : subst_scope.

Notation "s ⟨ xi_vty ; xi_cty ; xi_val ; xi_vrel ; xi_crel ⟩" :=
(ren_prop xi_vty xi_cty xi_val xi_vrel xi_crel s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "s ⟨ xi_vty ; xi_cty ; xi_val ; xi_vrel ; xi_crel ⟩" :=
(ren_crel xi_vty xi_cty xi_val xi_vrel xi_crel s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "s ⟨ xi_vty ; xi_cty ; xi_val ; xi_vrel ; xi_crel ⟩" :=
(ren_vrel xi_vty xi_cty xi_val xi_vrel xi_crel s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := var_crel ( at level 1, only printing)  : subst_scope.

Notation "x '__crel'" := (@ids _ _ VarInstance_crel x)
( at level 5, format "x __crel", only printing)  : subst_scope.

Notation "x '__crel'" := (var_crel x) ( at level 5, format "x __crel")  :
subst_scope.

Notation "'var'" := var_vrel ( at level 1, only printing)  : subst_scope.

Notation "x '__vrel'" := (@ids _ _ VarInstance_vrel x)
( at level 5, format "x __vrel", only printing)  : subst_scope.

Notation "x '__vrel'" := (var_vrel x) ( at level 5, format "x __vrel")  :
subst_scope.

Notation "s [ sigma_vty ; sigma_cty ; sigma_val ]" :=
(subst_comp sigma_vty sigma_cty sigma_val s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__comp" := up_comp (only printing)  : subst_scope.

Notation "s [ sigma_vty ; sigma_cty ; sigma_val ]" :=
(subst_val sigma_vty sigma_cty sigma_val s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__val" := up_val (only printing)  : subst_scope.

Notation "↑__val" := up_val_val (only printing)  : subst_scope.

Notation "↑__cty" := up_val_cty (only printing)  : subst_scope.

Notation "↑__vty" := up_val_vty (only printing)  : subst_scope.

Notation "↑__val" := up_cty_val (only printing)  : subst_scope.

Notation "↑__val" := up_vty_val (only printing)  : subst_scope.

Notation "s ⟨ xi_vty ; xi_cty ; xi_val ⟩" :=
(ren_comp xi_vty xi_cty xi_val s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "s ⟨ xi_vty ; xi_cty ; xi_val ⟩" := (ren_val xi_vty xi_cty xi_val s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := var_val ( at level 1, only printing)  : subst_scope.

Notation "x '__val'" := (@ids _ _ VarInstance_val x)
( at level 5, format "x __val", only printing)  : subst_scope.

Notation "x '__val'" := (var_val x) ( at level 5, format "x __val")  :
subst_scope.

Notation "s [ sigma_vty ; sigma_cty ]" := (subst_cty sigma_vty sigma_cty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__cty" := up_cty (only printing)  : subst_scope.

Notation "s [ sigma_vty ; sigma_cty ]" := (subst_vty sigma_vty sigma_cty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__vty" := up_vty (only printing)  : subst_scope.

Notation "↑__cty" := up_cty_cty (only printing)  : subst_scope.

Notation "↑__vty" := up_cty_vty (only printing)  : subst_scope.

Notation "↑__cty" := up_vty_cty (only printing)  : subst_scope.

Notation "↑__vty" := up_vty_vty (only printing)  : subst_scope.

Notation "s ⟨ xi_vty ; xi_cty ⟩" := (ren_cty xi_vty xi_cty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "s ⟨ xi_vty ; xi_cty ⟩" := (ren_vty xi_vty xi_cty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := var_cty ( at level 1, only printing)  : subst_scope.

Notation "x '__cty'" := (@ids _ _ VarInstance_cty x)
( at level 5, format "x __cty", only printing)  : subst_scope.

Notation "x '__cty'" := (var_cty x) ( at level 5, format "x __cty")  :
subst_scope.

Notation "'var'" := var_vty ( at level 1, only printing)  : subst_scope.

Notation "x '__vty'" := (@ids _ _ VarInstance_vty x)
( at level 5, format "x __vty", only printing)  : subst_scope.

Notation "x '__vty'" := (var_vty x) ( at level 5, format "x __vty")  :
subst_scope.

#[global]
Instance subst_prop_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq)
             (respectful (pointwise_relation _ eq)
                (respectful (pointwise_relation _ eq) (respectful eq eq))))))
    (@subst_prop)).
Proof.
exact (fun
         f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val f_vrel
          g_vrel Eq_vrel f_crel g_crel Eq_crel s t Eq_st =>
       eq_ind s
         (fun t' =>
          subst_prop f_vty f_cty f_val f_vrel f_crel s =
          subst_prop g_vty g_cty g_val g_vrel g_crel t')
         (ext_prop f_vty f_cty f_val f_vrel f_crel g_vty g_cty g_val g_vrel
            g_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s) t Eq_st).
Qed.

#[global]
Instance subst_prop_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq)
             (respectful (pointwise_relation _ eq)
                (respectful (pointwise_relation _ eq)
                   (pointwise_relation _ eq)))))) (@subst_prop)).
Proof.
exact (fun
         f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val f_vrel
          g_vrel Eq_vrel f_crel g_crel Eq_crel s =>
       ext_prop f_vty f_cty f_val f_vrel f_crel g_vty g_cty g_val g_vrel
         g_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s).
Qed.

#[global]
Instance subst_crel_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq)
             (respectful (pointwise_relation _ eq)
                (respectful (pointwise_relation _ eq) (respectful eq eq))))))
    (@subst_crel)).
Proof.
exact (fun
         f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val f_vrel
          g_vrel Eq_vrel f_crel g_crel Eq_crel s t Eq_st =>
       eq_ind s
         (fun t' =>
          subst_crel f_vty f_cty f_val f_vrel f_crel s =
          subst_crel g_vty g_cty g_val g_vrel g_crel t')
         (ext_crel f_vty f_cty f_val f_vrel f_crel g_vty g_cty g_val g_vrel
            g_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s) t Eq_st).
Qed.

#[global]
Instance subst_crel_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq)
             (respectful (pointwise_relation _ eq)
                (respectful (pointwise_relation _ eq)
                   (pointwise_relation _ eq)))))) (@subst_crel)).
Proof.
exact (fun
         f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val f_vrel
          g_vrel Eq_vrel f_crel g_crel Eq_crel s =>
       ext_crel f_vty f_cty f_val f_vrel f_crel g_vty g_cty g_val g_vrel
         g_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s).
Qed.

#[global]
Instance subst_vrel_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq)
             (respectful (pointwise_relation _ eq)
                (respectful (pointwise_relation _ eq) (respectful eq eq))))))
    (@subst_vrel)).
Proof.
exact (fun
         f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val f_vrel
          g_vrel Eq_vrel f_crel g_crel Eq_crel s t Eq_st =>
       eq_ind s
         (fun t' =>
          subst_vrel f_vty f_cty f_val f_vrel f_crel s =
          subst_vrel g_vty g_cty g_val g_vrel g_crel t')
         (ext_vrel f_vty f_cty f_val f_vrel f_crel g_vty g_cty g_val g_vrel
            g_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s) t Eq_st).
Qed.

#[global]
Instance subst_vrel_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq)
             (respectful (pointwise_relation _ eq)
                (respectful (pointwise_relation _ eq)
                   (pointwise_relation _ eq)))))) (@subst_vrel)).
Proof.
exact (fun
         f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val f_vrel
          g_vrel Eq_vrel f_crel g_crel Eq_crel s =>
       ext_vrel f_vty f_cty f_val f_vrel f_crel g_vty g_cty g_val g_vrel
         g_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s).
Qed.

#[global]
Instance ren_prop_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq)
             (respectful (pointwise_relation _ eq)
                (respectful (pointwise_relation _ eq) (respectful eq eq))))))
    (@ren_prop)).
Proof.
exact (fun
         f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val f_vrel
          g_vrel Eq_vrel f_crel g_crel Eq_crel s t Eq_st =>
       eq_ind s
         (fun t' =>
          ren_prop f_vty f_cty f_val f_vrel f_crel s =
          ren_prop g_vty g_cty g_val g_vrel g_crel t')
         (extRen_prop f_vty f_cty f_val f_vrel f_crel g_vty g_cty g_val
            g_vrel g_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s) t Eq_st).
Qed.

#[global]
Instance ren_prop_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq)
             (respectful (pointwise_relation _ eq)
                (respectful (pointwise_relation _ eq)
                   (pointwise_relation _ eq)))))) (@ren_prop)).
Proof.
exact (fun
         f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val f_vrel
          g_vrel Eq_vrel f_crel g_crel Eq_crel s =>
       extRen_prop f_vty f_cty f_val f_vrel f_crel g_vty g_cty g_val g_vrel
         g_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s).
Qed.

#[global]
Instance ren_crel_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq)
             (respectful (pointwise_relation _ eq)
                (respectful (pointwise_relation _ eq) (respectful eq eq))))))
    (@ren_crel)).
Proof.
exact (fun
         f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val f_vrel
          g_vrel Eq_vrel f_crel g_crel Eq_crel s t Eq_st =>
       eq_ind s
         (fun t' =>
          ren_crel f_vty f_cty f_val f_vrel f_crel s =
          ren_crel g_vty g_cty g_val g_vrel g_crel t')
         (extRen_crel f_vty f_cty f_val f_vrel f_crel g_vty g_cty g_val
            g_vrel g_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s) t Eq_st).
Qed.

#[global]
Instance ren_crel_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq)
             (respectful (pointwise_relation _ eq)
                (respectful (pointwise_relation _ eq)
                   (pointwise_relation _ eq)))))) (@ren_crel)).
Proof.
exact (fun
         f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val f_vrel
          g_vrel Eq_vrel f_crel g_crel Eq_crel s =>
       extRen_crel f_vty f_cty f_val f_vrel f_crel g_vty g_cty g_val g_vrel
         g_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s).
Qed.

#[global]
Instance ren_vrel_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq)
             (respectful (pointwise_relation _ eq)
                (respectful (pointwise_relation _ eq) (respectful eq eq))))))
    (@ren_vrel)).
Proof.
exact (fun
         f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val f_vrel
          g_vrel Eq_vrel f_crel g_crel Eq_crel s t Eq_st =>
       eq_ind s
         (fun t' =>
          ren_vrel f_vty f_cty f_val f_vrel f_crel s =
          ren_vrel g_vty g_cty g_val g_vrel g_crel t')
         (extRen_vrel f_vty f_cty f_val f_vrel f_crel g_vty g_cty g_val
            g_vrel g_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s) t Eq_st).
Qed.

#[global]
Instance ren_vrel_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq)
             (respectful (pointwise_relation _ eq)
                (respectful (pointwise_relation _ eq)
                   (pointwise_relation _ eq)))))) (@ren_vrel)).
Proof.
exact (fun
         f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val f_vrel
          g_vrel Eq_vrel f_crel g_crel Eq_crel s =>
       extRen_vrel f_vty f_cty f_val f_vrel f_crel g_vty g_cty g_val g_vrel
         g_crel Eq_vty Eq_cty Eq_val Eq_vrel Eq_crel s).
Qed.

#[global]
Instance subst_comp_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (respectful eq eq))))
    (@subst_comp)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val s t Eq_st
       =>
       eq_ind s
         (fun t' =>
          subst_comp f_vty f_cty f_val s = subst_comp g_vty g_cty g_val t')
         (ext_comp f_vty f_cty f_val g_vty g_cty g_val Eq_vty Eq_cty Eq_val s)
         t Eq_st).
Qed.

#[global]
Instance subst_comp_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))))
    (@subst_comp)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val s =>
       ext_comp f_vty f_cty f_val g_vty g_cty g_val Eq_vty Eq_cty Eq_val s).
Qed.

#[global]
Instance subst_val_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (respectful eq eq))))
    (@subst_val)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val s t Eq_st
       =>
       eq_ind s
         (fun t' =>
          subst_val f_vty f_cty f_val s = subst_val g_vty g_cty g_val t')
         (ext_val f_vty f_cty f_val g_vty g_cty g_val Eq_vty Eq_cty Eq_val s)
         t Eq_st).
Qed.

#[global]
Instance subst_val_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))))
    (@subst_val)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val s =>
       ext_val f_vty f_cty f_val g_vty g_cty g_val Eq_vty Eq_cty Eq_val s).
Qed.

#[global]
Instance ren_comp_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (respectful eq eq))))
    (@ren_comp)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val s t Eq_st
       =>
       eq_ind s
         (fun t' =>
          ren_comp f_vty f_cty f_val s = ren_comp g_vty g_cty g_val t')
         (extRen_comp f_vty f_cty f_val g_vty g_cty g_val Eq_vty Eq_cty
            Eq_val s) t Eq_st).
Qed.

#[global]
Instance ren_comp_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))))
    (@ren_comp)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val s =>
       extRen_comp f_vty f_cty f_val g_vty g_cty g_val Eq_vty Eq_cty Eq_val s).
Qed.

#[global]
Instance ren_val_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (respectful eq eq))))
    (@ren_val)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val s t Eq_st
       =>
       eq_ind s
         (fun t' =>
          ren_val f_vty f_cty f_val s = ren_val g_vty g_cty g_val t')
         (extRen_val f_vty f_cty f_val g_vty g_cty g_val Eq_vty Eq_cty Eq_val
            s) t Eq_st).
Qed.

#[global]
Instance ren_val_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))))
    (@ren_val)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_val g_val Eq_val s =>
       extRen_val f_vty f_cty f_val g_vty g_cty g_val Eq_vty Eq_cty Eq_val s).
Qed.

#[global]
Instance subst_cty_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@subst_cty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s t Eq_st =>
       eq_ind s
         (fun t' => subst_cty f_vty f_cty s = subst_cty g_vty g_cty t')
         (ext_cty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s) t Eq_st).
Qed.

#[global]
Instance subst_cty_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@subst_cty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s =>
       ext_cty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s).
Qed.

#[global]
Instance subst_vty_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@subst_vty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s t Eq_st =>
       eq_ind s
         (fun t' => subst_vty f_vty f_cty s = subst_vty g_vty g_cty t')
         (ext_vty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s) t Eq_st).
Qed.

#[global]
Instance subst_vty_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@subst_vty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s =>
       ext_vty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s).
Qed.

#[global]
Instance ren_cty_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq))) (@ren_cty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s t Eq_st =>
       eq_ind s (fun t' => ren_cty f_vty f_cty s = ren_cty g_vty g_cty t')
         (extRen_cty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s) t Eq_st).
Qed.

#[global]
Instance ren_cty_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@ren_cty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s =>
       extRen_cty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s).
Qed.

#[global]
Instance ren_vty_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq))) (@ren_vty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s t Eq_st =>
       eq_ind s (fun t' => ren_vty f_vty f_cty s = ren_vty g_vty g_cty t')
         (extRen_vty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s) t Eq_st).
Qed.

#[global]
Instance ren_vty_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@ren_vty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s =>
       extRen_vty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s).
Qed.

Ltac auto_unfold := repeat
                     unfold VarInstance_vty, Var, ids, VarInstance_cty, Var,
                      ids, Ren_vty, Ren2, ren2, Ren_cty, Ren2, ren2,
                      Up_vty_vty, Up_vty, up_vty, Up_vty_cty, Up_cty, up_cty,
                      Up_cty_vty, Up_vty, up_vty, Up_cty_cty, Up_cty, up_cty,
                      Subst_vty, Subst2, subst2, Subst_cty, Subst2, subst2,
                      VarInstance_val, Var, ids, Ren_val, Ren3, ren3,
                      Ren_comp, Ren3, ren3, Up_vty_val, Up_val, up_val,
                      Up_cty_val, Up_val, up_val, Up_val_vty, Up_vty, up_vty,
                      Up_val_cty, Up_cty, up_cty, Up_val_val, Up_val, up_val,
                      Subst_val, Subst3, subst3, Subst_comp, Subst3, subst3,
                      VarInstance_vrel, Var, ids, VarInstance_crel, Var, ids,
                      Ren_vrel, Ren5, ren5, Ren_crel, Ren5, ren5, Ren_prop,
                      Ren5, ren5, Up_vty_vrel, Up_vrel, up_vrel, Up_vty_crel,
                      Up_crel, up_crel, Up_cty_vrel, Up_vrel, up_vrel,
                      Up_cty_crel, Up_crel, up_crel, Up_val_vrel, Up_vrel,
                      up_vrel, Up_val_crel, Up_crel, up_crel, Up_vrel_vty,
                      Up_vty, up_vty, Up_vrel_cty, Up_cty, up_cty,
                      Up_vrel_val, Up_val, up_val, Up_vrel_vrel, Up_vrel,
                      up_vrel, Up_vrel_crel, Up_crel, up_crel, Up_crel_vty,
                      Up_vty, up_vty, Up_crel_cty, Up_cty, up_cty,
                      Up_crel_val, Up_val, up_val, Up_crel_vrel, Up_vrel,
                      up_vrel, Up_crel_crel, Up_crel, up_crel, Subst_vrel,
                      Subst5, subst5, Subst_crel, Subst5, subst5, Subst_prop,
                      Subst5, subst5.

Tactic Notation "auto_unfold" "in" "*" := repeat
                                           unfold VarInstance_vty, Var, ids,
                                            VarInstance_cty, Var, ids,
                                            Ren_vty, Ren2, ren2, Ren_cty,
                                            Ren2, ren2, Up_vty_vty, Up_vty,
                                            up_vty, Up_vty_cty, Up_cty,
                                            up_cty, Up_cty_vty, Up_vty,
                                            up_vty, Up_cty_cty, Up_cty,
                                            up_cty, Subst_vty, Subst2,
                                            subst2, Subst_cty, Subst2,
                                            subst2, VarInstance_val, Var,
                                            ids, Ren_val, Ren3, ren3,
                                            Ren_comp, Ren3, ren3, Up_vty_val,
                                            Up_val, up_val, Up_cty_val,
                                            Up_val, up_val, Up_val_vty,
                                            Up_vty, up_vty, Up_val_cty,
                                            Up_cty, up_cty, Up_val_val,
                                            Up_val, up_val, Subst_val,
                                            Subst3, subst3, Subst_comp,
                                            Subst3, subst3, VarInstance_vrel,
                                            Var, ids, VarInstance_crel, Var,
                                            ids, Ren_vrel, Ren5, ren5,
                                            Ren_crel, Ren5, ren5, Ren_prop,
                                            Ren5, ren5, Up_vty_vrel, Up_vrel,
                                            up_vrel, Up_vty_crel, Up_crel,
                                            up_crel, Up_cty_vrel, Up_vrel,
                                            up_vrel, Up_cty_crel, Up_crel,
                                            up_crel, Up_val_vrel, Up_vrel,
                                            up_vrel, Up_val_crel, Up_crel,
                                            up_crel, Up_vrel_vty, Up_vty,
                                            up_vty, Up_vrel_cty, Up_cty,
                                            up_cty, Up_vrel_val, Up_val,
                                            up_val, Up_vrel_vrel, Up_vrel,
                                            up_vrel, Up_vrel_crel, Up_crel,
                                            up_crel, Up_crel_vty, Up_vty,
                                            up_vty, Up_crel_cty, Up_cty,
                                            up_cty, Up_crel_val, Up_val,
                                            up_val, Up_crel_vrel, Up_vrel,
                                            up_vrel, Up_crel_crel, Up_crel,
                                            up_crel, Subst_vrel, Subst5,
                                            subst5, Subst_crel, Subst5,
                                            subst5, Subst_prop, Subst5,
                                            subst5 in *.

Ltac asimpl' := repeat (first
                 [ progress setoid_rewrite substSubst_prop_pointwise
                 | progress setoid_rewrite substSubst_prop
                 | progress setoid_rewrite substSubst_crel_pointwise
                 | progress setoid_rewrite substSubst_crel
                 | progress setoid_rewrite substSubst_vrel_pointwise
                 | progress setoid_rewrite substSubst_vrel
                 | progress setoid_rewrite substRen_prop_pointwise
                 | progress setoid_rewrite substRen_prop
                 | progress setoid_rewrite substRen_crel_pointwise
                 | progress setoid_rewrite substRen_crel
                 | progress setoid_rewrite substRen_vrel_pointwise
                 | progress setoid_rewrite substRen_vrel
                 | progress setoid_rewrite renSubst_prop_pointwise
                 | progress setoid_rewrite renSubst_prop
                 | progress setoid_rewrite renSubst_crel_pointwise
                 | progress setoid_rewrite renSubst_crel
                 | progress setoid_rewrite renSubst_vrel_pointwise
                 | progress setoid_rewrite renSubst_vrel
                 | progress setoid_rewrite renRen'_prop_pointwise
                 | progress setoid_rewrite renRen_prop
                 | progress setoid_rewrite renRen'_crel_pointwise
                 | progress setoid_rewrite renRen_crel
                 | progress setoid_rewrite renRen'_vrel_pointwise
                 | progress setoid_rewrite renRen_vrel
                 | progress setoid_rewrite substSubst_comp_pointwise
                 | progress setoid_rewrite substSubst_comp
                 | progress setoid_rewrite substSubst_val_pointwise
                 | progress setoid_rewrite substSubst_val
                 | progress setoid_rewrite substRen_comp_pointwise
                 | progress setoid_rewrite substRen_comp
                 | progress setoid_rewrite substRen_val_pointwise
                 | progress setoid_rewrite substRen_val
                 | progress setoid_rewrite renSubst_comp_pointwise
                 | progress setoid_rewrite renSubst_comp
                 | progress setoid_rewrite renSubst_val_pointwise
                 | progress setoid_rewrite renSubst_val
                 | progress setoid_rewrite renRen'_comp_pointwise
                 | progress setoid_rewrite renRen_comp
                 | progress setoid_rewrite renRen'_val_pointwise
                 | progress setoid_rewrite renRen_val
                 | progress setoid_rewrite substSubst_cty_pointwise
                 | progress setoid_rewrite substSubst_cty
                 | progress setoid_rewrite substSubst_vty_pointwise
                 | progress setoid_rewrite substSubst_vty
                 | progress setoid_rewrite substRen_cty_pointwise
                 | progress setoid_rewrite substRen_cty
                 | progress setoid_rewrite substRen_vty_pointwise
                 | progress setoid_rewrite substRen_vty
                 | progress setoid_rewrite renSubst_cty_pointwise
                 | progress setoid_rewrite renSubst_cty
                 | progress setoid_rewrite renSubst_vty_pointwise
                 | progress setoid_rewrite renSubst_vty
                 | progress setoid_rewrite renRen'_cty_pointwise
                 | progress setoid_rewrite renRen_cty
                 | progress setoid_rewrite renRen'_vty_pointwise
                 | progress setoid_rewrite renRen_vty
                 | progress setoid_rewrite varLRen'_crel_pointwise
                 | progress setoid_rewrite varLRen'_crel
                 | progress setoid_rewrite varLRen'_vrel_pointwise
                 | progress setoid_rewrite varLRen'_vrel
                 | progress setoid_rewrite varL'_crel_pointwise
                 | progress setoid_rewrite varL'_crel
                 | progress setoid_rewrite varL'_vrel_pointwise
                 | progress setoid_rewrite varL'_vrel
                 | progress setoid_rewrite rinstId'_prop_pointwise
                 | progress setoid_rewrite rinstId'_prop
                 | progress setoid_rewrite rinstId'_crel_pointwise
                 | progress setoid_rewrite rinstId'_crel
                 | progress setoid_rewrite rinstId'_vrel_pointwise
                 | progress setoid_rewrite rinstId'_vrel
                 | progress setoid_rewrite instId'_prop_pointwise
                 | progress setoid_rewrite instId'_prop
                 | progress setoid_rewrite instId'_crel_pointwise
                 | progress setoid_rewrite instId'_crel
                 | progress setoid_rewrite instId'_vrel_pointwise
                 | progress setoid_rewrite instId'_vrel
                 | progress setoid_rewrite varLRen'_val_pointwise
                 | progress setoid_rewrite varLRen'_val
                 | progress setoid_rewrite varL'_val_pointwise
                 | progress setoid_rewrite varL'_val
                 | progress setoid_rewrite rinstId'_comp_pointwise
                 | progress setoid_rewrite rinstId'_comp
                 | progress setoid_rewrite rinstId'_val_pointwise
                 | progress setoid_rewrite rinstId'_val
                 | progress setoid_rewrite instId'_comp_pointwise
                 | progress setoid_rewrite instId'_comp
                 | progress setoid_rewrite instId'_val_pointwise
                 | progress setoid_rewrite instId'_val
                 | progress setoid_rewrite varLRen'_cty_pointwise
                 | progress setoid_rewrite varLRen'_cty
                 | progress setoid_rewrite varLRen'_vty_pointwise
                 | progress setoid_rewrite varLRen'_vty
                 | progress setoid_rewrite varL'_cty_pointwise
                 | progress setoid_rewrite varL'_cty
                 | progress setoid_rewrite varL'_vty_pointwise
                 | progress setoid_rewrite varL'_vty
                 | progress setoid_rewrite rinstId'_cty_pointwise
                 | progress setoid_rewrite rinstId'_cty
                 | progress setoid_rewrite rinstId'_vty_pointwise
                 | progress setoid_rewrite rinstId'_vty
                 | progress setoid_rewrite instId'_cty_pointwise
                 | progress setoid_rewrite instId'_cty
                 | progress setoid_rewrite instId'_vty_pointwise
                 | progress setoid_rewrite instId'_vty
                 | progress
                    unfold up_crel_crel, up_crel_vrel, up_crel_val,
                     up_crel_cty, up_crel_vty, up_vrel_crel, up_vrel_vrel,
                     up_vrel_val, up_vrel_cty, up_vrel_vty, up_val_crel,
                     up_val_vrel, up_cty_crel, up_cty_vrel, up_vty_crel,
                     up_vty_vrel, upRen_crel_crel, upRen_crel_vrel,
                     upRen_crel_val, upRen_crel_cty, upRen_crel_vty,
                     upRen_vrel_crel, upRen_vrel_vrel, upRen_vrel_val,
                     upRen_vrel_cty, upRen_vrel_vty, upRen_val_crel,
                     upRen_val_vrel, upRen_cty_crel, upRen_cty_vrel,
                     upRen_vty_crel, upRen_vty_vrel, up_val_val, up_val_cty,
                     up_val_vty, up_cty_val, up_vty_val, upRen_val_val,
                     upRen_val_cty, upRen_val_vty, upRen_cty_val,
                     upRen_vty_val, up_cty_cty, up_cty_vty, up_vty_cty,
                     up_vty_vty, upRen_cty_cty, upRen_cty_vty, upRen_vty_cty,
                     upRen_vty_vty, up_ren
                 | progress
                    cbn[subst_prop subst_crel subst_vrel ren_prop ren_crel
                       ren_vrel subst_comp subst_val ren_comp ren_val
                       subst_cty subst_vty ren_cty ren_vty]
                 | progress fsimpl ]).

Ltac asimpl := check_no_evars;
                repeat
                 unfold VarInstance_vty, Var, ids, VarInstance_cty, Var, ids,
                  Ren_vty, Ren2, ren2, Ren_cty, Ren2, ren2, Up_vty_vty,
                  Up_vty, up_vty, Up_vty_cty, Up_cty, up_cty, Up_cty_vty,
                  Up_vty, up_vty, Up_cty_cty, Up_cty, up_cty, Subst_vty,
                  Subst2, subst2, Subst_cty, Subst2, subst2, VarInstance_val,
                  Var, ids, Ren_val, Ren3, ren3, Ren_comp, Ren3, ren3,
                  Up_vty_val, Up_val, up_val, Up_cty_val, Up_val, up_val,
                  Up_val_vty, Up_vty, up_vty, Up_val_cty, Up_cty, up_cty,
                  Up_val_val, Up_val, up_val, Subst_val, Subst3, subst3,
                  Subst_comp, Subst3, subst3, VarInstance_vrel, Var, ids,
                  VarInstance_crel, Var, ids, Ren_vrel, Ren5, ren5, Ren_crel,
                  Ren5, ren5, Ren_prop, Ren5, ren5, Up_vty_vrel, Up_vrel,
                  up_vrel, Up_vty_crel, Up_crel, up_crel, Up_cty_vrel,
                  Up_vrel, up_vrel, Up_cty_crel, Up_crel, up_crel,
                  Up_val_vrel, Up_vrel, up_vrel, Up_val_crel, Up_crel,
                  up_crel, Up_vrel_vty, Up_vty, up_vty, Up_vrel_cty, Up_cty,
                  up_cty, Up_vrel_val, Up_val, up_val, Up_vrel_vrel, Up_vrel,
                  up_vrel, Up_vrel_crel, Up_crel, up_crel, Up_crel_vty,
                  Up_vty, up_vty, Up_crel_cty, Up_cty, up_cty, Up_crel_val,
                  Up_val, up_val, Up_crel_vrel, Up_vrel, up_vrel,
                  Up_crel_crel, Up_crel, up_crel, Subst_vrel, Subst5, subst5,
                  Subst_crel, Subst5, subst5, Subst_prop, Subst5, subst5 
                  in *; asimpl'; minimize.

Tactic Notation "asimpl" "in" hyp(J) := revert J; asimpl; intros J.

Tactic Notation "auto_case" := auto_case ltac:(asimpl; cbn; eauto).

Ltac substify := auto_unfold; try setoid_rewrite rinstInst'_prop_pointwise;
                  try setoid_rewrite rinstInst'_prop;
                  try setoid_rewrite rinstInst'_crel_pointwise;
                  try setoid_rewrite rinstInst'_crel;
                  try setoid_rewrite rinstInst'_vrel_pointwise;
                  try setoid_rewrite rinstInst'_vrel;
                  try setoid_rewrite rinstInst'_comp_pointwise;
                  try setoid_rewrite rinstInst'_comp;
                  try setoid_rewrite rinstInst'_val_pointwise;
                  try setoid_rewrite rinstInst'_val;
                  try setoid_rewrite rinstInst'_cty_pointwise;
                  try setoid_rewrite rinstInst'_cty;
                  try setoid_rewrite rinstInst'_vty_pointwise;
                  try setoid_rewrite rinstInst'_vty.

Ltac renamify := auto_unfold;
                  try setoid_rewrite_left rinstInst'_prop_pointwise;
                  try setoid_rewrite_left rinstInst'_prop;
                  try setoid_rewrite_left rinstInst'_crel_pointwise;
                  try setoid_rewrite_left rinstInst'_crel;
                  try setoid_rewrite_left rinstInst'_vrel_pointwise;
                  try setoid_rewrite_left rinstInst'_vrel;
                  try setoid_rewrite_left rinstInst'_comp_pointwise;
                  try setoid_rewrite_left rinstInst'_comp;
                  try setoid_rewrite_left rinstInst'_val_pointwise;
                  try setoid_rewrite_left rinstInst'_val;
                  try setoid_rewrite_left rinstInst'_cty_pointwise;
                  try setoid_rewrite_left rinstInst'_cty;
                  try setoid_rewrite_left rinstInst'_vty_pointwise;
                  try setoid_rewrite_left rinstInst'_vty.

End Core.

Module Extra.

Import Core.

#[global] Hint Opaque subst_prop: rewrite.

#[global] Hint Opaque subst_crel: rewrite.

#[global] Hint Opaque subst_vrel: rewrite.

#[global] Hint Opaque ren_prop: rewrite.

#[global] Hint Opaque ren_crel: rewrite.

#[global] Hint Opaque ren_vrel: rewrite.

#[global] Hint Opaque subst_comp: rewrite.

#[global] Hint Opaque subst_val: rewrite.

#[global] Hint Opaque ren_comp: rewrite.

#[global] Hint Opaque ren_val: rewrite.

#[global] Hint Opaque subst_cty: rewrite.

#[global] Hint Opaque subst_vty: rewrite.

#[global] Hint Opaque ren_cty: rewrite.

#[global] Hint Opaque ren_vty: rewrite.

End Extra.

Module interface.

Export Core.

Export Extra.

End interface.

Export interface.

