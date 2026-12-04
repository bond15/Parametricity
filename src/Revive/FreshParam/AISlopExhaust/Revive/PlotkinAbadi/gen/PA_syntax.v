Require Import Revive.gen.core Revive.gen.unscoped.

Require Import Setoid Morphisms Relation_Definitions.


Module Core.

Inductive ty : Type :=
  | var_ty : nat -> ty
  | TBool : ty
  | TArr : ty -> ty -> ty
  | TAll : ty -> ty.

Lemma congr_TBool : TBool = TBool.
Proof.
exact (eq_refl).
Qed.

Lemma congr_TArr {s0 : ty} {s1 : ty} {t0 : ty} {t1 : ty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TArr s0 s1 = TArr t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TArr x s1) H0))
         (ap (fun x => TArr t0 x) H1)).
Qed.

Lemma congr_TAll {s0 : ty} {t0 : ty} (H0 : s0 = t0) : TAll s0 = TAll t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TAll x) H0)).
Qed.

Lemma upRen_ty_ty (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_ty (xi_ty : nat -> nat) (s : ty) {struct s} : ty :=
  match s with
  | var_ty s0 => var_ty (xi_ty s0)
  | TBool => TBool
  | TArr s0 s1 => TArr (ren_ty xi_ty s0) (ren_ty xi_ty s1)
  | TAll s0 => TAll (ren_ty (upRen_ty_ty xi_ty) s0)
  end.

Lemma up_ty_ty (sigma : nat -> ty) : nat -> ty.
Proof.
exact (scons (var_ty var_zero) (funcomp (ren_ty shift) sigma)).
Defined.

Fixpoint subst_ty (sigma_ty : nat -> ty) (s : ty) {struct s} : ty :=
  match s with
  | var_ty s0 => sigma_ty s0
  | TBool => TBool
  | TArr s0 s1 => TArr (subst_ty sigma_ty s0) (subst_ty sigma_ty s1)
  | TAll s0 => TAll (subst_ty (up_ty_ty sigma_ty) s0)
  end.

Lemma upId_ty_ty (sigma : nat -> ty) (Eq : forall x, sigma x = var_ty x) :
  forall x, up_ty_ty sigma x = var_ty x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_ty shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_ty (sigma_ty : nat -> ty)
(Eq_ty : forall x, sigma_ty x = var_ty x) (s : ty) {struct s} :
subst_ty sigma_ty s = s :=
  match s with
  | var_ty s0 => Eq_ty s0
  | TBool => congr_TBool
  | TArr s0 s1 =>
      congr_TArr (idSubst_ty sigma_ty Eq_ty s0)
        (idSubst_ty sigma_ty Eq_ty s1)
  | TAll s0 =>
      congr_TAll (idSubst_ty (up_ty_ty sigma_ty) (upId_ty_ty _ Eq_ty) s0)
  end.

Lemma upExtRen_ty_ty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_ty_ty xi x = upRen_ty_ty zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_ty (xi_ty : nat -> nat) (zeta_ty : nat -> nat)
(Eq_ty : forall x, xi_ty x = zeta_ty x) (s : ty) {struct s} :
ren_ty xi_ty s = ren_ty zeta_ty s :=
  match s with
  | var_ty s0 => ap (var_ty) (Eq_ty s0)
  | TBool => congr_TBool
  | TArr s0 s1 =>
      congr_TArr (extRen_ty xi_ty zeta_ty Eq_ty s0)
        (extRen_ty xi_ty zeta_ty Eq_ty s1)
  | TAll s0 =>
      congr_TAll
        (extRen_ty (upRen_ty_ty xi_ty) (upRen_ty_ty zeta_ty)
           (upExtRen_ty_ty _ _ Eq_ty) s0)
  end.

Lemma upExt_ty_ty (sigma : nat -> ty) (tau : nat -> ty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_ty_ty sigma x = up_ty_ty tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_ty shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_ty (sigma_ty : nat -> ty) (tau_ty : nat -> ty)
(Eq_ty : forall x, sigma_ty x = tau_ty x) (s : ty) {struct s} :
subst_ty sigma_ty s = subst_ty tau_ty s :=
  match s with
  | var_ty s0 => Eq_ty s0
  | TBool => congr_TBool
  | TArr s0 s1 =>
      congr_TArr (ext_ty sigma_ty tau_ty Eq_ty s0)
        (ext_ty sigma_ty tau_ty Eq_ty s1)
  | TAll s0 =>
      congr_TAll
        (ext_ty (up_ty_ty sigma_ty) (up_ty_ty tau_ty) (upExt_ty_ty _ _ Eq_ty)
           s0)
  end.

Lemma up_ren_ren_ty_ty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x, funcomp (upRen_ty_ty zeta) (upRen_ty_ty xi) x = upRen_ty_ty rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_ty (xi_ty : nat -> nat) (zeta_ty : nat -> nat)
(rho_ty : nat -> nat) (Eq_ty : forall x, funcomp zeta_ty xi_ty x = rho_ty x)
(s : ty) {struct s} : ren_ty zeta_ty (ren_ty xi_ty s) = ren_ty rho_ty s :=
  match s with
  | var_ty s0 => ap (var_ty) (Eq_ty s0)
  | TBool => congr_TBool
  | TArr s0 s1 =>
      congr_TArr (compRenRen_ty xi_ty zeta_ty rho_ty Eq_ty s0)
        (compRenRen_ty xi_ty zeta_ty rho_ty Eq_ty s1)
  | TAll s0 =>
      congr_TAll
        (compRenRen_ty (upRen_ty_ty xi_ty) (upRen_ty_ty zeta_ty)
           (upRen_ty_ty rho_ty) (up_ren_ren _ _ _ Eq_ty) s0)
  end.

Lemma up_ren_subst_ty_ty (xi : nat -> nat) (tau : nat -> ty)
  (theta : nat -> ty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_ty_ty tau) (upRen_ty_ty xi) x = up_ty_ty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_ty shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_ty (xi_ty : nat -> nat) (tau_ty : nat -> ty)
(theta_ty : nat -> ty)
(Eq_ty : forall x, funcomp tau_ty xi_ty x = theta_ty x) (s : ty) {struct s} :
subst_ty tau_ty (ren_ty xi_ty s) = subst_ty theta_ty s :=
  match s with
  | var_ty s0 => Eq_ty s0
  | TBool => congr_TBool
  | TArr s0 s1 =>
      congr_TArr (compRenSubst_ty xi_ty tau_ty theta_ty Eq_ty s0)
        (compRenSubst_ty xi_ty tau_ty theta_ty Eq_ty s1)
  | TAll s0 =>
      congr_TAll
        (compRenSubst_ty (upRen_ty_ty xi_ty) (up_ty_ty tau_ty)
           (up_ty_ty theta_ty) (up_ren_subst_ty_ty _ _ _ Eq_ty) s0)
  end.

Lemma up_subst_ren_ty_ty (sigma : nat -> ty) (zeta_ty : nat -> nat)
  (theta : nat -> ty)
  (Eq : forall x, funcomp (ren_ty zeta_ty) sigma x = theta x) :
  forall x,
  funcomp (ren_ty (upRen_ty_ty zeta_ty)) (up_ty_ty sigma) x =
  up_ty_ty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_ty shift (upRen_ty_ty zeta_ty)
                (funcomp shift zeta_ty) (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_ty zeta_ty shift (funcomp shift zeta_ty)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_ty shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_ty (sigma_ty : nat -> ty) (zeta_ty : nat -> nat)
(theta_ty : nat -> ty)
(Eq_ty : forall x, funcomp (ren_ty zeta_ty) sigma_ty x = theta_ty x) 
(s : ty) {struct s} :
ren_ty zeta_ty (subst_ty sigma_ty s) = subst_ty theta_ty s :=
  match s with
  | var_ty s0 => Eq_ty s0
  | TBool => congr_TBool
  | TArr s0 s1 =>
      congr_TArr (compSubstRen_ty sigma_ty zeta_ty theta_ty Eq_ty s0)
        (compSubstRen_ty sigma_ty zeta_ty theta_ty Eq_ty s1)
  | TAll s0 =>
      congr_TAll
        (compSubstRen_ty (up_ty_ty sigma_ty) (upRen_ty_ty zeta_ty)
           (up_ty_ty theta_ty) (up_subst_ren_ty_ty _ _ _ Eq_ty) s0)
  end.

Lemma up_subst_subst_ty_ty (sigma : nat -> ty) (tau_ty : nat -> ty)
  (theta : nat -> ty)
  (Eq : forall x, funcomp (subst_ty tau_ty) sigma x = theta x) :
  forall x,
  funcomp (subst_ty (up_ty_ty tau_ty)) (up_ty_ty sigma) x = up_ty_ty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_ty shift (up_ty_ty tau_ty)
                (funcomp (up_ty_ty tau_ty) shift) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_ty tau_ty shift
                      (funcomp (ren_ty shift) tau_ty) (fun x => eq_refl)
                      (sigma n'))) (ap (ren_ty shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_ty (sigma_ty : nat -> ty) (tau_ty : nat -> ty)
(theta_ty : nat -> ty)
(Eq_ty : forall x, funcomp (subst_ty tau_ty) sigma_ty x = theta_ty x)
(s : ty) {struct s} :
subst_ty tau_ty (subst_ty sigma_ty s) = subst_ty theta_ty s :=
  match s with
  | var_ty s0 => Eq_ty s0
  | TBool => congr_TBool
  | TArr s0 s1 =>
      congr_TArr (compSubstSubst_ty sigma_ty tau_ty theta_ty Eq_ty s0)
        (compSubstSubst_ty sigma_ty tau_ty theta_ty Eq_ty s1)
  | TAll s0 =>
      congr_TAll
        (compSubstSubst_ty (up_ty_ty sigma_ty) (up_ty_ty tau_ty)
           (up_ty_ty theta_ty) (up_subst_subst_ty_ty _ _ _ Eq_ty) s0)
  end.

Lemma renRen_ty (xi_ty : nat -> nat) (zeta_ty : nat -> nat) (s : ty) :
  ren_ty zeta_ty (ren_ty xi_ty s) = ren_ty (funcomp zeta_ty xi_ty) s.
Proof.
exact (compRenRen_ty xi_ty zeta_ty _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_ty_pointwise (xi_ty : nat -> nat) (zeta_ty : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_ty zeta_ty) (ren_ty xi_ty))
    (ren_ty (funcomp zeta_ty xi_ty)).
Proof.
exact (fun s => compRenRen_ty xi_ty zeta_ty _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_ty (xi_ty : nat -> nat) (tau_ty : nat -> ty) (s : ty) :
  subst_ty tau_ty (ren_ty xi_ty s) = subst_ty (funcomp tau_ty xi_ty) s.
Proof.
exact (compRenSubst_ty xi_ty tau_ty _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_ty_pointwise (xi_ty : nat -> nat) (tau_ty : nat -> ty) :
  pointwise_relation _ eq (funcomp (subst_ty tau_ty) (ren_ty xi_ty))
    (subst_ty (funcomp tau_ty xi_ty)).
Proof.
exact (fun s => compRenSubst_ty xi_ty tau_ty _ (fun n => eq_refl) s).
Qed.

Lemma substRen_ty (sigma_ty : nat -> ty) (zeta_ty : nat -> nat) (s : ty) :
  ren_ty zeta_ty (subst_ty sigma_ty s) =
  subst_ty (funcomp (ren_ty zeta_ty) sigma_ty) s.
Proof.
exact (compSubstRen_ty sigma_ty zeta_ty _ (fun n => eq_refl) s).
Qed.

Lemma substRen_ty_pointwise (sigma_ty : nat -> ty) (zeta_ty : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_ty zeta_ty) (subst_ty sigma_ty))
    (subst_ty (funcomp (ren_ty zeta_ty) sigma_ty)).
Proof.
exact (fun s => compSubstRen_ty sigma_ty zeta_ty _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_ty (sigma_ty : nat -> ty) (tau_ty : nat -> ty) (s : ty) :
  subst_ty tau_ty (subst_ty sigma_ty s) =
  subst_ty (funcomp (subst_ty tau_ty) sigma_ty) s.
Proof.
exact (compSubstSubst_ty sigma_ty tau_ty _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_ty_pointwise (sigma_ty : nat -> ty) (tau_ty : nat -> ty) :
  pointwise_relation _ eq (funcomp (subst_ty tau_ty) (subst_ty sigma_ty))
    (subst_ty (funcomp (subst_ty tau_ty) sigma_ty)).
Proof.
exact (fun s => compSubstSubst_ty sigma_ty tau_ty _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_ty_ty (xi : nat -> nat) (sigma : nat -> ty)
  (Eq : forall x, funcomp (var_ty) xi x = sigma x) :
  forall x, funcomp (var_ty) (upRen_ty_ty xi) x = up_ty_ty sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_ty shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_ty (xi_ty : nat -> nat) (sigma_ty : nat -> ty)
(Eq_ty : forall x, funcomp (var_ty) xi_ty x = sigma_ty x) (s : ty) {struct s}
   : ren_ty xi_ty s = subst_ty sigma_ty s :=
  match s with
  | var_ty s0 => Eq_ty s0
  | TBool => congr_TBool
  | TArr s0 s1 =>
      congr_TArr (rinst_inst_ty xi_ty sigma_ty Eq_ty s0)
        (rinst_inst_ty xi_ty sigma_ty Eq_ty s1)
  | TAll s0 =>
      congr_TAll
        (rinst_inst_ty (upRen_ty_ty xi_ty) (up_ty_ty sigma_ty)
           (rinstInst_up_ty_ty _ _ Eq_ty) s0)
  end.

Lemma rinstInst'_ty (xi_ty : nat -> nat) (s : ty) :
  ren_ty xi_ty s = subst_ty (funcomp (var_ty) xi_ty) s.
Proof.
exact (rinst_inst_ty xi_ty _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_ty_pointwise (xi_ty : nat -> nat) :
  pointwise_relation _ eq (ren_ty xi_ty) (subst_ty (funcomp (var_ty) xi_ty)).
Proof.
exact (fun s => rinst_inst_ty xi_ty _ (fun n => eq_refl) s).
Qed.

Lemma instId'_ty (s : ty) : subst_ty (var_ty) s = s.
Proof.
exact (idSubst_ty (var_ty) (fun n => eq_refl) s).
Qed.

Lemma instId'_ty_pointwise : pointwise_relation _ eq (subst_ty (var_ty)) id.
Proof.
exact (fun s => idSubst_ty (var_ty) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_ty (s : ty) : ren_ty id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_ty s) (rinstInst'_ty id s)).
Qed.

Lemma rinstId'_ty_pointwise : pointwise_relation _ eq (@ren_ty id) id.
Proof.
exact (fun s => eq_ind_r (fun t => t = s) (instId'_ty s) (rinstInst'_ty id s)).
Qed.

Lemma varL'_ty (sigma_ty : nat -> ty) (x : nat) :
  subst_ty sigma_ty (var_ty x) = sigma_ty x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_ty_pointwise (sigma_ty : nat -> ty) :
  pointwise_relation _ eq (funcomp (subst_ty sigma_ty) (var_ty)) sigma_ty.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_ty (xi_ty : nat -> nat) (x : nat) :
  ren_ty xi_ty (var_ty x) = var_ty (xi_ty x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_ty_pointwise (xi_ty : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_ty xi_ty) (var_ty))
    (funcomp (var_ty) xi_ty).
Proof.
exact (fun x => eq_refl).
Qed.

Inductive tm : Type :=
  | var_tm : nat -> tm
  | Lam : ty -> tm -> tm
  | App : tm -> tm -> tm
  | TLam : tm -> tm
  | TApp : tm -> ty -> tm
  | Tru : tm
  | Fls : tm
  | If : tm -> tm -> tm -> tm.

Lemma congr_Lam {s0 : ty} {s1 : tm} {t0 : ty} {t1 : tm} (H0 : s0 = t0)
  (H1 : s1 = t1) : Lam s0 s1 = Lam t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => Lam x s1) H0))
         (ap (fun x => Lam t0 x) H1)).
Qed.

Lemma congr_App {s0 : tm} {s1 : tm} {t0 : tm} {t1 : tm} (H0 : s0 = t0)
  (H1 : s1 = t1) : App s0 s1 = App t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => App x s1) H0))
         (ap (fun x => App t0 x) H1)).
Qed.

Lemma congr_TLam {s0 : tm} {t0 : tm} (H0 : s0 = t0) : TLam s0 = TLam t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TLam x) H0)).
Qed.

Lemma congr_TApp {s0 : tm} {s1 : ty} {t0 : tm} {t1 : ty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TApp s0 s1 = TApp t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TApp x s1) H0))
         (ap (fun x => TApp t0 x) H1)).
Qed.

Lemma congr_Tru : Tru = Tru.
Proof.
exact (eq_refl).
Qed.

Lemma congr_Fls : Fls = Fls.
Proof.
exact (eq_refl).
Qed.

Lemma congr_If {s0 : tm} {s1 : tm} {s2 : tm} {t0 : tm} {t1 : tm} {t2 : tm}
  (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) : If s0 s1 s2 = If t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => If x s1 s2) H0))
            (ap (fun x => If t0 x s2) H1)) (ap (fun x => If t0 t1 x) H2)).
Qed.

Lemma upRen_ty_tm (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_tm_ty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_tm_tm (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_tm (xi_ty : nat -> nat) (xi_tm : nat -> nat) (s : tm) {struct s}
   : tm :=
  match s with
  | var_tm s0 => var_tm (xi_tm s0)
  | Lam s0 s1 =>
      Lam (ren_ty xi_ty s0)
        (ren_tm (upRen_tm_ty xi_ty) (upRen_tm_tm xi_tm) s1)
  | App s0 s1 => App (ren_tm xi_ty xi_tm s0) (ren_tm xi_ty xi_tm s1)
  | TLam s0 => TLam (ren_tm (upRen_ty_ty xi_ty) (upRen_ty_tm xi_tm) s0)
  | TApp s0 s1 => TApp (ren_tm xi_ty xi_tm s0) (ren_ty xi_ty s1)
  | Tru => Tru
  | Fls => Fls
  | If s0 s1 s2 =>
      If (ren_tm xi_ty xi_tm s0) (ren_tm xi_ty xi_tm s1)
        (ren_tm xi_ty xi_tm s2)
  end.

Lemma up_ty_tm (sigma : nat -> tm) : nat -> tm.
Proof.
exact (funcomp (ren_tm shift id) sigma).
Defined.

Lemma up_tm_ty (sigma : nat -> ty) : nat -> ty.
Proof.
exact (funcomp (ren_ty id) sigma).
Defined.

Lemma up_tm_tm (sigma : nat -> tm) : nat -> tm.
Proof.
exact (scons (var_tm var_zero) (funcomp (ren_tm id shift) sigma)).
Defined.

Fixpoint subst_tm (sigma_ty : nat -> ty) (sigma_tm : nat -> tm) (s : tm)
{struct s} : tm :=
  match s with
  | var_tm s0 => sigma_tm s0
  | Lam s0 s1 =>
      Lam (subst_ty sigma_ty s0)
        (subst_tm (up_tm_ty sigma_ty) (up_tm_tm sigma_tm) s1)
  | App s0 s1 =>
      App (subst_tm sigma_ty sigma_tm s0) (subst_tm sigma_ty sigma_tm s1)
  | TLam s0 => TLam (subst_tm (up_ty_ty sigma_ty) (up_ty_tm sigma_tm) s0)
  | TApp s0 s1 => TApp (subst_tm sigma_ty sigma_tm s0) (subst_ty sigma_ty s1)
  | Tru => Tru
  | Fls => Fls
  | If s0 s1 s2 =>
      If (subst_tm sigma_ty sigma_tm s0) (subst_tm sigma_ty sigma_tm s1)
        (subst_tm sigma_ty sigma_tm s2)
  end.

Lemma upId_ty_tm (sigma : nat -> tm) (Eq : forall x, sigma x = var_tm x) :
  forall x, up_ty_tm sigma x = var_tm x.
Proof.
exact (fun n => ap (ren_tm shift id) (Eq n)).
Qed.

Lemma upId_tm_ty (sigma : nat -> ty) (Eq : forall x, sigma x = var_ty x) :
  forall x, up_tm_ty sigma x = var_ty x.
Proof.
exact (fun n => ap (ren_ty id) (Eq n)).
Qed.

Lemma upId_tm_tm (sigma : nat -> tm) (Eq : forall x, sigma x = var_tm x) :
  forall x, up_tm_tm sigma x = var_tm x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_tm id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_tm (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
(Eq_ty : forall x, sigma_ty x = var_ty x)
(Eq_tm : forall x, sigma_tm x = var_tm x) (s : tm) {struct s} :
subst_tm sigma_ty sigma_tm s = s :=
  match s with
  | var_tm s0 => Eq_tm s0
  | Lam s0 s1 =>
      congr_Lam (idSubst_ty sigma_ty Eq_ty s0)
        (idSubst_tm (up_tm_ty sigma_ty) (up_tm_tm sigma_tm)
           (upId_tm_ty _ Eq_ty) (upId_tm_tm _ Eq_tm) s1)
  | App s0 s1 =>
      congr_App (idSubst_tm sigma_ty sigma_tm Eq_ty Eq_tm s0)
        (idSubst_tm sigma_ty sigma_tm Eq_ty Eq_tm s1)
  | TLam s0 =>
      congr_TLam
        (idSubst_tm (up_ty_ty sigma_ty) (up_ty_tm sigma_tm)
           (upId_ty_ty _ Eq_ty) (upId_ty_tm _ Eq_tm) s0)
  | TApp s0 s1 =>
      congr_TApp (idSubst_tm sigma_ty sigma_tm Eq_ty Eq_tm s0)
        (idSubst_ty sigma_ty Eq_ty s1)
  | Tru => congr_Tru
  | Fls => congr_Fls
  | If s0 s1 s2 =>
      congr_If (idSubst_tm sigma_ty sigma_tm Eq_ty Eq_tm s0)
        (idSubst_tm sigma_ty sigma_tm Eq_ty Eq_tm s1)
        (idSubst_tm sigma_ty sigma_tm Eq_ty Eq_tm s2)
  end.

Lemma upExtRen_ty_tm (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_ty_tm xi x = upRen_ty_tm zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_tm_ty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_tm_ty xi x = upRen_tm_ty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_tm_tm (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_tm_tm xi x = upRen_tm_tm zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_tm (xi_ty : nat -> nat) (xi_tm : nat -> nat)
(zeta_ty : nat -> nat) (zeta_tm : nat -> nat)
(Eq_ty : forall x, xi_ty x = zeta_ty x)
(Eq_tm : forall x, xi_tm x = zeta_tm x) (s : tm) {struct s} :
ren_tm xi_ty xi_tm s = ren_tm zeta_ty zeta_tm s :=
  match s with
  | var_tm s0 => ap (var_tm) (Eq_tm s0)
  | Lam s0 s1 =>
      congr_Lam (extRen_ty xi_ty zeta_ty Eq_ty s0)
        (extRen_tm (upRen_tm_ty xi_ty) (upRen_tm_tm xi_tm)
           (upRen_tm_ty zeta_ty) (upRen_tm_tm zeta_tm)
           (upExtRen_tm_ty _ _ Eq_ty) (upExtRen_tm_tm _ _ Eq_tm) s1)
  | App s0 s1 =>
      congr_App (extRen_tm xi_ty xi_tm zeta_ty zeta_tm Eq_ty Eq_tm s0)
        (extRen_tm xi_ty xi_tm zeta_ty zeta_tm Eq_ty Eq_tm s1)
  | TLam s0 =>
      congr_TLam
        (extRen_tm (upRen_ty_ty xi_ty) (upRen_ty_tm xi_tm)
           (upRen_ty_ty zeta_ty) (upRen_ty_tm zeta_tm)
           (upExtRen_ty_ty _ _ Eq_ty) (upExtRen_ty_tm _ _ Eq_tm) s0)
  | TApp s0 s1 =>
      congr_TApp (extRen_tm xi_ty xi_tm zeta_ty zeta_tm Eq_ty Eq_tm s0)
        (extRen_ty xi_ty zeta_ty Eq_ty s1)
  | Tru => congr_Tru
  | Fls => congr_Fls
  | If s0 s1 s2 =>
      congr_If (extRen_tm xi_ty xi_tm zeta_ty zeta_tm Eq_ty Eq_tm s0)
        (extRen_tm xi_ty xi_tm zeta_ty zeta_tm Eq_ty Eq_tm s1)
        (extRen_tm xi_ty xi_tm zeta_ty zeta_tm Eq_ty Eq_tm s2)
  end.

Lemma upExt_ty_tm (sigma : nat -> tm) (tau : nat -> tm)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_ty_tm sigma x = up_ty_tm tau x.
Proof.
exact (fun n => ap (ren_tm shift id) (Eq n)).
Qed.

Lemma upExt_tm_ty (sigma : nat -> ty) (tau : nat -> ty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_tm_ty sigma x = up_tm_ty tau x.
Proof.
exact (fun n => ap (ren_ty id) (Eq n)).
Qed.

Lemma upExt_tm_tm (sigma : nat -> tm) (tau : nat -> tm)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_tm_tm sigma x = up_tm_tm tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_tm id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_tm (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
(tau_ty : nat -> ty) (tau_tm : nat -> tm)
(Eq_ty : forall x, sigma_ty x = tau_ty x)
(Eq_tm : forall x, sigma_tm x = tau_tm x) (s : tm) {struct s} :
subst_tm sigma_ty sigma_tm s = subst_tm tau_ty tau_tm s :=
  match s with
  | var_tm s0 => Eq_tm s0
  | Lam s0 s1 =>
      congr_Lam (ext_ty sigma_ty tau_ty Eq_ty s0)
        (ext_tm (up_tm_ty sigma_ty) (up_tm_tm sigma_tm) (up_tm_ty tau_ty)
           (up_tm_tm tau_tm) (upExt_tm_ty _ _ Eq_ty) (upExt_tm_tm _ _ Eq_tm)
           s1)
  | App s0 s1 =>
      congr_App (ext_tm sigma_ty sigma_tm tau_ty tau_tm Eq_ty Eq_tm s0)
        (ext_tm sigma_ty sigma_tm tau_ty tau_tm Eq_ty Eq_tm s1)
  | TLam s0 =>
      congr_TLam
        (ext_tm (up_ty_ty sigma_ty) (up_ty_tm sigma_tm) (up_ty_ty tau_ty)
           (up_ty_tm tau_tm) (upExt_ty_ty _ _ Eq_ty) (upExt_ty_tm _ _ Eq_tm)
           s0)
  | TApp s0 s1 =>
      congr_TApp (ext_tm sigma_ty sigma_tm tau_ty tau_tm Eq_ty Eq_tm s0)
        (ext_ty sigma_ty tau_ty Eq_ty s1)
  | Tru => congr_Tru
  | Fls => congr_Fls
  | If s0 s1 s2 =>
      congr_If (ext_tm sigma_ty sigma_tm tau_ty tau_tm Eq_ty Eq_tm s0)
        (ext_tm sigma_ty sigma_tm tau_ty tau_tm Eq_ty Eq_tm s1)
        (ext_tm sigma_ty sigma_tm tau_ty tau_tm Eq_ty Eq_tm s2)
  end.

Lemma up_ren_ren_ty_tm (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x, funcomp (upRen_ty_tm zeta) (upRen_ty_tm xi) x = upRen_ty_tm rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_tm_ty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x, funcomp (upRen_tm_ty zeta) (upRen_tm_ty xi) x = upRen_tm_ty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_tm_tm (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x, funcomp (upRen_tm_tm zeta) (upRen_tm_tm xi) x = upRen_tm_tm rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_tm (xi_ty : nat -> nat) (xi_tm : nat -> nat)
(zeta_ty : nat -> nat) (zeta_tm : nat -> nat) (rho_ty : nat -> nat)
(rho_tm : nat -> nat) (Eq_ty : forall x, funcomp zeta_ty xi_ty x = rho_ty x)
(Eq_tm : forall x, funcomp zeta_tm xi_tm x = rho_tm x) (s : tm) {struct s} :
ren_tm zeta_ty zeta_tm (ren_tm xi_ty xi_tm s) = ren_tm rho_ty rho_tm s :=
  match s with
  | var_tm s0 => ap (var_tm) (Eq_tm s0)
  | Lam s0 s1 =>
      congr_Lam (compRenRen_ty xi_ty zeta_ty rho_ty Eq_ty s0)
        (compRenRen_tm (upRen_tm_ty xi_ty) (upRen_tm_tm xi_tm)
           (upRen_tm_ty zeta_ty) (upRen_tm_tm zeta_tm) (upRen_tm_ty rho_ty)
           (upRen_tm_tm rho_tm) Eq_ty (up_ren_ren _ _ _ Eq_tm) s1)
  | App s0 s1 =>
      congr_App
        (compRenRen_tm xi_ty xi_tm zeta_ty zeta_tm rho_ty rho_tm Eq_ty Eq_tm
           s0)
        (compRenRen_tm xi_ty xi_tm zeta_ty zeta_tm rho_ty rho_tm Eq_ty Eq_tm
           s1)
  | TLam s0 =>
      congr_TLam
        (compRenRen_tm (upRen_ty_ty xi_ty) (upRen_ty_tm xi_tm)
           (upRen_ty_ty zeta_ty) (upRen_ty_tm zeta_tm) (upRen_ty_ty rho_ty)
           (upRen_ty_tm rho_tm) (up_ren_ren _ _ _ Eq_ty) Eq_tm s0)
  | TApp s0 s1 =>
      congr_TApp
        (compRenRen_tm xi_ty xi_tm zeta_ty zeta_tm rho_ty rho_tm Eq_ty Eq_tm
           s0) (compRenRen_ty xi_ty zeta_ty rho_ty Eq_ty s1)
  | Tru => congr_Tru
  | Fls => congr_Fls
  | If s0 s1 s2 =>
      congr_If
        (compRenRen_tm xi_ty xi_tm zeta_ty zeta_tm rho_ty rho_tm Eq_ty Eq_tm
           s0)
        (compRenRen_tm xi_ty xi_tm zeta_ty zeta_tm rho_ty rho_tm Eq_ty Eq_tm
           s1)
        (compRenRen_tm xi_ty xi_tm zeta_ty zeta_tm rho_ty rho_tm Eq_ty Eq_tm
           s2)
  end.

Lemma up_ren_subst_ty_tm (xi : nat -> nat) (tau : nat -> tm)
  (theta : nat -> tm) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_ty_tm tau) (upRen_ty_tm xi) x = up_ty_tm theta x.
Proof.
exact (fun n => ap (ren_tm shift id) (Eq n)).
Qed.

Lemma up_ren_subst_tm_ty (xi : nat -> nat) (tau : nat -> ty)
  (theta : nat -> ty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_tm_ty tau) (upRen_tm_ty xi) x = up_tm_ty theta x.
Proof.
exact (fun n => ap (ren_ty id) (Eq n)).
Qed.

Lemma up_ren_subst_tm_tm (xi : nat -> nat) (tau : nat -> tm)
  (theta : nat -> tm) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_tm_tm tau) (upRen_tm_tm xi) x = up_tm_tm theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_tm id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_tm (xi_ty : nat -> nat) (xi_tm : nat -> nat)
(tau_ty : nat -> ty) (tau_tm : nat -> tm) (theta_ty : nat -> ty)
(theta_tm : nat -> tm)
(Eq_ty : forall x, funcomp tau_ty xi_ty x = theta_ty x)
(Eq_tm : forall x, funcomp tau_tm xi_tm x = theta_tm x) (s : tm) {struct s} :
subst_tm tau_ty tau_tm (ren_tm xi_ty xi_tm s) = subst_tm theta_ty theta_tm s
:=
  match s with
  | var_tm s0 => Eq_tm s0
  | Lam s0 s1 =>
      congr_Lam (compRenSubst_ty xi_ty tau_ty theta_ty Eq_ty s0)
        (compRenSubst_tm (upRen_tm_ty xi_ty) (upRen_tm_tm xi_tm)
           (up_tm_ty tau_ty) (up_tm_tm tau_tm) (up_tm_ty theta_ty)
           (up_tm_tm theta_tm) (up_ren_subst_tm_ty _ _ _ Eq_ty)
           (up_ren_subst_tm_tm _ _ _ Eq_tm) s1)
  | App s0 s1 =>
      congr_App
        (compRenSubst_tm xi_ty xi_tm tau_ty tau_tm theta_ty theta_tm Eq_ty
           Eq_tm s0)
        (compRenSubst_tm xi_ty xi_tm tau_ty tau_tm theta_ty theta_tm Eq_ty
           Eq_tm s1)
  | TLam s0 =>
      congr_TLam
        (compRenSubst_tm (upRen_ty_ty xi_ty) (upRen_ty_tm xi_tm)
           (up_ty_ty tau_ty) (up_ty_tm tau_tm) (up_ty_ty theta_ty)
           (up_ty_tm theta_tm) (up_ren_subst_ty_ty _ _ _ Eq_ty)
           (up_ren_subst_ty_tm _ _ _ Eq_tm) s0)
  | TApp s0 s1 =>
      congr_TApp
        (compRenSubst_tm xi_ty xi_tm tau_ty tau_tm theta_ty theta_tm Eq_ty
           Eq_tm s0) (compRenSubst_ty xi_ty tau_ty theta_ty Eq_ty s1)
  | Tru => congr_Tru
  | Fls => congr_Fls
  | If s0 s1 s2 =>
      congr_If
        (compRenSubst_tm xi_ty xi_tm tau_ty tau_tm theta_ty theta_tm Eq_ty
           Eq_tm s0)
        (compRenSubst_tm xi_ty xi_tm tau_ty tau_tm theta_ty theta_tm Eq_ty
           Eq_tm s1)
        (compRenSubst_tm xi_ty xi_tm tau_ty tau_tm theta_ty theta_tm Eq_ty
           Eq_tm s2)
  end.

Lemma up_subst_ren_ty_tm (sigma : nat -> tm) (zeta_ty : nat -> nat)
  (zeta_tm : nat -> nat) (theta : nat -> tm)
  (Eq : forall x, funcomp (ren_tm zeta_ty zeta_tm) sigma x = theta x) :
  forall x,
  funcomp (ren_tm (upRen_ty_ty zeta_ty) (upRen_ty_tm zeta_tm))
    (up_ty_tm sigma) x = up_ty_tm theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_tm shift id (upRen_ty_ty zeta_ty) (upRen_ty_tm zeta_tm)
            (funcomp shift zeta_ty) (funcomp id zeta_tm) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_tm zeta_ty zeta_tm shift id
                  (funcomp shift zeta_ty) (funcomp id zeta_tm)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_tm shift id) (Eq n)))).
Qed.

Lemma up_subst_ren_tm_ty (sigma : nat -> ty) (zeta_ty : nat -> nat)
  (theta : nat -> ty)
  (Eq : forall x, funcomp (ren_ty zeta_ty) sigma x = theta x) :
  forall x,
  funcomp (ren_ty (upRen_tm_ty zeta_ty)) (up_tm_ty sigma) x =
  up_tm_ty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_ty id (upRen_tm_ty zeta_ty) (funcomp id zeta_ty)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_ty zeta_ty id (funcomp id zeta_ty)
                  (fun x => eq_refl) (sigma n))) (ap (ren_ty id) (Eq n)))).
Qed.

Lemma up_subst_ren_tm_tm (sigma : nat -> tm) (zeta_ty : nat -> nat)
  (zeta_tm : nat -> nat) (theta : nat -> tm)
  (Eq : forall x, funcomp (ren_tm zeta_ty zeta_tm) sigma x = theta x) :
  forall x,
  funcomp (ren_tm (upRen_tm_ty zeta_ty) (upRen_tm_tm zeta_tm))
    (up_tm_tm sigma) x = up_tm_tm theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_tm id shift (upRen_tm_ty zeta_ty)
                (upRen_tm_tm zeta_tm) (funcomp id zeta_ty)
                (funcomp shift zeta_tm) (fun x => eq_refl) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_tm zeta_ty zeta_tm id shift
                      (funcomp id zeta_ty) (funcomp shift zeta_tm)
                      (fun x => eq_refl) (fun x => eq_refl) (sigma n')))
                (ap (ren_tm id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_tm (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
(zeta_ty : nat -> nat) (zeta_tm : nat -> nat) (theta_ty : nat -> ty)
(theta_tm : nat -> tm)
(Eq_ty : forall x, funcomp (ren_ty zeta_ty) sigma_ty x = theta_ty x)
(Eq_tm : forall x, funcomp (ren_tm zeta_ty zeta_tm) sigma_tm x = theta_tm x)
(s : tm) {struct s} :
ren_tm zeta_ty zeta_tm (subst_tm sigma_ty sigma_tm s) =
subst_tm theta_ty theta_tm s :=
  match s with
  | var_tm s0 => Eq_tm s0
  | Lam s0 s1 =>
      congr_Lam (compSubstRen_ty sigma_ty zeta_ty theta_ty Eq_ty s0)
        (compSubstRen_tm (up_tm_ty sigma_ty) (up_tm_tm sigma_tm)
           (upRen_tm_ty zeta_ty) (upRen_tm_tm zeta_tm) (up_tm_ty theta_ty)
           (up_tm_tm theta_tm) (up_subst_ren_tm_ty _ _ _ Eq_ty)
           (up_subst_ren_tm_tm _ _ _ _ Eq_tm) s1)
  | App s0 s1 =>
      congr_App
        (compSubstRen_tm sigma_ty sigma_tm zeta_ty zeta_tm theta_ty theta_tm
           Eq_ty Eq_tm s0)
        (compSubstRen_tm sigma_ty sigma_tm zeta_ty zeta_tm theta_ty theta_tm
           Eq_ty Eq_tm s1)
  | TLam s0 =>
      congr_TLam
        (compSubstRen_tm (up_ty_ty sigma_ty) (up_ty_tm sigma_tm)
           (upRen_ty_ty zeta_ty) (upRen_ty_tm zeta_tm) (up_ty_ty theta_ty)
           (up_ty_tm theta_tm) (up_subst_ren_ty_ty _ _ _ Eq_ty)
           (up_subst_ren_ty_tm _ _ _ _ Eq_tm) s0)
  | TApp s0 s1 =>
      congr_TApp
        (compSubstRen_tm sigma_ty sigma_tm zeta_ty zeta_tm theta_ty theta_tm
           Eq_ty Eq_tm s0)
        (compSubstRen_ty sigma_ty zeta_ty theta_ty Eq_ty s1)
  | Tru => congr_Tru
  | Fls => congr_Fls
  | If s0 s1 s2 =>
      congr_If
        (compSubstRen_tm sigma_ty sigma_tm zeta_ty zeta_tm theta_ty theta_tm
           Eq_ty Eq_tm s0)
        (compSubstRen_tm sigma_ty sigma_tm zeta_ty zeta_tm theta_ty theta_tm
           Eq_ty Eq_tm s1)
        (compSubstRen_tm sigma_ty sigma_tm zeta_ty zeta_tm theta_ty theta_tm
           Eq_ty Eq_tm s2)
  end.

Lemma up_subst_subst_ty_tm (sigma : nat -> tm) (tau_ty : nat -> ty)
  (tau_tm : nat -> tm) (theta : nat -> tm)
  (Eq : forall x, funcomp (subst_tm tau_ty tau_tm) sigma x = theta x) :
  forall x,
  funcomp (subst_tm (up_ty_ty tau_ty) (up_ty_tm tau_tm)) (up_ty_tm sigma) x =
  up_ty_tm theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_tm shift id (up_ty_ty tau_ty) (up_ty_tm tau_tm)
            (funcomp (up_ty_ty tau_ty) shift) (funcomp (up_ty_tm tau_tm) id)
            (fun x => eq_refl) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_tm tau_ty tau_tm shift id
                  (funcomp (ren_ty shift) tau_ty)
                  (funcomp (ren_tm shift id) tau_tm) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_tm shift id) (Eq n)))).
Qed.

Lemma up_subst_subst_tm_ty (sigma : nat -> ty) (tau_ty : nat -> ty)
  (theta : nat -> ty)
  (Eq : forall x, funcomp (subst_ty tau_ty) sigma x = theta x) :
  forall x,
  funcomp (subst_ty (up_tm_ty tau_ty)) (up_tm_ty sigma) x = up_tm_ty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_ty id (up_tm_ty tau_ty) (funcomp (up_tm_ty tau_ty) id)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_ty tau_ty id (funcomp (ren_ty id) tau_ty)
                  (fun x => eq_refl) (sigma n))) (ap (ren_ty id) (Eq n)))).
Qed.

Lemma up_subst_subst_tm_tm (sigma : nat -> tm) (tau_ty : nat -> ty)
  (tau_tm : nat -> tm) (theta : nat -> tm)
  (Eq : forall x, funcomp (subst_tm tau_ty tau_tm) sigma x = theta x) :
  forall x,
  funcomp (subst_tm (up_tm_ty tau_ty) (up_tm_tm tau_tm)) (up_tm_tm sigma) x =
  up_tm_tm theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_tm id shift (up_tm_ty tau_ty) (up_tm_tm tau_tm)
                (funcomp (up_tm_ty tau_ty) id)
                (funcomp (up_tm_tm tau_tm) shift) (fun x => eq_refl)
                (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_tm tau_ty tau_tm id shift
                      (funcomp (ren_ty id) tau_ty)
                      (funcomp (ren_tm id shift) tau_tm) (fun x => eq_refl)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_tm id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_tm (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
(tau_ty : nat -> ty) (tau_tm : nat -> tm) (theta_ty : nat -> ty)
(theta_tm : nat -> tm)
(Eq_ty : forall x, funcomp (subst_ty tau_ty) sigma_ty x = theta_ty x)
(Eq_tm : forall x, funcomp (subst_tm tau_ty tau_tm) sigma_tm x = theta_tm x)
(s : tm) {struct s} :
subst_tm tau_ty tau_tm (subst_tm sigma_ty sigma_tm s) =
subst_tm theta_ty theta_tm s :=
  match s with
  | var_tm s0 => Eq_tm s0
  | Lam s0 s1 =>
      congr_Lam (compSubstSubst_ty sigma_ty tau_ty theta_ty Eq_ty s0)
        (compSubstSubst_tm (up_tm_ty sigma_ty) (up_tm_tm sigma_tm)
           (up_tm_ty tau_ty) (up_tm_tm tau_tm) (up_tm_ty theta_ty)
           (up_tm_tm theta_tm) (up_subst_subst_tm_ty _ _ _ Eq_ty)
           (up_subst_subst_tm_tm _ _ _ _ Eq_tm) s1)
  | App s0 s1 =>
      congr_App
        (compSubstSubst_tm sigma_ty sigma_tm tau_ty tau_tm theta_ty theta_tm
           Eq_ty Eq_tm s0)
        (compSubstSubst_tm sigma_ty sigma_tm tau_ty tau_tm theta_ty theta_tm
           Eq_ty Eq_tm s1)
  | TLam s0 =>
      congr_TLam
        (compSubstSubst_tm (up_ty_ty sigma_ty) (up_ty_tm sigma_tm)
           (up_ty_ty tau_ty) (up_ty_tm tau_tm) (up_ty_ty theta_ty)
           (up_ty_tm theta_tm) (up_subst_subst_ty_ty _ _ _ Eq_ty)
           (up_subst_subst_ty_tm _ _ _ _ Eq_tm) s0)
  | TApp s0 s1 =>
      congr_TApp
        (compSubstSubst_tm sigma_ty sigma_tm tau_ty tau_tm theta_ty theta_tm
           Eq_ty Eq_tm s0)
        (compSubstSubst_ty sigma_ty tau_ty theta_ty Eq_ty s1)
  | Tru => congr_Tru
  | Fls => congr_Fls
  | If s0 s1 s2 =>
      congr_If
        (compSubstSubst_tm sigma_ty sigma_tm tau_ty tau_tm theta_ty theta_tm
           Eq_ty Eq_tm s0)
        (compSubstSubst_tm sigma_ty sigma_tm tau_ty tau_tm theta_ty theta_tm
           Eq_ty Eq_tm s1)
        (compSubstSubst_tm sigma_ty sigma_tm tau_ty tau_tm theta_ty theta_tm
           Eq_ty Eq_tm s2)
  end.

Lemma renRen_tm (xi_ty : nat -> nat) (xi_tm : nat -> nat)
  (zeta_ty : nat -> nat) (zeta_tm : nat -> nat) (s : tm) :
  ren_tm zeta_ty zeta_tm (ren_tm xi_ty xi_tm s) =
  ren_tm (funcomp zeta_ty xi_ty) (funcomp zeta_tm xi_tm) s.
Proof.
exact (compRenRen_tm xi_ty xi_tm zeta_ty zeta_tm _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen'_tm_pointwise (xi_ty : nat -> nat) (xi_tm : nat -> nat)
  (zeta_ty : nat -> nat) (zeta_tm : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_tm zeta_ty zeta_tm) (ren_tm xi_ty xi_tm))
    (ren_tm (funcomp zeta_ty xi_ty) (funcomp zeta_tm xi_tm)).
Proof.
exact (fun s =>
       compRenRen_tm xi_ty xi_tm zeta_ty zeta_tm _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_tm (xi_ty : nat -> nat) (xi_tm : nat -> nat)
  (tau_ty : nat -> ty) (tau_tm : nat -> tm) (s : tm) :
  subst_tm tau_ty tau_tm (ren_tm xi_ty xi_tm s) =
  subst_tm (funcomp tau_ty xi_ty) (funcomp tau_tm xi_tm) s.
Proof.
exact (compRenSubst_tm xi_ty xi_tm tau_ty tau_tm _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_tm_pointwise (xi_ty : nat -> nat) (xi_tm : nat -> nat)
  (tau_ty : nat -> ty) (tau_tm : nat -> tm) :
  pointwise_relation _ eq
    (funcomp (subst_tm tau_ty tau_tm) (ren_tm xi_ty xi_tm))
    (subst_tm (funcomp tau_ty xi_ty) (funcomp tau_tm xi_tm)).
Proof.
exact (fun s =>
       compRenSubst_tm xi_ty xi_tm tau_ty tau_tm _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma substRen_tm (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
  (zeta_ty : nat -> nat) (zeta_tm : nat -> nat) (s : tm) :
  ren_tm zeta_ty zeta_tm (subst_tm sigma_ty sigma_tm s) =
  subst_tm (funcomp (ren_ty zeta_ty) sigma_ty)
    (funcomp (ren_tm zeta_ty zeta_tm) sigma_tm) s.
Proof.
exact (compSubstRen_tm sigma_ty sigma_tm zeta_ty zeta_tm _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_tm_pointwise (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
  (zeta_ty : nat -> nat) (zeta_tm : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_tm zeta_ty zeta_tm) (subst_tm sigma_ty sigma_tm))
    (subst_tm (funcomp (ren_ty zeta_ty) sigma_ty)
       (funcomp (ren_tm zeta_ty zeta_tm) sigma_tm)).
Proof.
exact (fun s =>
       compSubstRen_tm sigma_ty sigma_tm zeta_ty zeta_tm _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_tm (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
  (tau_ty : nat -> ty) (tau_tm : nat -> tm) (s : tm) :
  subst_tm tau_ty tau_tm (subst_tm sigma_ty sigma_tm s) =
  subst_tm (funcomp (subst_ty tau_ty) sigma_ty)
    (funcomp (subst_tm tau_ty tau_tm) sigma_tm) s.
Proof.
exact (compSubstSubst_tm sigma_ty sigma_tm tau_ty tau_tm _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_tm_pointwise (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
  (tau_ty : nat -> ty) (tau_tm : nat -> tm) :
  pointwise_relation _ eq
    (funcomp (subst_tm tau_ty tau_tm) (subst_tm sigma_ty sigma_tm))
    (subst_tm (funcomp (subst_ty tau_ty) sigma_ty)
       (funcomp (subst_tm tau_ty tau_tm) sigma_tm)).
Proof.
exact (fun s =>
       compSubstSubst_tm sigma_ty sigma_tm tau_ty tau_tm _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_ty_tm (xi : nat -> nat) (sigma : nat -> tm)
  (Eq : forall x, funcomp (var_tm) xi x = sigma x) :
  forall x, funcomp (var_tm) (upRen_ty_tm xi) x = up_ty_tm sigma x.
Proof.
exact (fun n => ap (ren_tm shift id) (Eq n)).
Qed.

Lemma rinstInst_up_tm_ty (xi : nat -> nat) (sigma : nat -> ty)
  (Eq : forall x, funcomp (var_ty) xi x = sigma x) :
  forall x, funcomp (var_ty) (upRen_tm_ty xi) x = up_tm_ty sigma x.
Proof.
exact (fun n => ap (ren_ty id) (Eq n)).
Qed.

Lemma rinstInst_up_tm_tm (xi : nat -> nat) (sigma : nat -> tm)
  (Eq : forall x, funcomp (var_tm) xi x = sigma x) :
  forall x, funcomp (var_tm) (upRen_tm_tm xi) x = up_tm_tm sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_tm id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_tm (xi_ty : nat -> nat) (xi_tm : nat -> nat)
(sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
(Eq_ty : forall x, funcomp (var_ty) xi_ty x = sigma_ty x)
(Eq_tm : forall x, funcomp (var_tm) xi_tm x = sigma_tm x) (s : tm) {struct s}
   : ren_tm xi_ty xi_tm s = subst_tm sigma_ty sigma_tm s :=
  match s with
  | var_tm s0 => Eq_tm s0
  | Lam s0 s1 =>
      congr_Lam (rinst_inst_ty xi_ty sigma_ty Eq_ty s0)
        (rinst_inst_tm (upRen_tm_ty xi_ty) (upRen_tm_tm xi_tm)
           (up_tm_ty sigma_ty) (up_tm_tm sigma_tm)
           (rinstInst_up_tm_ty _ _ Eq_ty) (rinstInst_up_tm_tm _ _ Eq_tm) s1)
  | App s0 s1 =>
      congr_App (rinst_inst_tm xi_ty xi_tm sigma_ty sigma_tm Eq_ty Eq_tm s0)
        (rinst_inst_tm xi_ty xi_tm sigma_ty sigma_tm Eq_ty Eq_tm s1)
  | TLam s0 =>
      congr_TLam
        (rinst_inst_tm (upRen_ty_ty xi_ty) (upRen_ty_tm xi_tm)
           (up_ty_ty sigma_ty) (up_ty_tm sigma_tm)
           (rinstInst_up_ty_ty _ _ Eq_ty) (rinstInst_up_ty_tm _ _ Eq_tm) s0)
  | TApp s0 s1 =>
      congr_TApp (rinst_inst_tm xi_ty xi_tm sigma_ty sigma_tm Eq_ty Eq_tm s0)
        (rinst_inst_ty xi_ty sigma_ty Eq_ty s1)
  | Tru => congr_Tru
  | Fls => congr_Fls
  | If s0 s1 s2 =>
      congr_If (rinst_inst_tm xi_ty xi_tm sigma_ty sigma_tm Eq_ty Eq_tm s0)
        (rinst_inst_tm xi_ty xi_tm sigma_ty sigma_tm Eq_ty Eq_tm s1)
        (rinst_inst_tm xi_ty xi_tm sigma_ty sigma_tm Eq_ty Eq_tm s2)
  end.

Lemma rinstInst'_tm (xi_ty : nat -> nat) (xi_tm : nat -> nat) (s : tm) :
  ren_tm xi_ty xi_tm s =
  subst_tm (funcomp (var_ty) xi_ty) (funcomp (var_tm) xi_tm) s.
Proof.
exact (rinst_inst_tm xi_ty xi_tm _ _ (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_tm_pointwise (xi_ty : nat -> nat) (xi_tm : nat -> nat) :
  pointwise_relation _ eq (ren_tm xi_ty xi_tm)
    (subst_tm (funcomp (var_ty) xi_ty) (funcomp (var_tm) xi_tm)).
Proof.
exact (fun s =>
       rinst_inst_tm xi_ty xi_tm _ _ (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_tm (s : tm) : subst_tm (var_ty) (var_tm) s = s.
Proof.
exact (idSubst_tm (var_ty) (var_tm) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_tm_pointwise :
  pointwise_relation _ eq (subst_tm (var_ty) (var_tm)) id.
Proof.
exact (fun s =>
       idSubst_tm (var_ty) (var_tm) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_tm (s : tm) : ren_tm id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_tm s) (rinstInst'_tm id id s)).
Qed.

Lemma rinstId'_tm_pointwise : pointwise_relation _ eq (@ren_tm id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_tm s) (rinstInst'_tm id id s)).
Qed.

Lemma varL'_tm (sigma_ty : nat -> ty) (sigma_tm : nat -> tm) (x : nat) :
  subst_tm sigma_ty sigma_tm (var_tm x) = sigma_tm x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_tm_pointwise (sigma_ty : nat -> ty) (sigma_tm : nat -> tm) :
  pointwise_relation _ eq (funcomp (subst_tm sigma_ty sigma_tm) (var_tm))
    sigma_tm.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_tm (xi_ty : nat -> nat) (xi_tm : nat -> nat) (x : nat) :
  ren_tm xi_ty xi_tm (var_tm x) = var_tm (xi_tm x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_tm_pointwise (xi_ty : nat -> nat) (xi_tm : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_tm xi_ty xi_tm) (var_tm))
    (funcomp (var_tm) xi_tm).
Proof.
exact (fun x => eq_refl).
Qed.

Inductive lty : Type :=
  | LProp : lty
  | LArrT : ty -> lty -> lty
  | LArrL : lty -> lty -> lty.

Lemma congr_LProp : LProp = LProp.
Proof.
exact (eq_refl).
Qed.

Lemma congr_LArrT {s0 : ty} {s1 : lty} {t0 : ty} {t1 : lty} (H0 : s0 = t0)
  (H1 : s1 = t1) : LArrT s0 s1 = LArrT t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => LArrT x s1) H0))
         (ap (fun x => LArrT t0 x) H1)).
Qed.

Lemma congr_LArrL {s0 : lty} {s1 : lty} {t0 : lty} {t1 : lty} (H0 : s0 = t0)
  (H1 : s1 = t1) : LArrL s0 s1 = LArrL t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => LArrL x s1) H0))
         (ap (fun x => LArrL t0 x) H1)).
Qed.

Fixpoint ren_lty (xi_ty : nat -> nat) (s : lty) {struct s} : lty :=
  match s with
  | LProp => LProp
  | LArrT s0 s1 => LArrT (ren_ty xi_ty s0) (ren_lty xi_ty s1)
  | LArrL s0 s1 => LArrL (ren_lty xi_ty s0) (ren_lty xi_ty s1)
  end.

Fixpoint subst_lty (sigma_ty : nat -> ty) (s : lty) {struct s} : lty :=
  match s with
  | LProp => LProp
  | LArrT s0 s1 => LArrT (subst_ty sigma_ty s0) (subst_lty sigma_ty s1)
  | LArrL s0 s1 => LArrL (subst_lty sigma_ty s0) (subst_lty sigma_ty s1)
  end.

Fixpoint idSubst_lty (sigma_ty : nat -> ty)
(Eq_ty : forall x, sigma_ty x = var_ty x) (s : lty) {struct s} :
subst_lty sigma_ty s = s :=
  match s with
  | LProp => congr_LProp
  | LArrT s0 s1 =>
      congr_LArrT (idSubst_ty sigma_ty Eq_ty s0)
        (idSubst_lty sigma_ty Eq_ty s1)
  | LArrL s0 s1 =>
      congr_LArrL (idSubst_lty sigma_ty Eq_ty s0)
        (idSubst_lty sigma_ty Eq_ty s1)
  end.

Fixpoint extRen_lty (xi_ty : nat -> nat) (zeta_ty : nat -> nat)
(Eq_ty : forall x, xi_ty x = zeta_ty x) (s : lty) {struct s} :
ren_lty xi_ty s = ren_lty zeta_ty s :=
  match s with
  | LProp => congr_LProp
  | LArrT s0 s1 =>
      congr_LArrT (extRen_ty xi_ty zeta_ty Eq_ty s0)
        (extRen_lty xi_ty zeta_ty Eq_ty s1)
  | LArrL s0 s1 =>
      congr_LArrL (extRen_lty xi_ty zeta_ty Eq_ty s0)
        (extRen_lty xi_ty zeta_ty Eq_ty s1)
  end.

Fixpoint ext_lty (sigma_ty : nat -> ty) (tau_ty : nat -> ty)
(Eq_ty : forall x, sigma_ty x = tau_ty x) (s : lty) {struct s} :
subst_lty sigma_ty s = subst_lty tau_ty s :=
  match s with
  | LProp => congr_LProp
  | LArrT s0 s1 =>
      congr_LArrT (ext_ty sigma_ty tau_ty Eq_ty s0)
        (ext_lty sigma_ty tau_ty Eq_ty s1)
  | LArrL s0 s1 =>
      congr_LArrL (ext_lty sigma_ty tau_ty Eq_ty s0)
        (ext_lty sigma_ty tau_ty Eq_ty s1)
  end.

Fixpoint compRenRen_lty (xi_ty : nat -> nat) (zeta_ty : nat -> nat)
(rho_ty : nat -> nat) (Eq_ty : forall x, funcomp zeta_ty xi_ty x = rho_ty x)
(s : lty) {struct s} : ren_lty zeta_ty (ren_lty xi_ty s) = ren_lty rho_ty s
:=
  match s with
  | LProp => congr_LProp
  | LArrT s0 s1 =>
      congr_LArrT (compRenRen_ty xi_ty zeta_ty rho_ty Eq_ty s0)
        (compRenRen_lty xi_ty zeta_ty rho_ty Eq_ty s1)
  | LArrL s0 s1 =>
      congr_LArrL (compRenRen_lty xi_ty zeta_ty rho_ty Eq_ty s0)
        (compRenRen_lty xi_ty zeta_ty rho_ty Eq_ty s1)
  end.

Fixpoint compRenSubst_lty (xi_ty : nat -> nat) (tau_ty : nat -> ty)
(theta_ty : nat -> ty)
(Eq_ty : forall x, funcomp tau_ty xi_ty x = theta_ty x) (s : lty) {struct s}
   : subst_lty tau_ty (ren_lty xi_ty s) = subst_lty theta_ty s :=
  match s with
  | LProp => congr_LProp
  | LArrT s0 s1 =>
      congr_LArrT (compRenSubst_ty xi_ty tau_ty theta_ty Eq_ty s0)
        (compRenSubst_lty xi_ty tau_ty theta_ty Eq_ty s1)
  | LArrL s0 s1 =>
      congr_LArrL (compRenSubst_lty xi_ty tau_ty theta_ty Eq_ty s0)
        (compRenSubst_lty xi_ty tau_ty theta_ty Eq_ty s1)
  end.

Fixpoint compSubstRen_lty (sigma_ty : nat -> ty) (zeta_ty : nat -> nat)
(theta_ty : nat -> ty)
(Eq_ty : forall x, funcomp (ren_ty zeta_ty) sigma_ty x = theta_ty x)
(s : lty) {struct s} :
ren_lty zeta_ty (subst_lty sigma_ty s) = subst_lty theta_ty s :=
  match s with
  | LProp => congr_LProp
  | LArrT s0 s1 =>
      congr_LArrT (compSubstRen_ty sigma_ty zeta_ty theta_ty Eq_ty s0)
        (compSubstRen_lty sigma_ty zeta_ty theta_ty Eq_ty s1)
  | LArrL s0 s1 =>
      congr_LArrL (compSubstRen_lty sigma_ty zeta_ty theta_ty Eq_ty s0)
        (compSubstRen_lty sigma_ty zeta_ty theta_ty Eq_ty s1)
  end.

Fixpoint compSubstSubst_lty (sigma_ty : nat -> ty) (tau_ty : nat -> ty)
(theta_ty : nat -> ty)
(Eq_ty : forall x, funcomp (subst_ty tau_ty) sigma_ty x = theta_ty x)
(s : lty) {struct s} :
subst_lty tau_ty (subst_lty sigma_ty s) = subst_lty theta_ty s :=
  match s with
  | LProp => congr_LProp
  | LArrT s0 s1 =>
      congr_LArrT (compSubstSubst_ty sigma_ty tau_ty theta_ty Eq_ty s0)
        (compSubstSubst_lty sigma_ty tau_ty theta_ty Eq_ty s1)
  | LArrL s0 s1 =>
      congr_LArrL (compSubstSubst_lty sigma_ty tau_ty theta_ty Eq_ty s0)
        (compSubstSubst_lty sigma_ty tau_ty theta_ty Eq_ty s1)
  end.

Lemma renRen_lty (xi_ty : nat -> nat) (zeta_ty : nat -> nat) (s : lty) :
  ren_lty zeta_ty (ren_lty xi_ty s) = ren_lty (funcomp zeta_ty xi_ty) s.
Proof.
exact (compRenRen_lty xi_ty zeta_ty _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_lty_pointwise (xi_ty : nat -> nat) (zeta_ty : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_lty zeta_ty) (ren_lty xi_ty))
    (ren_lty (funcomp zeta_ty xi_ty)).
Proof.
exact (fun s => compRenRen_lty xi_ty zeta_ty _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_lty (xi_ty : nat -> nat) (tau_ty : nat -> ty) (s : lty) :
  subst_lty tau_ty (ren_lty xi_ty s) = subst_lty (funcomp tau_ty xi_ty) s.
Proof.
exact (compRenSubst_lty xi_ty tau_ty _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_lty_pointwise (xi_ty : nat -> nat) (tau_ty : nat -> ty) :
  pointwise_relation _ eq (funcomp (subst_lty tau_ty) (ren_lty xi_ty))
    (subst_lty (funcomp tau_ty xi_ty)).
Proof.
exact (fun s => compRenSubst_lty xi_ty tau_ty _ (fun n => eq_refl) s).
Qed.

Lemma substRen_lty (sigma_ty : nat -> ty) (zeta_ty : nat -> nat) (s : lty) :
  ren_lty zeta_ty (subst_lty sigma_ty s) =
  subst_lty (funcomp (ren_ty zeta_ty) sigma_ty) s.
Proof.
exact (compSubstRen_lty sigma_ty zeta_ty _ (fun n => eq_refl) s).
Qed.

Lemma substRen_lty_pointwise (sigma_ty : nat -> ty) (zeta_ty : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_lty zeta_ty) (subst_lty sigma_ty))
    (subst_lty (funcomp (ren_ty zeta_ty) sigma_ty)).
Proof.
exact (fun s => compSubstRen_lty sigma_ty zeta_ty _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_lty (sigma_ty : nat -> ty) (tau_ty : nat -> ty) (s : lty) :
  subst_lty tau_ty (subst_lty sigma_ty s) =
  subst_lty (funcomp (subst_ty tau_ty) sigma_ty) s.
Proof.
exact (compSubstSubst_lty sigma_ty tau_ty _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_lty_pointwise (sigma_ty : nat -> ty) (tau_ty : nat -> ty) :
  pointwise_relation _ eq (funcomp (subst_lty tau_ty) (subst_lty sigma_ty))
    (subst_lty (funcomp (subst_ty tau_ty) sigma_ty)).
Proof.
exact (fun s => compSubstSubst_lty sigma_ty tau_ty _ (fun n => eq_refl) s).
Qed.

Fixpoint rinst_inst_lty (xi_ty : nat -> nat) (sigma_ty : nat -> ty)
(Eq_ty : forall x, funcomp (var_ty) xi_ty x = sigma_ty x) (s : lty) {struct
 s} : ren_lty xi_ty s = subst_lty sigma_ty s :=
  match s with
  | LProp => congr_LProp
  | LArrT s0 s1 =>
      congr_LArrT (rinst_inst_ty xi_ty sigma_ty Eq_ty s0)
        (rinst_inst_lty xi_ty sigma_ty Eq_ty s1)
  | LArrL s0 s1 =>
      congr_LArrL (rinst_inst_lty xi_ty sigma_ty Eq_ty s0)
        (rinst_inst_lty xi_ty sigma_ty Eq_ty s1)
  end.

Lemma rinstInst'_lty (xi_ty : nat -> nat) (s : lty) :
  ren_lty xi_ty s = subst_lty (funcomp (var_ty) xi_ty) s.
Proof.
exact (rinst_inst_lty xi_ty _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_lty_pointwise (xi_ty : nat -> nat) :
  pointwise_relation _ eq (ren_lty xi_ty)
    (subst_lty (funcomp (var_ty) xi_ty)).
Proof.
exact (fun s => rinst_inst_lty xi_ty _ (fun n => eq_refl) s).
Qed.

Lemma instId'_lty (s : lty) : subst_lty (var_ty) s = s.
Proof.
exact (idSubst_lty (var_ty) (fun n => eq_refl) s).
Qed.

Lemma instId'_lty_pointwise : pointwise_relation _ eq (subst_lty (var_ty)) id.
Proof.
exact (fun s => idSubst_lty (var_ty) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_lty (s : lty) : ren_lty id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_lty s) (rinstInst'_lty id s)).
Qed.

Lemma rinstId'_lty_pointwise : pointwise_relation _ eq (@ren_lty id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_lty s) (rinstInst'_lty id s)).
Qed.

Inductive ltm : Type :=
  | var_ltm : nat -> ltm
  | LLamT : ty -> ltm -> ltm
  | LAppT : ltm -> tm -> ltm
  | LLamL : lty -> ltm -> ltm
  | LAppL : ltm -> ltm -> ltm
  | PEq : ty -> tm -> tm -> ltm
  | PImp : ltm -> ltm -> ltm
  | PAllV : ty -> ltm -> ltm
  | PAllL : lty -> ltm -> ltm
  | PAllT : ltm -> ltm.

Lemma congr_LLamT {s0 : ty} {s1 : ltm} {t0 : ty} {t1 : ltm} (H0 : s0 = t0)
  (H1 : s1 = t1) : LLamT s0 s1 = LLamT t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => LLamT x s1) H0))
         (ap (fun x => LLamT t0 x) H1)).
Qed.

Lemma congr_LAppT {s0 : ltm} {s1 : tm} {t0 : ltm} {t1 : tm} (H0 : s0 = t0)
  (H1 : s1 = t1) : LAppT s0 s1 = LAppT t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => LAppT x s1) H0))
         (ap (fun x => LAppT t0 x) H1)).
Qed.

Lemma congr_LLamL {s0 : lty} {s1 : ltm} {t0 : lty} {t1 : ltm} (H0 : s0 = t0)
  (H1 : s1 = t1) : LLamL s0 s1 = LLamL t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => LLamL x s1) H0))
         (ap (fun x => LLamL t0 x) H1)).
Qed.

Lemma congr_LAppL {s0 : ltm} {s1 : ltm} {t0 : ltm} {t1 : ltm} (H0 : s0 = t0)
  (H1 : s1 = t1) : LAppL s0 s1 = LAppL t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => LAppL x s1) H0))
         (ap (fun x => LAppL t0 x) H1)).
Qed.

Lemma congr_PEq {s0 : ty} {s1 : tm} {s2 : tm} {t0 : ty} {t1 : tm} {t2 : tm}
  (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) : PEq s0 s1 s2 = PEq t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => PEq x s1 s2) H0))
            (ap (fun x => PEq t0 x s2) H1)) (ap (fun x => PEq t0 t1 x) H2)).
Qed.

Lemma congr_PImp {s0 : ltm} {s1 : ltm} {t0 : ltm} {t1 : ltm} (H0 : s0 = t0)
  (H1 : s1 = t1) : PImp s0 s1 = PImp t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => PImp x s1) H0))
         (ap (fun x => PImp t0 x) H1)).
Qed.

Lemma congr_PAllV {s0 : ty} {s1 : ltm} {t0 : ty} {t1 : ltm} (H0 : s0 = t0)
  (H1 : s1 = t1) : PAllV s0 s1 = PAllV t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => PAllV x s1) H0))
         (ap (fun x => PAllV t0 x) H1)).
Qed.

Lemma congr_PAllL {s0 : lty} {s1 : ltm} {t0 : lty} {t1 : ltm} (H0 : s0 = t0)
  (H1 : s1 = t1) : PAllL s0 s1 = PAllL t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => PAllL x s1) H0))
         (ap (fun x => PAllL t0 x) H1)).
Qed.

Lemma congr_PAllT {s0 : ltm} {t0 : ltm} (H0 : s0 = t0) : PAllT s0 = PAllT t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => PAllT x) H0)).
Qed.

Lemma upRen_ty_ltm (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_tm_ltm (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_ltm_ty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_ltm_tm (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_ltm_ltm (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_ltm (xi_ty : nat -> nat) (xi_tm : nat -> nat)
(xi_ltm : nat -> nat) (s : ltm) {struct s} : ltm :=
  match s with
  | var_ltm s0 => var_ltm (xi_ltm s0)
  | LLamT s0 s1 =>
      LLamT (ren_ty xi_ty s0)
        (ren_ltm (upRen_tm_ty xi_ty) (upRen_tm_tm xi_tm)
           (upRen_tm_ltm xi_ltm) s1)
  | LAppT s0 s1 =>
      LAppT (ren_ltm xi_ty xi_tm xi_ltm s0) (ren_tm xi_ty xi_tm s1)
  | LLamL s0 s1 =>
      LLamL (ren_lty xi_ty s0)
        (ren_ltm (upRen_ltm_ty xi_ty) (upRen_ltm_tm xi_tm)
           (upRen_ltm_ltm xi_ltm) s1)
  | LAppL s0 s1 =>
      LAppL (ren_ltm xi_ty xi_tm xi_ltm s0) (ren_ltm xi_ty xi_tm xi_ltm s1)
  | PEq s0 s1 s2 =>
      PEq (ren_ty xi_ty s0) (ren_tm xi_ty xi_tm s1) (ren_tm xi_ty xi_tm s2)
  | PImp s0 s1 =>
      PImp (ren_ltm xi_ty xi_tm xi_ltm s0) (ren_ltm xi_ty xi_tm xi_ltm s1)
  | PAllV s0 s1 =>
      PAllV (ren_ty xi_ty s0)
        (ren_ltm (upRen_tm_ty xi_ty) (upRen_tm_tm xi_tm)
           (upRen_tm_ltm xi_ltm) s1)
  | PAllL s0 s1 =>
      PAllL (ren_lty xi_ty s0)
        (ren_ltm (upRen_ltm_ty xi_ty) (upRen_ltm_tm xi_tm)
           (upRen_ltm_ltm xi_ltm) s1)
  | PAllT s0 =>
      PAllT
        (ren_ltm (upRen_ty_ty xi_ty) (upRen_ty_tm xi_tm)
           (upRen_ty_ltm xi_ltm) s0)
  end.

Lemma up_ty_ltm (sigma : nat -> ltm) : nat -> ltm.
Proof.
exact (funcomp (ren_ltm shift id id) sigma).
Defined.

Lemma up_tm_ltm (sigma : nat -> ltm) : nat -> ltm.
Proof.
exact (funcomp (ren_ltm id shift id) sigma).
Defined.

Lemma up_ltm_ty (sigma : nat -> ty) : nat -> ty.
Proof.
exact (funcomp (ren_ty id) sigma).
Defined.

Lemma up_ltm_tm (sigma : nat -> tm) : nat -> tm.
Proof.
exact (funcomp (ren_tm id id) sigma).
Defined.

Lemma up_ltm_ltm (sigma : nat -> ltm) : nat -> ltm.
Proof.
exact (scons (var_ltm var_zero) (funcomp (ren_ltm id id shift) sigma)).
Defined.

Fixpoint subst_ltm (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
(sigma_ltm : nat -> ltm) (s : ltm) {struct s} : ltm :=
  match s with
  | var_ltm s0 => sigma_ltm s0
  | LLamT s0 s1 =>
      LLamT (subst_ty sigma_ty s0)
        (subst_ltm (up_tm_ty sigma_ty) (up_tm_tm sigma_tm)
           (up_tm_ltm sigma_ltm) s1)
  | LAppT s0 s1 =>
      LAppT (subst_ltm sigma_ty sigma_tm sigma_ltm s0)
        (subst_tm sigma_ty sigma_tm s1)
  | LLamL s0 s1 =>
      LLamL (subst_lty sigma_ty s0)
        (subst_ltm (up_ltm_ty sigma_ty) (up_ltm_tm sigma_tm)
           (up_ltm_ltm sigma_ltm) s1)
  | LAppL s0 s1 =>
      LAppL (subst_ltm sigma_ty sigma_tm sigma_ltm s0)
        (subst_ltm sigma_ty sigma_tm sigma_ltm s1)
  | PEq s0 s1 s2 =>
      PEq (subst_ty sigma_ty s0) (subst_tm sigma_ty sigma_tm s1)
        (subst_tm sigma_ty sigma_tm s2)
  | PImp s0 s1 =>
      PImp (subst_ltm sigma_ty sigma_tm sigma_ltm s0)
        (subst_ltm sigma_ty sigma_tm sigma_ltm s1)
  | PAllV s0 s1 =>
      PAllV (subst_ty sigma_ty s0)
        (subst_ltm (up_tm_ty sigma_ty) (up_tm_tm sigma_tm)
           (up_tm_ltm sigma_ltm) s1)
  | PAllL s0 s1 =>
      PAllL (subst_lty sigma_ty s0)
        (subst_ltm (up_ltm_ty sigma_ty) (up_ltm_tm sigma_tm)
           (up_ltm_ltm sigma_ltm) s1)
  | PAllT s0 =>
      PAllT
        (subst_ltm (up_ty_ty sigma_ty) (up_ty_tm sigma_tm)
           (up_ty_ltm sigma_ltm) s0)
  end.

Lemma upId_ty_ltm (sigma : nat -> ltm) (Eq : forall x, sigma x = var_ltm x) :
  forall x, up_ty_ltm sigma x = var_ltm x.
Proof.
exact (fun n => ap (ren_ltm shift id id) (Eq n)).
Qed.

Lemma upId_tm_ltm (sigma : nat -> ltm) (Eq : forall x, sigma x = var_ltm x) :
  forall x, up_tm_ltm sigma x = var_ltm x.
Proof.
exact (fun n => ap (ren_ltm id shift id) (Eq n)).
Qed.

Lemma upId_ltm_ty (sigma : nat -> ty) (Eq : forall x, sigma x = var_ty x) :
  forall x, up_ltm_ty sigma x = var_ty x.
Proof.
exact (fun n => ap (ren_ty id) (Eq n)).
Qed.

Lemma upId_ltm_tm (sigma : nat -> tm) (Eq : forall x, sigma x = var_tm x) :
  forall x, up_ltm_tm sigma x = var_tm x.
Proof.
exact (fun n => ap (ren_tm id id) (Eq n)).
Qed.

Lemma upId_ltm_ltm (sigma : nat -> ltm) (Eq : forall x, sigma x = var_ltm x)
  : forall x, up_ltm_ltm sigma x = var_ltm x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_ltm id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_ltm (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
(sigma_ltm : nat -> ltm) (Eq_ty : forall x, sigma_ty x = var_ty x)
(Eq_tm : forall x, sigma_tm x = var_tm x)
(Eq_ltm : forall x, sigma_ltm x = var_ltm x) (s : ltm) {struct s} :
subst_ltm sigma_ty sigma_tm sigma_ltm s = s :=
  match s with
  | var_ltm s0 => Eq_ltm s0
  | LLamT s0 s1 =>
      congr_LLamT (idSubst_ty sigma_ty Eq_ty s0)
        (idSubst_ltm (up_tm_ty sigma_ty) (up_tm_tm sigma_tm)
           (up_tm_ltm sigma_ltm) (upId_tm_ty _ Eq_ty) (upId_tm_tm _ Eq_tm)
           (upId_tm_ltm _ Eq_ltm) s1)
  | LAppT s0 s1 =>
      congr_LAppT
        (idSubst_ltm sigma_ty sigma_tm sigma_ltm Eq_ty Eq_tm Eq_ltm s0)
        (idSubst_tm sigma_ty sigma_tm Eq_ty Eq_tm s1)
  | LLamL s0 s1 =>
      congr_LLamL (idSubst_lty sigma_ty Eq_ty s0)
        (idSubst_ltm (up_ltm_ty sigma_ty) (up_ltm_tm sigma_tm)
           (up_ltm_ltm sigma_ltm) (upId_ltm_ty _ Eq_ty) (upId_ltm_tm _ Eq_tm)
           (upId_ltm_ltm _ Eq_ltm) s1)
  | LAppL s0 s1 =>
      congr_LAppL
        (idSubst_ltm sigma_ty sigma_tm sigma_ltm Eq_ty Eq_tm Eq_ltm s0)
        (idSubst_ltm sigma_ty sigma_tm sigma_ltm Eq_ty Eq_tm Eq_ltm s1)
  | PEq s0 s1 s2 =>
      congr_PEq (idSubst_ty sigma_ty Eq_ty s0)
        (idSubst_tm sigma_ty sigma_tm Eq_ty Eq_tm s1)
        (idSubst_tm sigma_ty sigma_tm Eq_ty Eq_tm s2)
  | PImp s0 s1 =>
      congr_PImp
        (idSubst_ltm sigma_ty sigma_tm sigma_ltm Eq_ty Eq_tm Eq_ltm s0)
        (idSubst_ltm sigma_ty sigma_tm sigma_ltm Eq_ty Eq_tm Eq_ltm s1)
  | PAllV s0 s1 =>
      congr_PAllV (idSubst_ty sigma_ty Eq_ty s0)
        (idSubst_ltm (up_tm_ty sigma_ty) (up_tm_tm sigma_tm)
           (up_tm_ltm sigma_ltm) (upId_tm_ty _ Eq_ty) (upId_tm_tm _ Eq_tm)
           (upId_tm_ltm _ Eq_ltm) s1)
  | PAllL s0 s1 =>
      congr_PAllL (idSubst_lty sigma_ty Eq_ty s0)
        (idSubst_ltm (up_ltm_ty sigma_ty) (up_ltm_tm sigma_tm)
           (up_ltm_ltm sigma_ltm) (upId_ltm_ty _ Eq_ty) (upId_ltm_tm _ Eq_tm)
           (upId_ltm_ltm _ Eq_ltm) s1)
  | PAllT s0 =>
      congr_PAllT
        (idSubst_ltm (up_ty_ty sigma_ty) (up_ty_tm sigma_tm)
           (up_ty_ltm sigma_ltm) (upId_ty_ty _ Eq_ty) (upId_ty_tm _ Eq_tm)
           (upId_ty_ltm _ Eq_ltm) s0)
  end.

Lemma upExtRen_ty_ltm (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_ty_ltm xi x = upRen_ty_ltm zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_tm_ltm (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_tm_ltm xi x = upRen_tm_ltm zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_ltm_ty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_ltm_ty xi x = upRen_ltm_ty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_ltm_tm (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_ltm_tm xi x = upRen_ltm_tm zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_ltm_ltm (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_ltm_ltm xi x = upRen_ltm_ltm zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_ltm (xi_ty : nat -> nat) (xi_tm : nat -> nat)
(xi_ltm : nat -> nat) (zeta_ty : nat -> nat) (zeta_tm : nat -> nat)
(zeta_ltm : nat -> nat) (Eq_ty : forall x, xi_ty x = zeta_ty x)
(Eq_tm : forall x, xi_tm x = zeta_tm x)
(Eq_ltm : forall x, xi_ltm x = zeta_ltm x) (s : ltm) {struct s} :
ren_ltm xi_ty xi_tm xi_ltm s = ren_ltm zeta_ty zeta_tm zeta_ltm s :=
  match s with
  | var_ltm s0 => ap (var_ltm) (Eq_ltm s0)
  | LLamT s0 s1 =>
      congr_LLamT (extRen_ty xi_ty zeta_ty Eq_ty s0)
        (extRen_ltm (upRen_tm_ty xi_ty) (upRen_tm_tm xi_tm)
           (upRen_tm_ltm xi_ltm) (upRen_tm_ty zeta_ty) (upRen_tm_tm zeta_tm)
           (upRen_tm_ltm zeta_ltm) (upExtRen_tm_ty _ _ Eq_ty)
           (upExtRen_tm_tm _ _ Eq_tm) (upExtRen_tm_ltm _ _ Eq_ltm) s1)
  | LAppT s0 s1 =>
      congr_LAppT
        (extRen_ltm xi_ty xi_tm xi_ltm zeta_ty zeta_tm zeta_ltm Eq_ty Eq_tm
           Eq_ltm s0) (extRen_tm xi_ty xi_tm zeta_ty zeta_tm Eq_ty Eq_tm s1)
  | LLamL s0 s1 =>
      congr_LLamL (extRen_lty xi_ty zeta_ty Eq_ty s0)
        (extRen_ltm (upRen_ltm_ty xi_ty) (upRen_ltm_tm xi_tm)
           (upRen_ltm_ltm xi_ltm) (upRen_ltm_ty zeta_ty)
           (upRen_ltm_tm zeta_tm) (upRen_ltm_ltm zeta_ltm)
           (upExtRen_ltm_ty _ _ Eq_ty) (upExtRen_ltm_tm _ _ Eq_tm)
           (upExtRen_ltm_ltm _ _ Eq_ltm) s1)
  | LAppL s0 s1 =>
      congr_LAppL
        (extRen_ltm xi_ty xi_tm xi_ltm zeta_ty zeta_tm zeta_ltm Eq_ty Eq_tm
           Eq_ltm s0)
        (extRen_ltm xi_ty xi_tm xi_ltm zeta_ty zeta_tm zeta_ltm Eq_ty Eq_tm
           Eq_ltm s1)
  | PEq s0 s1 s2 =>
      congr_PEq (extRen_ty xi_ty zeta_ty Eq_ty s0)
        (extRen_tm xi_ty xi_tm zeta_ty zeta_tm Eq_ty Eq_tm s1)
        (extRen_tm xi_ty xi_tm zeta_ty zeta_tm Eq_ty Eq_tm s2)
  | PImp s0 s1 =>
      congr_PImp
        (extRen_ltm xi_ty xi_tm xi_ltm zeta_ty zeta_tm zeta_ltm Eq_ty Eq_tm
           Eq_ltm s0)
        (extRen_ltm xi_ty xi_tm xi_ltm zeta_ty zeta_tm zeta_ltm Eq_ty Eq_tm
           Eq_ltm s1)
  | PAllV s0 s1 =>
      congr_PAllV (extRen_ty xi_ty zeta_ty Eq_ty s0)
        (extRen_ltm (upRen_tm_ty xi_ty) (upRen_tm_tm xi_tm)
           (upRen_tm_ltm xi_ltm) (upRen_tm_ty zeta_ty) (upRen_tm_tm zeta_tm)
           (upRen_tm_ltm zeta_ltm) (upExtRen_tm_ty _ _ Eq_ty)
           (upExtRen_tm_tm _ _ Eq_tm) (upExtRen_tm_ltm _ _ Eq_ltm) s1)
  | PAllL s0 s1 =>
      congr_PAllL (extRen_lty xi_ty zeta_ty Eq_ty s0)
        (extRen_ltm (upRen_ltm_ty xi_ty) (upRen_ltm_tm xi_tm)
           (upRen_ltm_ltm xi_ltm) (upRen_ltm_ty zeta_ty)
           (upRen_ltm_tm zeta_tm) (upRen_ltm_ltm zeta_ltm)
           (upExtRen_ltm_ty _ _ Eq_ty) (upExtRen_ltm_tm _ _ Eq_tm)
           (upExtRen_ltm_ltm _ _ Eq_ltm) s1)
  | PAllT s0 =>
      congr_PAllT
        (extRen_ltm (upRen_ty_ty xi_ty) (upRen_ty_tm xi_tm)
           (upRen_ty_ltm xi_ltm) (upRen_ty_ty zeta_ty) (upRen_ty_tm zeta_tm)
           (upRen_ty_ltm zeta_ltm) (upExtRen_ty_ty _ _ Eq_ty)
           (upExtRen_ty_tm _ _ Eq_tm) (upExtRen_ty_ltm _ _ Eq_ltm) s0)
  end.

Lemma upExt_ty_ltm (sigma : nat -> ltm) (tau : nat -> ltm)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_ty_ltm sigma x = up_ty_ltm tau x.
Proof.
exact (fun n => ap (ren_ltm shift id id) (Eq n)).
Qed.

Lemma upExt_tm_ltm (sigma : nat -> ltm) (tau : nat -> ltm)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_tm_ltm sigma x = up_tm_ltm tau x.
Proof.
exact (fun n => ap (ren_ltm id shift id) (Eq n)).
Qed.

Lemma upExt_ltm_ty (sigma : nat -> ty) (tau : nat -> ty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_ltm_ty sigma x = up_ltm_ty tau x.
Proof.
exact (fun n => ap (ren_ty id) (Eq n)).
Qed.

Lemma upExt_ltm_tm (sigma : nat -> tm) (tau : nat -> tm)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_ltm_tm sigma x = up_ltm_tm tau x.
Proof.
exact (fun n => ap (ren_tm id id) (Eq n)).
Qed.

Lemma upExt_ltm_ltm (sigma : nat -> ltm) (tau : nat -> ltm)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_ltm_ltm sigma x = up_ltm_ltm tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_ltm id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_ltm (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
(sigma_ltm : nat -> ltm) (tau_ty : nat -> ty) (tau_tm : nat -> tm)
(tau_ltm : nat -> ltm) (Eq_ty : forall x, sigma_ty x = tau_ty x)
(Eq_tm : forall x, sigma_tm x = tau_tm x)
(Eq_ltm : forall x, sigma_ltm x = tau_ltm x) (s : ltm) {struct s} :
subst_ltm sigma_ty sigma_tm sigma_ltm s = subst_ltm tau_ty tau_tm tau_ltm s
:=
  match s with
  | var_ltm s0 => Eq_ltm s0
  | LLamT s0 s1 =>
      congr_LLamT (ext_ty sigma_ty tau_ty Eq_ty s0)
        (ext_ltm (up_tm_ty sigma_ty) (up_tm_tm sigma_tm)
           (up_tm_ltm sigma_ltm) (up_tm_ty tau_ty) (up_tm_tm tau_tm)
           (up_tm_ltm tau_ltm) (upExt_tm_ty _ _ Eq_ty)
           (upExt_tm_tm _ _ Eq_tm) (upExt_tm_ltm _ _ Eq_ltm) s1)
  | LAppT s0 s1 =>
      congr_LAppT
        (ext_ltm sigma_ty sigma_tm sigma_ltm tau_ty tau_tm tau_ltm Eq_ty
           Eq_tm Eq_ltm s0)
        (ext_tm sigma_ty sigma_tm tau_ty tau_tm Eq_ty Eq_tm s1)
  | LLamL s0 s1 =>
      congr_LLamL (ext_lty sigma_ty tau_ty Eq_ty s0)
        (ext_ltm (up_ltm_ty sigma_ty) (up_ltm_tm sigma_tm)
           (up_ltm_ltm sigma_ltm) (up_ltm_ty tau_ty) (up_ltm_tm tau_tm)
           (up_ltm_ltm tau_ltm) (upExt_ltm_ty _ _ Eq_ty)
           (upExt_ltm_tm _ _ Eq_tm) (upExt_ltm_ltm _ _ Eq_ltm) s1)
  | LAppL s0 s1 =>
      congr_LAppL
        (ext_ltm sigma_ty sigma_tm sigma_ltm tau_ty tau_tm tau_ltm Eq_ty
           Eq_tm Eq_ltm s0)
        (ext_ltm sigma_ty sigma_tm sigma_ltm tau_ty tau_tm tau_ltm Eq_ty
           Eq_tm Eq_ltm s1)
  | PEq s0 s1 s2 =>
      congr_PEq (ext_ty sigma_ty tau_ty Eq_ty s0)
        (ext_tm sigma_ty sigma_tm tau_ty tau_tm Eq_ty Eq_tm s1)
        (ext_tm sigma_ty sigma_tm tau_ty tau_tm Eq_ty Eq_tm s2)
  | PImp s0 s1 =>
      congr_PImp
        (ext_ltm sigma_ty sigma_tm sigma_ltm tau_ty tau_tm tau_ltm Eq_ty
           Eq_tm Eq_ltm s0)
        (ext_ltm sigma_ty sigma_tm sigma_ltm tau_ty tau_tm tau_ltm Eq_ty
           Eq_tm Eq_ltm s1)
  | PAllV s0 s1 =>
      congr_PAllV (ext_ty sigma_ty tau_ty Eq_ty s0)
        (ext_ltm (up_tm_ty sigma_ty) (up_tm_tm sigma_tm)
           (up_tm_ltm sigma_ltm) (up_tm_ty tau_ty) (up_tm_tm tau_tm)
           (up_tm_ltm tau_ltm) (upExt_tm_ty _ _ Eq_ty)
           (upExt_tm_tm _ _ Eq_tm) (upExt_tm_ltm _ _ Eq_ltm) s1)
  | PAllL s0 s1 =>
      congr_PAllL (ext_lty sigma_ty tau_ty Eq_ty s0)
        (ext_ltm (up_ltm_ty sigma_ty) (up_ltm_tm sigma_tm)
           (up_ltm_ltm sigma_ltm) (up_ltm_ty tau_ty) (up_ltm_tm tau_tm)
           (up_ltm_ltm tau_ltm) (upExt_ltm_ty _ _ Eq_ty)
           (upExt_ltm_tm _ _ Eq_tm) (upExt_ltm_ltm _ _ Eq_ltm) s1)
  | PAllT s0 =>
      congr_PAllT
        (ext_ltm (up_ty_ty sigma_ty) (up_ty_tm sigma_tm)
           (up_ty_ltm sigma_ltm) (up_ty_ty tau_ty) (up_ty_tm tau_tm)
           (up_ty_ltm tau_ltm) (upExt_ty_ty _ _ Eq_ty)
           (upExt_ty_tm _ _ Eq_tm) (upExt_ty_ltm _ _ Eq_ltm) s0)
  end.

Lemma up_ren_ren_ty_ltm (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_ty_ltm zeta) (upRen_ty_ltm xi) x = upRen_ty_ltm rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_tm_ltm (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_tm_ltm zeta) (upRen_tm_ltm xi) x = upRen_tm_ltm rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_ltm_ty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_ltm_ty zeta) (upRen_ltm_ty xi) x = upRen_ltm_ty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_ltm_tm (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_ltm_tm zeta) (upRen_ltm_tm xi) x = upRen_ltm_tm rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_ltm_ltm (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_ltm_ltm zeta) (upRen_ltm_ltm xi) x = upRen_ltm_ltm rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_ltm (xi_ty : nat -> nat) (xi_tm : nat -> nat)
(xi_ltm : nat -> nat) (zeta_ty : nat -> nat) (zeta_tm : nat -> nat)
(zeta_ltm : nat -> nat) (rho_ty : nat -> nat) (rho_tm : nat -> nat)
(rho_ltm : nat -> nat) (Eq_ty : forall x, funcomp zeta_ty xi_ty x = rho_ty x)
(Eq_tm : forall x, funcomp zeta_tm xi_tm x = rho_tm x)
(Eq_ltm : forall x, funcomp zeta_ltm xi_ltm x = rho_ltm x) (s : ltm) {struct
 s} :
ren_ltm zeta_ty zeta_tm zeta_ltm (ren_ltm xi_ty xi_tm xi_ltm s) =
ren_ltm rho_ty rho_tm rho_ltm s :=
  match s with
  | var_ltm s0 => ap (var_ltm) (Eq_ltm s0)
  | LLamT s0 s1 =>
      congr_LLamT (compRenRen_ty xi_ty zeta_ty rho_ty Eq_ty s0)
        (compRenRen_ltm (upRen_tm_ty xi_ty) (upRen_tm_tm xi_tm)
           (upRen_tm_ltm xi_ltm) (upRen_tm_ty zeta_ty) (upRen_tm_tm zeta_tm)
           (upRen_tm_ltm zeta_ltm) (upRen_tm_ty rho_ty) (upRen_tm_tm rho_tm)
           (upRen_tm_ltm rho_ltm) Eq_ty (up_ren_ren _ _ _ Eq_tm) Eq_ltm s1)
  | LAppT s0 s1 =>
      congr_LAppT
        (compRenRen_ltm xi_ty xi_tm xi_ltm zeta_ty zeta_tm zeta_ltm rho_ty
           rho_tm rho_ltm Eq_ty Eq_tm Eq_ltm s0)
        (compRenRen_tm xi_ty xi_tm zeta_ty zeta_tm rho_ty rho_tm Eq_ty Eq_tm
           s1)
  | LLamL s0 s1 =>
      congr_LLamL (compRenRen_lty xi_ty zeta_ty rho_ty Eq_ty s0)
        (compRenRen_ltm (upRen_ltm_ty xi_ty) (upRen_ltm_tm xi_tm)
           (upRen_ltm_ltm xi_ltm) (upRen_ltm_ty zeta_ty)
           (upRen_ltm_tm zeta_tm) (upRen_ltm_ltm zeta_ltm)
           (upRen_ltm_ty rho_ty) (upRen_ltm_tm rho_tm)
           (upRen_ltm_ltm rho_ltm) Eq_ty Eq_tm (up_ren_ren _ _ _ Eq_ltm) s1)
  | LAppL s0 s1 =>
      congr_LAppL
        (compRenRen_ltm xi_ty xi_tm xi_ltm zeta_ty zeta_tm zeta_ltm rho_ty
           rho_tm rho_ltm Eq_ty Eq_tm Eq_ltm s0)
        (compRenRen_ltm xi_ty xi_tm xi_ltm zeta_ty zeta_tm zeta_ltm rho_ty
           rho_tm rho_ltm Eq_ty Eq_tm Eq_ltm s1)
  | PEq s0 s1 s2 =>
      congr_PEq (compRenRen_ty xi_ty zeta_ty rho_ty Eq_ty s0)
        (compRenRen_tm xi_ty xi_tm zeta_ty zeta_tm rho_ty rho_tm Eq_ty Eq_tm
           s1)
        (compRenRen_tm xi_ty xi_tm zeta_ty zeta_tm rho_ty rho_tm Eq_ty Eq_tm
           s2)
  | PImp s0 s1 =>
      congr_PImp
        (compRenRen_ltm xi_ty xi_tm xi_ltm zeta_ty zeta_tm zeta_ltm rho_ty
           rho_tm rho_ltm Eq_ty Eq_tm Eq_ltm s0)
        (compRenRen_ltm xi_ty xi_tm xi_ltm zeta_ty zeta_tm zeta_ltm rho_ty
           rho_tm rho_ltm Eq_ty Eq_tm Eq_ltm s1)
  | PAllV s0 s1 =>
      congr_PAllV (compRenRen_ty xi_ty zeta_ty rho_ty Eq_ty s0)
        (compRenRen_ltm (upRen_tm_ty xi_ty) (upRen_tm_tm xi_tm)
           (upRen_tm_ltm xi_ltm) (upRen_tm_ty zeta_ty) (upRen_tm_tm zeta_tm)
           (upRen_tm_ltm zeta_ltm) (upRen_tm_ty rho_ty) (upRen_tm_tm rho_tm)
           (upRen_tm_ltm rho_ltm) Eq_ty (up_ren_ren _ _ _ Eq_tm) Eq_ltm s1)
  | PAllL s0 s1 =>
      congr_PAllL (compRenRen_lty xi_ty zeta_ty rho_ty Eq_ty s0)
        (compRenRen_ltm (upRen_ltm_ty xi_ty) (upRen_ltm_tm xi_tm)
           (upRen_ltm_ltm xi_ltm) (upRen_ltm_ty zeta_ty)
           (upRen_ltm_tm zeta_tm) (upRen_ltm_ltm zeta_ltm)
           (upRen_ltm_ty rho_ty) (upRen_ltm_tm rho_tm)
           (upRen_ltm_ltm rho_ltm) Eq_ty Eq_tm (up_ren_ren _ _ _ Eq_ltm) s1)
  | PAllT s0 =>
      congr_PAllT
        (compRenRen_ltm (upRen_ty_ty xi_ty) (upRen_ty_tm xi_tm)
           (upRen_ty_ltm xi_ltm) (upRen_ty_ty zeta_ty) (upRen_ty_tm zeta_tm)
           (upRen_ty_ltm zeta_ltm) (upRen_ty_ty rho_ty) (upRen_ty_tm rho_tm)
           (upRen_ty_ltm rho_ltm) (up_ren_ren _ _ _ Eq_ty) Eq_tm Eq_ltm s0)
  end.

Lemma up_ren_subst_ty_ltm (xi : nat -> nat) (tau : nat -> ltm)
  (theta : nat -> ltm) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_ty_ltm tau) (upRen_ty_ltm xi) x = up_ty_ltm theta x.
Proof.
exact (fun n => ap (ren_ltm shift id id) (Eq n)).
Qed.

Lemma up_ren_subst_tm_ltm (xi : nat -> nat) (tau : nat -> ltm)
  (theta : nat -> ltm) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_tm_ltm tau) (upRen_tm_ltm xi) x = up_tm_ltm theta x.
Proof.
exact (fun n => ap (ren_ltm id shift id) (Eq n)).
Qed.

Lemma up_ren_subst_ltm_ty (xi : nat -> nat) (tau : nat -> ty)
  (theta : nat -> ty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_ltm_ty tau) (upRen_ltm_ty xi) x = up_ltm_ty theta x.
Proof.
exact (fun n => ap (ren_ty id) (Eq n)).
Qed.

Lemma up_ren_subst_ltm_tm (xi : nat -> nat) (tau : nat -> tm)
  (theta : nat -> tm) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_ltm_tm tau) (upRen_ltm_tm xi) x = up_ltm_tm theta x.
Proof.
exact (fun n => ap (ren_tm id id) (Eq n)).
Qed.

Lemma up_ren_subst_ltm_ltm (xi : nat -> nat) (tau : nat -> ltm)
  (theta : nat -> ltm) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_ltm_ltm tau) (upRen_ltm_ltm xi) x = up_ltm_ltm theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_ltm id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_ltm (xi_ty : nat -> nat) (xi_tm : nat -> nat)
(xi_ltm : nat -> nat) (tau_ty : nat -> ty) (tau_tm : nat -> tm)
(tau_ltm : nat -> ltm) (theta_ty : nat -> ty) (theta_tm : nat -> tm)
(theta_ltm : nat -> ltm)
(Eq_ty : forall x, funcomp tau_ty xi_ty x = theta_ty x)
(Eq_tm : forall x, funcomp tau_tm xi_tm x = theta_tm x)
(Eq_ltm : forall x, funcomp tau_ltm xi_ltm x = theta_ltm x) (s : ltm) {struct
 s} :
subst_ltm tau_ty tau_tm tau_ltm (ren_ltm xi_ty xi_tm xi_ltm s) =
subst_ltm theta_ty theta_tm theta_ltm s :=
  match s with
  | var_ltm s0 => Eq_ltm s0
  | LLamT s0 s1 =>
      congr_LLamT (compRenSubst_ty xi_ty tau_ty theta_ty Eq_ty s0)
        (compRenSubst_ltm (upRen_tm_ty xi_ty) (upRen_tm_tm xi_tm)
           (upRen_tm_ltm xi_ltm) (up_tm_ty tau_ty) (up_tm_tm tau_tm)
           (up_tm_ltm tau_ltm) (up_tm_ty theta_ty) (up_tm_tm theta_tm)
           (up_tm_ltm theta_ltm) (up_ren_subst_tm_ty _ _ _ Eq_ty)
           (up_ren_subst_tm_tm _ _ _ Eq_tm)
           (up_ren_subst_tm_ltm _ _ _ Eq_ltm) s1)
  | LAppT s0 s1 =>
      congr_LAppT
        (compRenSubst_ltm xi_ty xi_tm xi_ltm tau_ty tau_tm tau_ltm theta_ty
           theta_tm theta_ltm Eq_ty Eq_tm Eq_ltm s0)
        (compRenSubst_tm xi_ty xi_tm tau_ty tau_tm theta_ty theta_tm Eq_ty
           Eq_tm s1)
  | LLamL s0 s1 =>
      congr_LLamL (compRenSubst_lty xi_ty tau_ty theta_ty Eq_ty s0)
        (compRenSubst_ltm (upRen_ltm_ty xi_ty) (upRen_ltm_tm xi_tm)
           (upRen_ltm_ltm xi_ltm) (up_ltm_ty tau_ty) (up_ltm_tm tau_tm)
           (up_ltm_ltm tau_ltm) (up_ltm_ty theta_ty) (up_ltm_tm theta_tm)
           (up_ltm_ltm theta_ltm) (up_ren_subst_ltm_ty _ _ _ Eq_ty)
           (up_ren_subst_ltm_tm _ _ _ Eq_tm)
           (up_ren_subst_ltm_ltm _ _ _ Eq_ltm) s1)
  | LAppL s0 s1 =>
      congr_LAppL
        (compRenSubst_ltm xi_ty xi_tm xi_ltm tau_ty tau_tm tau_ltm theta_ty
           theta_tm theta_ltm Eq_ty Eq_tm Eq_ltm s0)
        (compRenSubst_ltm xi_ty xi_tm xi_ltm tau_ty tau_tm tau_ltm theta_ty
           theta_tm theta_ltm Eq_ty Eq_tm Eq_ltm s1)
  | PEq s0 s1 s2 =>
      congr_PEq (compRenSubst_ty xi_ty tau_ty theta_ty Eq_ty s0)
        (compRenSubst_tm xi_ty xi_tm tau_ty tau_tm theta_ty theta_tm Eq_ty
           Eq_tm s1)
        (compRenSubst_tm xi_ty xi_tm tau_ty tau_tm theta_ty theta_tm Eq_ty
           Eq_tm s2)
  | PImp s0 s1 =>
      congr_PImp
        (compRenSubst_ltm xi_ty xi_tm xi_ltm tau_ty tau_tm tau_ltm theta_ty
           theta_tm theta_ltm Eq_ty Eq_tm Eq_ltm s0)
        (compRenSubst_ltm xi_ty xi_tm xi_ltm tau_ty tau_tm tau_ltm theta_ty
           theta_tm theta_ltm Eq_ty Eq_tm Eq_ltm s1)
  | PAllV s0 s1 =>
      congr_PAllV (compRenSubst_ty xi_ty tau_ty theta_ty Eq_ty s0)
        (compRenSubst_ltm (upRen_tm_ty xi_ty) (upRen_tm_tm xi_tm)
           (upRen_tm_ltm xi_ltm) (up_tm_ty tau_ty) (up_tm_tm tau_tm)
           (up_tm_ltm tau_ltm) (up_tm_ty theta_ty) (up_tm_tm theta_tm)
           (up_tm_ltm theta_ltm) (up_ren_subst_tm_ty _ _ _ Eq_ty)
           (up_ren_subst_tm_tm _ _ _ Eq_tm)
           (up_ren_subst_tm_ltm _ _ _ Eq_ltm) s1)
  | PAllL s0 s1 =>
      congr_PAllL (compRenSubst_lty xi_ty tau_ty theta_ty Eq_ty s0)
        (compRenSubst_ltm (upRen_ltm_ty xi_ty) (upRen_ltm_tm xi_tm)
           (upRen_ltm_ltm xi_ltm) (up_ltm_ty tau_ty) (up_ltm_tm tau_tm)
           (up_ltm_ltm tau_ltm) (up_ltm_ty theta_ty) (up_ltm_tm theta_tm)
           (up_ltm_ltm theta_ltm) (up_ren_subst_ltm_ty _ _ _ Eq_ty)
           (up_ren_subst_ltm_tm _ _ _ Eq_tm)
           (up_ren_subst_ltm_ltm _ _ _ Eq_ltm) s1)
  | PAllT s0 =>
      congr_PAllT
        (compRenSubst_ltm (upRen_ty_ty xi_ty) (upRen_ty_tm xi_tm)
           (upRen_ty_ltm xi_ltm) (up_ty_ty tau_ty) (up_ty_tm tau_tm)
           (up_ty_ltm tau_ltm) (up_ty_ty theta_ty) (up_ty_tm theta_tm)
           (up_ty_ltm theta_ltm) (up_ren_subst_ty_ty _ _ _ Eq_ty)
           (up_ren_subst_ty_tm _ _ _ Eq_tm)
           (up_ren_subst_ty_ltm _ _ _ Eq_ltm) s0)
  end.

Lemma up_subst_ren_ty_ltm (sigma : nat -> ltm) (zeta_ty : nat -> nat)
  (zeta_tm : nat -> nat) (zeta_ltm : nat -> nat) (theta : nat -> ltm)
  (Eq : forall x,
        funcomp (ren_ltm zeta_ty zeta_tm zeta_ltm) sigma x = theta x) :
  forall x,
  funcomp
    (ren_ltm (upRen_ty_ty zeta_ty) (upRen_ty_tm zeta_tm)
       (upRen_ty_ltm zeta_ltm)) (up_ty_ltm sigma) x = up_ty_ltm theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_ltm shift id id (upRen_ty_ty zeta_ty)
            (upRen_ty_tm zeta_tm) (upRen_ty_ltm zeta_ltm)
            (funcomp shift zeta_ty) (funcomp id zeta_tm)
            (funcomp id zeta_ltm) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_ltm zeta_ty zeta_tm zeta_ltm shift id id
                  (funcomp shift zeta_ty) (funcomp id zeta_tm)
                  (funcomp id zeta_ltm) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_ltm shift id id) (Eq n)))).
Qed.

Lemma up_subst_ren_tm_ltm (sigma : nat -> ltm) (zeta_ty : nat -> nat)
  (zeta_tm : nat -> nat) (zeta_ltm : nat -> nat) (theta : nat -> ltm)
  (Eq : forall x,
        funcomp (ren_ltm zeta_ty zeta_tm zeta_ltm) sigma x = theta x) :
  forall x,
  funcomp
    (ren_ltm (upRen_tm_ty zeta_ty) (upRen_tm_tm zeta_tm)
       (upRen_tm_ltm zeta_ltm)) (up_tm_ltm sigma) x = up_tm_ltm theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_ltm id shift id (upRen_tm_ty zeta_ty)
            (upRen_tm_tm zeta_tm) (upRen_tm_ltm zeta_ltm)
            (funcomp id zeta_ty) (funcomp shift zeta_tm)
            (funcomp id zeta_ltm) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_ltm zeta_ty zeta_tm zeta_ltm id shift id
                  (funcomp id zeta_ty) (funcomp shift zeta_tm)
                  (funcomp id zeta_ltm) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_ltm id shift id) (Eq n)))).
Qed.

Lemma up_subst_ren_ltm_ty (sigma : nat -> ty) (zeta_ty : nat -> nat)
  (theta : nat -> ty)
  (Eq : forall x, funcomp (ren_ty zeta_ty) sigma x = theta x) :
  forall x,
  funcomp (ren_ty (upRen_ltm_ty zeta_ty)) (up_ltm_ty sigma) x =
  up_ltm_ty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_ty id (upRen_ltm_ty zeta_ty) (funcomp id zeta_ty)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_ty zeta_ty id (funcomp id zeta_ty)
                  (fun x => eq_refl) (sigma n))) (ap (ren_ty id) (Eq n)))).
Qed.

Lemma up_subst_ren_ltm_tm (sigma : nat -> tm) (zeta_ty : nat -> nat)
  (zeta_tm : nat -> nat) (theta : nat -> tm)
  (Eq : forall x, funcomp (ren_tm zeta_ty zeta_tm) sigma x = theta x) :
  forall x,
  funcomp (ren_tm (upRen_ltm_ty zeta_ty) (upRen_ltm_tm zeta_tm))
    (up_ltm_tm sigma) x = up_ltm_tm theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_tm id id (upRen_ltm_ty zeta_ty) (upRen_ltm_tm zeta_tm)
            (funcomp id zeta_ty) (funcomp id zeta_tm) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_tm zeta_ty zeta_tm id id (funcomp id zeta_ty)
                  (funcomp id zeta_tm) (fun x => eq_refl) (fun x => eq_refl)
                  (sigma n))) (ap (ren_tm id id) (Eq n)))).
Qed.

Lemma up_subst_ren_ltm_ltm (sigma : nat -> ltm) (zeta_ty : nat -> nat)
  (zeta_tm : nat -> nat) (zeta_ltm : nat -> nat) (theta : nat -> ltm)
  (Eq : forall x,
        funcomp (ren_ltm zeta_ty zeta_tm zeta_ltm) sigma x = theta x) :
  forall x,
  funcomp
    (ren_ltm (upRen_ltm_ty zeta_ty) (upRen_ltm_tm zeta_tm)
       (upRen_ltm_ltm zeta_ltm)) (up_ltm_ltm sigma) x = up_ltm_ltm theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_ltm id id shift (upRen_ltm_ty zeta_ty)
                (upRen_ltm_tm zeta_tm) (upRen_ltm_ltm zeta_ltm)
                (funcomp id zeta_ty) (funcomp id zeta_tm)
                (funcomp shift zeta_ltm) (fun x => eq_refl)
                (fun x => eq_refl) (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_ltm zeta_ty zeta_tm zeta_ltm id id shift
                      (funcomp id zeta_ty) (funcomp id zeta_tm)
                      (funcomp shift zeta_ltm) (fun x => eq_refl)
                      (fun x => eq_refl) (fun x => eq_refl) (sigma n')))
                (ap (ren_ltm id id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_ltm (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
(sigma_ltm : nat -> ltm) (zeta_ty : nat -> nat) (zeta_tm : nat -> nat)
(zeta_ltm : nat -> nat) (theta_ty : nat -> ty) (theta_tm : nat -> tm)
(theta_ltm : nat -> ltm)
(Eq_ty : forall x, funcomp (ren_ty zeta_ty) sigma_ty x = theta_ty x)
(Eq_tm : forall x, funcomp (ren_tm zeta_ty zeta_tm) sigma_tm x = theta_tm x)
(Eq_ltm : forall x,
          funcomp (ren_ltm zeta_ty zeta_tm zeta_ltm) sigma_ltm x =
          theta_ltm x) (s : ltm) {struct s} :
ren_ltm zeta_ty zeta_tm zeta_ltm (subst_ltm sigma_ty sigma_tm sigma_ltm s) =
subst_ltm theta_ty theta_tm theta_ltm s :=
  match s with
  | var_ltm s0 => Eq_ltm s0
  | LLamT s0 s1 =>
      congr_LLamT (compSubstRen_ty sigma_ty zeta_ty theta_ty Eq_ty s0)
        (compSubstRen_ltm (up_tm_ty sigma_ty) (up_tm_tm sigma_tm)
           (up_tm_ltm sigma_ltm) (upRen_tm_ty zeta_ty) (upRen_tm_tm zeta_tm)
           (upRen_tm_ltm zeta_ltm) (up_tm_ty theta_ty) (up_tm_tm theta_tm)
           (up_tm_ltm theta_ltm) (up_subst_ren_tm_ty _ _ _ Eq_ty)
           (up_subst_ren_tm_tm _ _ _ _ Eq_tm)
           (up_subst_ren_tm_ltm _ _ _ _ _ Eq_ltm) s1)
  | LAppT s0 s1 =>
      congr_LAppT
        (compSubstRen_ltm sigma_ty sigma_tm sigma_ltm zeta_ty zeta_tm
           zeta_ltm theta_ty theta_tm theta_ltm Eq_ty Eq_tm Eq_ltm s0)
        (compSubstRen_tm sigma_ty sigma_tm zeta_ty zeta_tm theta_ty theta_tm
           Eq_ty Eq_tm s1)
  | LLamL s0 s1 =>
      congr_LLamL (compSubstRen_lty sigma_ty zeta_ty theta_ty Eq_ty s0)
        (compSubstRen_ltm (up_ltm_ty sigma_ty) (up_ltm_tm sigma_tm)
           (up_ltm_ltm sigma_ltm) (upRen_ltm_ty zeta_ty)
           (upRen_ltm_tm zeta_tm) (upRen_ltm_ltm zeta_ltm)
           (up_ltm_ty theta_ty) (up_ltm_tm theta_tm) (up_ltm_ltm theta_ltm)
           (up_subst_ren_ltm_ty _ _ _ Eq_ty)
           (up_subst_ren_ltm_tm _ _ _ _ Eq_tm)
           (up_subst_ren_ltm_ltm _ _ _ _ _ Eq_ltm) s1)
  | LAppL s0 s1 =>
      congr_LAppL
        (compSubstRen_ltm sigma_ty sigma_tm sigma_ltm zeta_ty zeta_tm
           zeta_ltm theta_ty theta_tm theta_ltm Eq_ty Eq_tm Eq_ltm s0)
        (compSubstRen_ltm sigma_ty sigma_tm sigma_ltm zeta_ty zeta_tm
           zeta_ltm theta_ty theta_tm theta_ltm Eq_ty Eq_tm Eq_ltm s1)
  | PEq s0 s1 s2 =>
      congr_PEq (compSubstRen_ty sigma_ty zeta_ty theta_ty Eq_ty s0)
        (compSubstRen_tm sigma_ty sigma_tm zeta_ty zeta_tm theta_ty theta_tm
           Eq_ty Eq_tm s1)
        (compSubstRen_tm sigma_ty sigma_tm zeta_ty zeta_tm theta_ty theta_tm
           Eq_ty Eq_tm s2)
  | PImp s0 s1 =>
      congr_PImp
        (compSubstRen_ltm sigma_ty sigma_tm sigma_ltm zeta_ty zeta_tm
           zeta_ltm theta_ty theta_tm theta_ltm Eq_ty Eq_tm Eq_ltm s0)
        (compSubstRen_ltm sigma_ty sigma_tm sigma_ltm zeta_ty zeta_tm
           zeta_ltm theta_ty theta_tm theta_ltm Eq_ty Eq_tm Eq_ltm s1)
  | PAllV s0 s1 =>
      congr_PAllV (compSubstRen_ty sigma_ty zeta_ty theta_ty Eq_ty s0)
        (compSubstRen_ltm (up_tm_ty sigma_ty) (up_tm_tm sigma_tm)
           (up_tm_ltm sigma_ltm) (upRen_tm_ty zeta_ty) (upRen_tm_tm zeta_tm)
           (upRen_tm_ltm zeta_ltm) (up_tm_ty theta_ty) (up_tm_tm theta_tm)
           (up_tm_ltm theta_ltm) (up_subst_ren_tm_ty _ _ _ Eq_ty)
           (up_subst_ren_tm_tm _ _ _ _ Eq_tm)
           (up_subst_ren_tm_ltm _ _ _ _ _ Eq_ltm) s1)
  | PAllL s0 s1 =>
      congr_PAllL (compSubstRen_lty sigma_ty zeta_ty theta_ty Eq_ty s0)
        (compSubstRen_ltm (up_ltm_ty sigma_ty) (up_ltm_tm sigma_tm)
           (up_ltm_ltm sigma_ltm) (upRen_ltm_ty zeta_ty)
           (upRen_ltm_tm zeta_tm) (upRen_ltm_ltm zeta_ltm)
           (up_ltm_ty theta_ty) (up_ltm_tm theta_tm) (up_ltm_ltm theta_ltm)
           (up_subst_ren_ltm_ty _ _ _ Eq_ty)
           (up_subst_ren_ltm_tm _ _ _ _ Eq_tm)
           (up_subst_ren_ltm_ltm _ _ _ _ _ Eq_ltm) s1)
  | PAllT s0 =>
      congr_PAllT
        (compSubstRen_ltm (up_ty_ty sigma_ty) (up_ty_tm sigma_tm)
           (up_ty_ltm sigma_ltm) (upRen_ty_ty zeta_ty) (upRen_ty_tm zeta_tm)
           (upRen_ty_ltm zeta_ltm) (up_ty_ty theta_ty) (up_ty_tm theta_tm)
           (up_ty_ltm theta_ltm) (up_subst_ren_ty_ty _ _ _ Eq_ty)
           (up_subst_ren_ty_tm _ _ _ _ Eq_tm)
           (up_subst_ren_ty_ltm _ _ _ _ _ Eq_ltm) s0)
  end.

Lemma up_subst_subst_ty_ltm (sigma : nat -> ltm) (tau_ty : nat -> ty)
  (tau_tm : nat -> tm) (tau_ltm : nat -> ltm) (theta : nat -> ltm)
  (Eq : forall x, funcomp (subst_ltm tau_ty tau_tm tau_ltm) sigma x = theta x)
  :
  forall x,
  funcomp (subst_ltm (up_ty_ty tau_ty) (up_ty_tm tau_tm) (up_ty_ltm tau_ltm))
    (up_ty_ltm sigma) x = up_ty_ltm theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_ltm shift id id (up_ty_ty tau_ty) (up_ty_tm tau_tm)
            (up_ty_ltm tau_ltm) (funcomp (up_ty_ty tau_ty) shift)
            (funcomp (up_ty_tm tau_tm) id) (funcomp (up_ty_ltm tau_ltm) id)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_ltm tau_ty tau_tm tau_ltm shift id id
                  (funcomp (ren_ty shift) tau_ty)
                  (funcomp (ren_tm shift id) tau_tm)
                  (funcomp (ren_ltm shift id id) tau_ltm) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_ltm shift id id) (Eq n)))).
Qed.

Lemma up_subst_subst_tm_ltm (sigma : nat -> ltm) (tau_ty : nat -> ty)
  (tau_tm : nat -> tm) (tau_ltm : nat -> ltm) (theta : nat -> ltm)
  (Eq : forall x, funcomp (subst_ltm tau_ty tau_tm tau_ltm) sigma x = theta x)
  :
  forall x,
  funcomp (subst_ltm (up_tm_ty tau_ty) (up_tm_tm tau_tm) (up_tm_ltm tau_ltm))
    (up_tm_ltm sigma) x = up_tm_ltm theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_ltm id shift id (up_tm_ty tau_ty) (up_tm_tm tau_tm)
            (up_tm_ltm tau_ltm) (funcomp (up_tm_ty tau_ty) id)
            (funcomp (up_tm_tm tau_tm) shift)
            (funcomp (up_tm_ltm tau_ltm) id) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_ltm tau_ty tau_tm tau_ltm id shift id
                  (funcomp (ren_ty id) tau_ty)
                  (funcomp (ren_tm id shift) tau_tm)
                  (funcomp (ren_ltm id shift id) tau_ltm) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_ltm id shift id) (Eq n)))).
Qed.

Lemma up_subst_subst_ltm_ty (sigma : nat -> ty) (tau_ty : nat -> ty)
  (theta : nat -> ty)
  (Eq : forall x, funcomp (subst_ty tau_ty) sigma x = theta x) :
  forall x,
  funcomp (subst_ty (up_ltm_ty tau_ty)) (up_ltm_ty sigma) x =
  up_ltm_ty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_ty id (up_ltm_ty tau_ty)
            (funcomp (up_ltm_ty tau_ty) id) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_ty tau_ty id (funcomp (ren_ty id) tau_ty)
                  (fun x => eq_refl) (sigma n))) (ap (ren_ty id) (Eq n)))).
Qed.

Lemma up_subst_subst_ltm_tm (sigma : nat -> tm) (tau_ty : nat -> ty)
  (tau_tm : nat -> tm) (theta : nat -> tm)
  (Eq : forall x, funcomp (subst_tm tau_ty tau_tm) sigma x = theta x) :
  forall x,
  funcomp (subst_tm (up_ltm_ty tau_ty) (up_ltm_tm tau_tm)) (up_ltm_tm sigma)
    x = up_ltm_tm theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_tm id id (up_ltm_ty tau_ty) (up_ltm_tm tau_tm)
            (funcomp (up_ltm_ty tau_ty) id) (funcomp (up_ltm_tm tau_tm) id)
            (fun x => eq_refl) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_tm tau_ty tau_tm id id
                  (funcomp (ren_ty id) tau_ty)
                  (funcomp (ren_tm id id) tau_tm) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n))) (ap (ren_tm id id) (Eq n)))).
Qed.

Lemma up_subst_subst_ltm_ltm (sigma : nat -> ltm) (tau_ty : nat -> ty)
  (tau_tm : nat -> tm) (tau_ltm : nat -> ltm) (theta : nat -> ltm)
  (Eq : forall x, funcomp (subst_ltm tau_ty tau_tm tau_ltm) sigma x = theta x)
  :
  forall x,
  funcomp
    (subst_ltm (up_ltm_ty tau_ty) (up_ltm_tm tau_tm) (up_ltm_ltm tau_ltm))
    (up_ltm_ltm sigma) x = up_ltm_ltm theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_ltm id id shift (up_ltm_ty tau_ty)
                (up_ltm_tm tau_tm) (up_ltm_ltm tau_ltm)
                (funcomp (up_ltm_ty tau_ty) id)
                (funcomp (up_ltm_tm tau_tm) id)
                (funcomp (up_ltm_ltm tau_ltm) shift) (fun x => eq_refl)
                (fun x => eq_refl) (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_ltm tau_ty tau_tm tau_ltm id id shift
                      (funcomp (ren_ty id) tau_ty)
                      (funcomp (ren_tm id id) tau_tm)
                      (funcomp (ren_ltm id id shift) tau_ltm)
                      (fun x => eq_refl) (fun x => eq_refl)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_ltm id id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_ltm (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
(sigma_ltm : nat -> ltm) (tau_ty : nat -> ty) (tau_tm : nat -> tm)
(tau_ltm : nat -> ltm) (theta_ty : nat -> ty) (theta_tm : nat -> tm)
(theta_ltm : nat -> ltm)
(Eq_ty : forall x, funcomp (subst_ty tau_ty) sigma_ty x = theta_ty x)
(Eq_tm : forall x, funcomp (subst_tm tau_ty tau_tm) sigma_tm x = theta_tm x)
(Eq_ltm : forall x,
          funcomp (subst_ltm tau_ty tau_tm tau_ltm) sigma_ltm x = theta_ltm x)
(s : ltm) {struct s} :
subst_ltm tau_ty tau_tm tau_ltm (subst_ltm sigma_ty sigma_tm sigma_ltm s) =
subst_ltm theta_ty theta_tm theta_ltm s :=
  match s with
  | var_ltm s0 => Eq_ltm s0
  | LLamT s0 s1 =>
      congr_LLamT (compSubstSubst_ty sigma_ty tau_ty theta_ty Eq_ty s0)
        (compSubstSubst_ltm (up_tm_ty sigma_ty) (up_tm_tm sigma_tm)
           (up_tm_ltm sigma_ltm) (up_tm_ty tau_ty) (up_tm_tm tau_tm)
           (up_tm_ltm tau_ltm) (up_tm_ty theta_ty) (up_tm_tm theta_tm)
           (up_tm_ltm theta_ltm) (up_subst_subst_tm_ty _ _ _ Eq_ty)
           (up_subst_subst_tm_tm _ _ _ _ Eq_tm)
           (up_subst_subst_tm_ltm _ _ _ _ _ Eq_ltm) s1)
  | LAppT s0 s1 =>
      congr_LAppT
        (compSubstSubst_ltm sigma_ty sigma_tm sigma_ltm tau_ty tau_tm tau_ltm
           theta_ty theta_tm theta_ltm Eq_ty Eq_tm Eq_ltm s0)
        (compSubstSubst_tm sigma_ty sigma_tm tau_ty tau_tm theta_ty theta_tm
           Eq_ty Eq_tm s1)
  | LLamL s0 s1 =>
      congr_LLamL (compSubstSubst_lty sigma_ty tau_ty theta_ty Eq_ty s0)
        (compSubstSubst_ltm (up_ltm_ty sigma_ty) (up_ltm_tm sigma_tm)
           (up_ltm_ltm sigma_ltm) (up_ltm_ty tau_ty) (up_ltm_tm tau_tm)
           (up_ltm_ltm tau_ltm) (up_ltm_ty theta_ty) (up_ltm_tm theta_tm)
           (up_ltm_ltm theta_ltm) (up_subst_subst_ltm_ty _ _ _ Eq_ty)
           (up_subst_subst_ltm_tm _ _ _ _ Eq_tm)
           (up_subst_subst_ltm_ltm _ _ _ _ _ Eq_ltm) s1)
  | LAppL s0 s1 =>
      congr_LAppL
        (compSubstSubst_ltm sigma_ty sigma_tm sigma_ltm tau_ty tau_tm tau_ltm
           theta_ty theta_tm theta_ltm Eq_ty Eq_tm Eq_ltm s0)
        (compSubstSubst_ltm sigma_ty sigma_tm sigma_ltm tau_ty tau_tm tau_ltm
           theta_ty theta_tm theta_ltm Eq_ty Eq_tm Eq_ltm s1)
  | PEq s0 s1 s2 =>
      congr_PEq (compSubstSubst_ty sigma_ty tau_ty theta_ty Eq_ty s0)
        (compSubstSubst_tm sigma_ty sigma_tm tau_ty tau_tm theta_ty theta_tm
           Eq_ty Eq_tm s1)
        (compSubstSubst_tm sigma_ty sigma_tm tau_ty tau_tm theta_ty theta_tm
           Eq_ty Eq_tm s2)
  | PImp s0 s1 =>
      congr_PImp
        (compSubstSubst_ltm sigma_ty sigma_tm sigma_ltm tau_ty tau_tm tau_ltm
           theta_ty theta_tm theta_ltm Eq_ty Eq_tm Eq_ltm s0)
        (compSubstSubst_ltm sigma_ty sigma_tm sigma_ltm tau_ty tau_tm tau_ltm
           theta_ty theta_tm theta_ltm Eq_ty Eq_tm Eq_ltm s1)
  | PAllV s0 s1 =>
      congr_PAllV (compSubstSubst_ty sigma_ty tau_ty theta_ty Eq_ty s0)
        (compSubstSubst_ltm (up_tm_ty sigma_ty) (up_tm_tm sigma_tm)
           (up_tm_ltm sigma_ltm) (up_tm_ty tau_ty) (up_tm_tm tau_tm)
           (up_tm_ltm tau_ltm) (up_tm_ty theta_ty) (up_tm_tm theta_tm)
           (up_tm_ltm theta_ltm) (up_subst_subst_tm_ty _ _ _ Eq_ty)
           (up_subst_subst_tm_tm _ _ _ _ Eq_tm)
           (up_subst_subst_tm_ltm _ _ _ _ _ Eq_ltm) s1)
  | PAllL s0 s1 =>
      congr_PAllL (compSubstSubst_lty sigma_ty tau_ty theta_ty Eq_ty s0)
        (compSubstSubst_ltm (up_ltm_ty sigma_ty) (up_ltm_tm sigma_tm)
           (up_ltm_ltm sigma_ltm) (up_ltm_ty tau_ty) (up_ltm_tm tau_tm)
           (up_ltm_ltm tau_ltm) (up_ltm_ty theta_ty) (up_ltm_tm theta_tm)
           (up_ltm_ltm theta_ltm) (up_subst_subst_ltm_ty _ _ _ Eq_ty)
           (up_subst_subst_ltm_tm _ _ _ _ Eq_tm)
           (up_subst_subst_ltm_ltm _ _ _ _ _ Eq_ltm) s1)
  | PAllT s0 =>
      congr_PAllT
        (compSubstSubst_ltm (up_ty_ty sigma_ty) (up_ty_tm sigma_tm)
           (up_ty_ltm sigma_ltm) (up_ty_ty tau_ty) (up_ty_tm tau_tm)
           (up_ty_ltm tau_ltm) (up_ty_ty theta_ty) (up_ty_tm theta_tm)
           (up_ty_ltm theta_ltm) (up_subst_subst_ty_ty _ _ _ Eq_ty)
           (up_subst_subst_ty_tm _ _ _ _ Eq_tm)
           (up_subst_subst_ty_ltm _ _ _ _ _ Eq_ltm) s0)
  end.

Lemma renRen_ltm (xi_ty : nat -> nat) (xi_tm : nat -> nat)
  (xi_ltm : nat -> nat) (zeta_ty : nat -> nat) (zeta_tm : nat -> nat)
  (zeta_ltm : nat -> nat) (s : ltm) :
  ren_ltm zeta_ty zeta_tm zeta_ltm (ren_ltm xi_ty xi_tm xi_ltm s) =
  ren_ltm (funcomp zeta_ty xi_ty) (funcomp zeta_tm xi_tm)
    (funcomp zeta_ltm xi_ltm) s.
Proof.
exact (compRenRen_ltm xi_ty xi_tm xi_ltm zeta_ty zeta_tm zeta_ltm _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renRen'_ltm_pointwise (xi_ty : nat -> nat) (xi_tm : nat -> nat)
  (xi_ltm : nat -> nat) (zeta_ty : nat -> nat) (zeta_tm : nat -> nat)
  (zeta_ltm : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_ltm zeta_ty zeta_tm zeta_ltm) (ren_ltm xi_ty xi_tm xi_ltm))
    (ren_ltm (funcomp zeta_ty xi_ty) (funcomp zeta_tm xi_tm)
       (funcomp zeta_ltm xi_ltm)).
Proof.
exact (fun s =>
       compRenRen_ltm xi_ty xi_tm xi_ltm zeta_ty zeta_tm zeta_ltm _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renSubst_ltm (xi_ty : nat -> nat) (xi_tm : nat -> nat)
  (xi_ltm : nat -> nat) (tau_ty : nat -> ty) (tau_tm : nat -> tm)
  (tau_ltm : nat -> ltm) (s : ltm) :
  subst_ltm tau_ty tau_tm tau_ltm (ren_ltm xi_ty xi_tm xi_ltm s) =
  subst_ltm (funcomp tau_ty xi_ty) (funcomp tau_tm xi_tm)
    (funcomp tau_ltm xi_ltm) s.
Proof.
exact (compRenSubst_ltm xi_ty xi_tm xi_ltm tau_ty tau_tm tau_ltm _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renSubst_ltm_pointwise (xi_ty : nat -> nat) (xi_tm : nat -> nat)
  (xi_ltm : nat -> nat) (tau_ty : nat -> ty) (tau_tm : nat -> tm)
  (tau_ltm : nat -> ltm) :
  pointwise_relation _ eq
    (funcomp (subst_ltm tau_ty tau_tm tau_ltm) (ren_ltm xi_ty xi_tm xi_ltm))
    (subst_ltm (funcomp tau_ty xi_ty) (funcomp tau_tm xi_tm)
       (funcomp tau_ltm xi_ltm)).
Proof.
exact (fun s =>
       compRenSubst_ltm xi_ty xi_tm xi_ltm tau_ty tau_tm tau_ltm _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_ltm (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
  (sigma_ltm : nat -> ltm) (zeta_ty : nat -> nat) (zeta_tm : nat -> nat)
  (zeta_ltm : nat -> nat) (s : ltm) :
  ren_ltm zeta_ty zeta_tm zeta_ltm (subst_ltm sigma_ty sigma_tm sigma_ltm s) =
  subst_ltm (funcomp (ren_ty zeta_ty) sigma_ty)
    (funcomp (ren_tm zeta_ty zeta_tm) sigma_tm)
    (funcomp (ren_ltm zeta_ty zeta_tm zeta_ltm) sigma_ltm) s.
Proof.
exact (compSubstRen_ltm sigma_ty sigma_tm sigma_ltm zeta_ty zeta_tm zeta_ltm
         _ _ _ (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_ltm_pointwise (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
  (sigma_ltm : nat -> ltm) (zeta_ty : nat -> nat) (zeta_tm : nat -> nat)
  (zeta_ltm : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_ltm zeta_ty zeta_tm zeta_ltm)
       (subst_ltm sigma_ty sigma_tm sigma_ltm))
    (subst_ltm (funcomp (ren_ty zeta_ty) sigma_ty)
       (funcomp (ren_tm zeta_ty zeta_tm) sigma_tm)
       (funcomp (ren_ltm zeta_ty zeta_tm zeta_ltm) sigma_ltm)).
Proof.
exact (fun s =>
       compSubstRen_ltm sigma_ty sigma_tm sigma_ltm zeta_ty zeta_tm zeta_ltm
         _ _ _ (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_ltm (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
  (sigma_ltm : nat -> ltm) (tau_ty : nat -> ty) (tau_tm : nat -> tm)
  (tau_ltm : nat -> ltm) (s : ltm) :
  subst_ltm tau_ty tau_tm tau_ltm (subst_ltm sigma_ty sigma_tm sigma_ltm s) =
  subst_ltm (funcomp (subst_ty tau_ty) sigma_ty)
    (funcomp (subst_tm tau_ty tau_tm) sigma_tm)
    (funcomp (subst_ltm tau_ty tau_tm tau_ltm) sigma_ltm) s.
Proof.
exact (compSubstSubst_ltm sigma_ty sigma_tm sigma_ltm tau_ty tau_tm tau_ltm _
         _ _ (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_ltm_pointwise (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
  (sigma_ltm : nat -> ltm) (tau_ty : nat -> ty) (tau_tm : nat -> tm)
  (tau_ltm : nat -> ltm) :
  pointwise_relation _ eq
    (funcomp (subst_ltm tau_ty tau_tm tau_ltm)
       (subst_ltm sigma_ty sigma_tm sigma_ltm))
    (subst_ltm (funcomp (subst_ty tau_ty) sigma_ty)
       (funcomp (subst_tm tau_ty tau_tm) sigma_tm)
       (funcomp (subst_ltm tau_ty tau_tm tau_ltm) sigma_ltm)).
Proof.
exact (fun s =>
       compSubstSubst_ltm sigma_ty sigma_tm sigma_ltm tau_ty tau_tm tau_ltm _
         _ _ (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_ty_ltm (xi : nat -> nat) (sigma : nat -> ltm)
  (Eq : forall x, funcomp (var_ltm) xi x = sigma x) :
  forall x, funcomp (var_ltm) (upRen_ty_ltm xi) x = up_ty_ltm sigma x.
Proof.
exact (fun n => ap (ren_ltm shift id id) (Eq n)).
Qed.

Lemma rinstInst_up_tm_ltm (xi : nat -> nat) (sigma : nat -> ltm)
  (Eq : forall x, funcomp (var_ltm) xi x = sigma x) :
  forall x, funcomp (var_ltm) (upRen_tm_ltm xi) x = up_tm_ltm sigma x.
Proof.
exact (fun n => ap (ren_ltm id shift id) (Eq n)).
Qed.

Lemma rinstInst_up_ltm_ty (xi : nat -> nat) (sigma : nat -> ty)
  (Eq : forall x, funcomp (var_ty) xi x = sigma x) :
  forall x, funcomp (var_ty) (upRen_ltm_ty xi) x = up_ltm_ty sigma x.
Proof.
exact (fun n => ap (ren_ty id) (Eq n)).
Qed.

Lemma rinstInst_up_ltm_tm (xi : nat -> nat) (sigma : nat -> tm)
  (Eq : forall x, funcomp (var_tm) xi x = sigma x) :
  forall x, funcomp (var_tm) (upRen_ltm_tm xi) x = up_ltm_tm sigma x.
Proof.
exact (fun n => ap (ren_tm id id) (Eq n)).
Qed.

Lemma rinstInst_up_ltm_ltm (xi : nat -> nat) (sigma : nat -> ltm)
  (Eq : forall x, funcomp (var_ltm) xi x = sigma x) :
  forall x, funcomp (var_ltm) (upRen_ltm_ltm xi) x = up_ltm_ltm sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_ltm id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_ltm (xi_ty : nat -> nat) (xi_tm : nat -> nat)
(xi_ltm : nat -> nat) (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
(sigma_ltm : nat -> ltm)
(Eq_ty : forall x, funcomp (var_ty) xi_ty x = sigma_ty x)
(Eq_tm : forall x, funcomp (var_tm) xi_tm x = sigma_tm x)
(Eq_ltm : forall x, funcomp (var_ltm) xi_ltm x = sigma_ltm x) (s : ltm)
{struct s} :
ren_ltm xi_ty xi_tm xi_ltm s = subst_ltm sigma_ty sigma_tm sigma_ltm s :=
  match s with
  | var_ltm s0 => Eq_ltm s0
  | LLamT s0 s1 =>
      congr_LLamT (rinst_inst_ty xi_ty sigma_ty Eq_ty s0)
        (rinst_inst_ltm (upRen_tm_ty xi_ty) (upRen_tm_tm xi_tm)
           (upRen_tm_ltm xi_ltm) (up_tm_ty sigma_ty) (up_tm_tm sigma_tm)
           (up_tm_ltm sigma_ltm) (rinstInst_up_tm_ty _ _ Eq_ty)
           (rinstInst_up_tm_tm _ _ Eq_tm) (rinstInst_up_tm_ltm _ _ Eq_ltm) s1)
  | LAppT s0 s1 =>
      congr_LAppT
        (rinst_inst_ltm xi_ty xi_tm xi_ltm sigma_ty sigma_tm sigma_ltm Eq_ty
           Eq_tm Eq_ltm s0)
        (rinst_inst_tm xi_ty xi_tm sigma_ty sigma_tm Eq_ty Eq_tm s1)
  | LLamL s0 s1 =>
      congr_LLamL (rinst_inst_lty xi_ty sigma_ty Eq_ty s0)
        (rinst_inst_ltm (upRen_ltm_ty xi_ty) (upRen_ltm_tm xi_tm)
           (upRen_ltm_ltm xi_ltm) (up_ltm_ty sigma_ty) (up_ltm_tm sigma_tm)
           (up_ltm_ltm sigma_ltm) (rinstInst_up_ltm_ty _ _ Eq_ty)
           (rinstInst_up_ltm_tm _ _ Eq_tm) (rinstInst_up_ltm_ltm _ _ Eq_ltm)
           s1)
  | LAppL s0 s1 =>
      congr_LAppL
        (rinst_inst_ltm xi_ty xi_tm xi_ltm sigma_ty sigma_tm sigma_ltm Eq_ty
           Eq_tm Eq_ltm s0)
        (rinst_inst_ltm xi_ty xi_tm xi_ltm sigma_ty sigma_tm sigma_ltm Eq_ty
           Eq_tm Eq_ltm s1)
  | PEq s0 s1 s2 =>
      congr_PEq (rinst_inst_ty xi_ty sigma_ty Eq_ty s0)
        (rinst_inst_tm xi_ty xi_tm sigma_ty sigma_tm Eq_ty Eq_tm s1)
        (rinst_inst_tm xi_ty xi_tm sigma_ty sigma_tm Eq_ty Eq_tm s2)
  | PImp s0 s1 =>
      congr_PImp
        (rinst_inst_ltm xi_ty xi_tm xi_ltm sigma_ty sigma_tm sigma_ltm Eq_ty
           Eq_tm Eq_ltm s0)
        (rinst_inst_ltm xi_ty xi_tm xi_ltm sigma_ty sigma_tm sigma_ltm Eq_ty
           Eq_tm Eq_ltm s1)
  | PAllV s0 s1 =>
      congr_PAllV (rinst_inst_ty xi_ty sigma_ty Eq_ty s0)
        (rinst_inst_ltm (upRen_tm_ty xi_ty) (upRen_tm_tm xi_tm)
           (upRen_tm_ltm xi_ltm) (up_tm_ty sigma_ty) (up_tm_tm sigma_tm)
           (up_tm_ltm sigma_ltm) (rinstInst_up_tm_ty _ _ Eq_ty)
           (rinstInst_up_tm_tm _ _ Eq_tm) (rinstInst_up_tm_ltm _ _ Eq_ltm) s1)
  | PAllL s0 s1 =>
      congr_PAllL (rinst_inst_lty xi_ty sigma_ty Eq_ty s0)
        (rinst_inst_ltm (upRen_ltm_ty xi_ty) (upRen_ltm_tm xi_tm)
           (upRen_ltm_ltm xi_ltm) (up_ltm_ty sigma_ty) (up_ltm_tm sigma_tm)
           (up_ltm_ltm sigma_ltm) (rinstInst_up_ltm_ty _ _ Eq_ty)
           (rinstInst_up_ltm_tm _ _ Eq_tm) (rinstInst_up_ltm_ltm _ _ Eq_ltm)
           s1)
  | PAllT s0 =>
      congr_PAllT
        (rinst_inst_ltm (upRen_ty_ty xi_ty) (upRen_ty_tm xi_tm)
           (upRen_ty_ltm xi_ltm) (up_ty_ty sigma_ty) (up_ty_tm sigma_tm)
           (up_ty_ltm sigma_ltm) (rinstInst_up_ty_ty _ _ Eq_ty)
           (rinstInst_up_ty_tm _ _ Eq_tm) (rinstInst_up_ty_ltm _ _ Eq_ltm) s0)
  end.

Lemma rinstInst'_ltm (xi_ty : nat -> nat) (xi_tm : nat -> nat)
  (xi_ltm : nat -> nat) (s : ltm) :
  ren_ltm xi_ty xi_tm xi_ltm s =
  subst_ltm (funcomp (var_ty) xi_ty) (funcomp (var_tm) xi_tm)
    (funcomp (var_ltm) xi_ltm) s.
Proof.
exact (rinst_inst_ltm xi_ty xi_tm xi_ltm _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_ltm_pointwise (xi_ty : nat -> nat) (xi_tm : nat -> nat)
  (xi_ltm : nat -> nat) :
  pointwise_relation _ eq (ren_ltm xi_ty xi_tm xi_ltm)
    (subst_ltm (funcomp (var_ty) xi_ty) (funcomp (var_tm) xi_tm)
       (funcomp (var_ltm) xi_ltm)).
Proof.
exact (fun s =>
       rinst_inst_ltm xi_ty xi_tm xi_ltm _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_ltm (s : ltm) : subst_ltm (var_ty) (var_tm) (var_ltm) s = s.
Proof.
exact (idSubst_ltm (var_ty) (var_tm) (var_ltm) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_ltm_pointwise :
  pointwise_relation _ eq (subst_ltm (var_ty) (var_tm) (var_ltm)) id.
Proof.
exact (fun s =>
       idSubst_ltm (var_ty) (var_tm) (var_ltm) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_ltm (s : ltm) : ren_ltm id id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_ltm s) (rinstInst'_ltm id id id s)).
Qed.

Lemma rinstId'_ltm_pointwise : pointwise_relation _ eq (@ren_ltm id id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_ltm s) (rinstInst'_ltm id id id s)).
Qed.

Lemma varL'_ltm (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
  (sigma_ltm : nat -> ltm) (x : nat) :
  subst_ltm sigma_ty sigma_tm sigma_ltm (var_ltm x) = sigma_ltm x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_ltm_pointwise (sigma_ty : nat -> ty) (sigma_tm : nat -> tm)
  (sigma_ltm : nat -> ltm) :
  pointwise_relation _ eq
    (funcomp (subst_ltm sigma_ty sigma_tm sigma_ltm) (var_ltm)) sigma_ltm.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_ltm (xi_ty : nat -> nat) (xi_tm : nat -> nat)
  (xi_ltm : nat -> nat) (x : nat) :
  ren_ltm xi_ty xi_tm xi_ltm (var_ltm x) = var_ltm (xi_ltm x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_ltm_pointwise (xi_ty : nat -> nat) (xi_tm : nat -> nat)
  (xi_ltm : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_ltm xi_ty xi_tm xi_ltm) (var_ltm))
    (funcomp (var_ltm) xi_ltm).
Proof.
exact (fun x => eq_refl).
Qed.

Class Up_ltm X Y :=
    up_ltm : X -> Y.

Class Up_lty X Y :=
    up_lty : X -> Y.

Class Up_tm X Y :=
    up_tm : X -> Y.

Class Up_ty X Y :=
    up_ty : X -> Y.

#[global] Instance Subst_ltm : (Subst3 _ _ _ _ _) := @subst_ltm.

#[global] Instance Up_ltm_ltm : (Up_ltm _ _) := @up_ltm_ltm.

#[global] Instance Up_ltm_tm : (Up_tm _ _) := @up_ltm_tm.

#[global] Instance Up_ltm_ty : (Up_ty _ _) := @up_ltm_ty.

#[global] Instance Up_tm_ltm : (Up_ltm _ _) := @up_tm_ltm.

#[global] Instance Up_ty_ltm : (Up_ltm _ _) := @up_ty_ltm.

#[global] Instance Ren_ltm : (Ren3 _ _ _ _ _) := @ren_ltm.

#[global] Instance VarInstance_ltm : (Var _ _) := @var_ltm.

#[global] Instance Subst_lty : (Subst1 _ _ _) := @subst_lty.

#[global] Instance Ren_lty : (Ren1 _ _ _) := @ren_lty.

#[global] Instance Subst_tm : (Subst2 _ _ _ _) := @subst_tm.

#[global] Instance Up_tm_tm : (Up_tm _ _) := @up_tm_tm.

#[global] Instance Up_tm_ty : (Up_ty _ _) := @up_tm_ty.

#[global] Instance Up_ty_tm : (Up_tm _ _) := @up_ty_tm.

#[global] Instance Ren_tm : (Ren2 _ _ _ _) := @ren_tm.

#[global] Instance VarInstance_tm : (Var _ _) := @var_tm.

#[global] Instance Subst_ty : (Subst1 _ _ _) := @subst_ty.

#[global] Instance Up_ty_ty : (Up_ty _ _) := @up_ty_ty.

#[global] Instance Ren_ty : (Ren1 _ _ _) := @ren_ty.

#[global]
Instance VarInstance_ty : (Var _ _) := @var_ty.

Notation "s [ sigma_ty ; sigma_tm ; sigma_ltm ]" :=
(subst_ltm sigma_ty sigma_tm sigma_ltm s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__ltm" := up_ltm (only printing)  : subst_scope.

Notation "↑__ltm" := up_ltm_ltm (only printing)  : subst_scope.

Notation "↑__tm" := up_ltm_tm (only printing)  : subst_scope.

Notation "↑__ty" := up_ltm_ty (only printing)  : subst_scope.

Notation "↑__ltm" := up_tm_ltm (only printing)  : subst_scope.

Notation "↑__ltm" := up_ty_ltm (only printing)  : subst_scope.

Notation "s ⟨ xi_ty ; xi_tm ; xi_ltm ⟩" := (ren_ltm xi_ty xi_tm xi_ltm s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := var_ltm ( at level 1, only printing)  : subst_scope.

Notation "x '__ltm'" := (@ids _ _ VarInstance_ltm x)
( at level 5, format "x __ltm", only printing)  : subst_scope.

Notation "x '__ltm'" := (var_ltm x) ( at level 5, format "x __ltm")  :
subst_scope.

Notation "s [ sigma_ty ]" := (subst_lty sigma_ty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__lty" := up_lty (only printing)  : subst_scope.

Notation "s ⟨ xi_ty ⟩" := (ren_lty xi_ty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "s [ sigma_ty ; sigma_tm ]" := (subst_tm sigma_ty sigma_tm s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__tm" := up_tm (only printing)  : subst_scope.

Notation "↑__tm" := up_tm_tm (only printing)  : subst_scope.

Notation "↑__ty" := up_tm_ty (only printing)  : subst_scope.

Notation "↑__tm" := up_ty_tm (only printing)  : subst_scope.

Notation "s ⟨ xi_ty ; xi_tm ⟩" := (ren_tm xi_ty xi_tm s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := var_tm ( at level 1, only printing)  : subst_scope.

Notation "x '__tm'" := (@ids _ _ VarInstance_tm x)
( at level 5, format "x __tm", only printing)  : subst_scope.

Notation "x '__tm'" := (var_tm x) ( at level 5, format "x __tm")  :
subst_scope.

Notation "s [ sigma_ty ]" := (subst_ty sigma_ty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__ty" := up_ty (only printing)  : subst_scope.

Notation "↑__ty" := up_ty_ty (only printing)  : subst_scope.

Notation "s ⟨ xi_ty ⟩" := (ren_ty xi_ty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := var_ty ( at level 1, only printing)  : subst_scope.

Notation "x '__ty'" := (@ids _ _ VarInstance_ty x)
( at level 5, format "x __ty", only printing)  : subst_scope.

Notation "x '__ty'" := (var_ty x) ( at level 5, format "x __ty")  :
subst_scope.

#[global]
Instance subst_ltm_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (respectful eq eq))))
    (@subst_ltm)).
Proof.
exact (fun f_ty g_ty Eq_ty f_tm g_tm Eq_tm f_ltm g_ltm Eq_ltm s t Eq_st =>
       eq_ind s
         (fun t' =>
          subst_ltm f_ty f_tm f_ltm s = subst_ltm g_ty g_tm g_ltm t')
         (ext_ltm f_ty f_tm f_ltm g_ty g_tm g_ltm Eq_ty Eq_tm Eq_ltm s) t
         Eq_st).
Qed.

#[global]
Instance subst_ltm_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))))
    (@subst_ltm)).
Proof.
exact (fun f_ty g_ty Eq_ty f_tm g_tm Eq_tm f_ltm g_ltm Eq_ltm s =>
       ext_ltm f_ty f_tm f_ltm g_ty g_tm g_ltm Eq_ty Eq_tm Eq_ltm s).
Qed.

#[global]
Instance ren_ltm_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (respectful eq eq))))
    (@ren_ltm)).
Proof.
exact (fun f_ty g_ty Eq_ty f_tm g_tm Eq_tm f_ltm g_ltm Eq_ltm s t Eq_st =>
       eq_ind s
         (fun t' => ren_ltm f_ty f_tm f_ltm s = ren_ltm g_ty g_tm g_ltm t')
         (extRen_ltm f_ty f_tm f_ltm g_ty g_tm g_ltm Eq_ty Eq_tm Eq_ltm s) t
         Eq_st).
Qed.

#[global]
Instance ren_ltm_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))))
    (@ren_ltm)).
Proof.
exact (fun f_ty g_ty Eq_ty f_tm g_tm Eq_tm f_ltm g_ltm Eq_ltm s =>
       extRen_ltm f_ty f_tm f_ltm g_ty g_tm g_ltm Eq_ty Eq_tm Eq_ltm s).
Qed.

#[global]
Instance subst_lty_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_lty)).
Proof.
exact (fun f_ty g_ty Eq_ty s t Eq_st =>
       eq_ind s (fun t' => subst_lty f_ty s = subst_lty g_ty t')
         (ext_lty f_ty g_ty Eq_ty s) t Eq_st).
Qed.

#[global]
Instance subst_lty_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_lty)).
Proof.
exact (fun f_ty g_ty Eq_ty s => ext_lty f_ty g_ty Eq_ty s).
Qed.

#[global]
Instance ren_lty_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq)) (@ren_lty)).
Proof.
exact (fun f_ty g_ty Eq_ty s t Eq_st =>
       eq_ind s (fun t' => ren_lty f_ty s = ren_lty g_ty t')
         (extRen_lty f_ty g_ty Eq_ty s) t Eq_st).
Qed.

#[global]
Instance ren_lty_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_lty)).
Proof.
exact (fun f_ty g_ty Eq_ty s => extRen_lty f_ty g_ty Eq_ty s).
Qed.

#[global]
Instance subst_tm_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq))) (@subst_tm)).
Proof.
exact (fun f_ty g_ty Eq_ty f_tm g_tm Eq_tm s t Eq_st =>
       eq_ind s (fun t' => subst_tm f_ty f_tm s = subst_tm g_ty g_tm t')
         (ext_tm f_ty f_tm g_ty g_tm Eq_ty Eq_tm s) t Eq_st).
Qed.

#[global]
Instance subst_tm_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@subst_tm)).
Proof.
exact (fun f_ty g_ty Eq_ty f_tm g_tm Eq_tm s =>
       ext_tm f_ty f_tm g_ty g_tm Eq_ty Eq_tm s).
Qed.

#[global]
Instance ren_tm_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq))) (@ren_tm)).
Proof.
exact (fun f_ty g_ty Eq_ty f_tm g_tm Eq_tm s t Eq_st =>
       eq_ind s (fun t' => ren_tm f_ty f_tm s = ren_tm g_ty g_tm t')
         (extRen_tm f_ty f_tm g_ty g_tm Eq_ty Eq_tm s) t Eq_st).
Qed.

#[global]
Instance ren_tm_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@ren_tm)).
Proof.
exact (fun f_ty g_ty Eq_ty f_tm g_tm Eq_tm s =>
       extRen_tm f_ty f_tm g_ty g_tm Eq_ty Eq_tm s).
Qed.

#[global]
Instance subst_ty_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_ty)).
Proof.
exact (fun f_ty g_ty Eq_ty s t Eq_st =>
       eq_ind s (fun t' => subst_ty f_ty s = subst_ty g_ty t')
         (ext_ty f_ty g_ty Eq_ty s) t Eq_st).
Qed.

#[global]
Instance subst_ty_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_ty)).
Proof.
exact (fun f_ty g_ty Eq_ty s => ext_ty f_ty g_ty Eq_ty s).
Qed.

#[global]
Instance ren_ty_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq)) (@ren_ty)).
Proof.
exact (fun f_ty g_ty Eq_ty s t Eq_st =>
       eq_ind s (fun t' => ren_ty f_ty s = ren_ty g_ty t')
         (extRen_ty f_ty g_ty Eq_ty s) t Eq_st).
Qed.

#[global]
Instance ren_ty_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_ty)).
Proof.
exact (fun f_ty g_ty Eq_ty s => extRen_ty f_ty g_ty Eq_ty s).
Qed.

Ltac auto_unfold := repeat
                     unfold VarInstance_ty, Var, ids, Ren_ty, Ren1, ren1,
                      Up_ty_ty, Up_ty, up_ty, Subst_ty, Subst1, subst1,
                      VarInstance_tm, Var, ids, Ren_tm, Ren2, ren2, Up_ty_tm,
                      Up_tm, up_tm, Up_tm_ty, Up_ty, up_ty, Up_tm_tm, Up_tm,
                      up_tm, Subst_tm, Subst2, subst2, Ren_lty, Ren1, ren1,
                      Subst_lty, Subst1, subst1, VarInstance_ltm, Var, ids,
                      Ren_ltm, Ren3, ren3, Up_ty_ltm, Up_ltm, up_ltm,
                      Up_tm_ltm, Up_ltm, up_ltm, Up_ltm_ty, Up_ty, up_ty,
                      Up_ltm_tm, Up_tm, up_tm, Up_ltm_ltm, Up_ltm, up_ltm,
                      Subst_ltm, Subst3, subst3.

Tactic Notation "auto_unfold" "in" "*" := repeat
                                           unfold VarInstance_ty, Var, ids,
                                            Ren_ty, Ren1, ren1, Up_ty_ty,
                                            Up_ty, up_ty, Subst_ty, Subst1,
                                            subst1, VarInstance_tm, Var, ids,
                                            Ren_tm, Ren2, ren2, Up_ty_tm,
                                            Up_tm, up_tm, Up_tm_ty, Up_ty,
                                            up_ty, Up_tm_tm, Up_tm, up_tm,
                                            Subst_tm, Subst2, subst2,
                                            Ren_lty, Ren1, ren1, Subst_lty,
                                            Subst1, subst1, VarInstance_ltm,
                                            Var, ids, Ren_ltm, Ren3, ren3,
                                            Up_ty_ltm, Up_ltm, up_ltm,
                                            Up_tm_ltm, Up_ltm, up_ltm,
                                            Up_ltm_ty, Up_ty, up_ty,
                                            Up_ltm_tm, Up_tm, up_tm,
                                            Up_ltm_ltm, Up_ltm, up_ltm,
                                            Subst_ltm, Subst3, subst3 
                                            in *.

Ltac asimpl' := repeat (first
                 [ progress setoid_rewrite substSubst_ltm_pointwise
                 | progress setoid_rewrite substSubst_ltm
                 | progress setoid_rewrite substRen_ltm_pointwise
                 | progress setoid_rewrite substRen_ltm
                 | progress setoid_rewrite renSubst_ltm_pointwise
                 | progress setoid_rewrite renSubst_ltm
                 | progress setoid_rewrite renRen'_ltm_pointwise
                 | progress setoid_rewrite renRen_ltm
                 | progress setoid_rewrite substSubst_lty_pointwise
                 | progress setoid_rewrite substSubst_lty
                 | progress setoid_rewrite substRen_lty_pointwise
                 | progress setoid_rewrite substRen_lty
                 | progress setoid_rewrite renSubst_lty_pointwise
                 | progress setoid_rewrite renSubst_lty
                 | progress setoid_rewrite renRen'_lty_pointwise
                 | progress setoid_rewrite renRen_lty
                 | progress setoid_rewrite substSubst_tm_pointwise
                 | progress setoid_rewrite substSubst_tm
                 | progress setoid_rewrite substRen_tm_pointwise
                 | progress setoid_rewrite substRen_tm
                 | progress setoid_rewrite renSubst_tm_pointwise
                 | progress setoid_rewrite renSubst_tm
                 | progress setoid_rewrite renRen'_tm_pointwise
                 | progress setoid_rewrite renRen_tm
                 | progress setoid_rewrite substSubst_ty_pointwise
                 | progress setoid_rewrite substSubst_ty
                 | progress setoid_rewrite substRen_ty_pointwise
                 | progress setoid_rewrite substRen_ty
                 | progress setoid_rewrite renSubst_ty_pointwise
                 | progress setoid_rewrite renSubst_ty
                 | progress setoid_rewrite renRen'_ty_pointwise
                 | progress setoid_rewrite renRen_ty
                 | progress setoid_rewrite varLRen'_ltm_pointwise
                 | progress setoid_rewrite varLRen'_ltm
                 | progress setoid_rewrite varL'_ltm_pointwise
                 | progress setoid_rewrite varL'_ltm
                 | progress setoid_rewrite rinstId'_ltm_pointwise
                 | progress setoid_rewrite rinstId'_ltm
                 | progress setoid_rewrite instId'_ltm_pointwise
                 | progress setoid_rewrite instId'_ltm
                 | progress setoid_rewrite rinstId'_lty_pointwise
                 | progress setoid_rewrite rinstId'_lty
                 | progress setoid_rewrite instId'_lty_pointwise
                 | progress setoid_rewrite instId'_lty
                 | progress setoid_rewrite varLRen'_tm_pointwise
                 | progress setoid_rewrite varLRen'_tm
                 | progress setoid_rewrite varL'_tm_pointwise
                 | progress setoid_rewrite varL'_tm
                 | progress setoid_rewrite rinstId'_tm_pointwise
                 | progress setoid_rewrite rinstId'_tm
                 | progress setoid_rewrite instId'_tm_pointwise
                 | progress setoid_rewrite instId'_tm
                 | progress setoid_rewrite varLRen'_ty_pointwise
                 | progress setoid_rewrite varLRen'_ty
                 | progress setoid_rewrite varL'_ty_pointwise
                 | progress setoid_rewrite varL'_ty
                 | progress setoid_rewrite rinstId'_ty_pointwise
                 | progress setoid_rewrite rinstId'_ty
                 | progress setoid_rewrite instId'_ty_pointwise
                 | progress setoid_rewrite instId'_ty
                 | progress
                    unfold up_ltm_ltm, up_ltm_tm, up_ltm_ty, up_tm_ltm,
                     up_ty_ltm, upRen_ltm_ltm, upRen_ltm_tm, upRen_ltm_ty,
                     upRen_tm_ltm, upRen_ty_ltm, up_tm_tm, up_tm_ty,
                     up_ty_tm, upRen_tm_tm, upRen_tm_ty, upRen_ty_tm,
                     up_ty_ty, upRen_ty_ty, up_ren
                 | progress
                    cbn[subst_ltm ren_ltm subst_lty ren_lty subst_tm ren_tm
                       subst_ty ren_ty]
                 | progress fsimpl ]).

Ltac asimpl := check_no_evars;
                repeat
                 unfold VarInstance_ty, Var, ids, Ren_ty, Ren1, ren1,
                  Up_ty_ty, Up_ty, up_ty, Subst_ty, Subst1, subst1,
                  VarInstance_tm, Var, ids, Ren_tm, Ren2, ren2, Up_ty_tm,
                  Up_tm, up_tm, Up_tm_ty, Up_ty, up_ty, Up_tm_tm, Up_tm,
                  up_tm, Subst_tm, Subst2, subst2, Ren_lty, Ren1, ren1,
                  Subst_lty, Subst1, subst1, VarInstance_ltm, Var, ids,
                  Ren_ltm, Ren3, ren3, Up_ty_ltm, Up_ltm, up_ltm, Up_tm_ltm,
                  Up_ltm, up_ltm, Up_ltm_ty, Up_ty, up_ty, Up_ltm_tm, Up_tm,
                  up_tm, Up_ltm_ltm, Up_ltm, up_ltm, Subst_ltm, Subst3,
                  subst3 in *; asimpl'; minimize.

Tactic Notation "asimpl" "in" hyp(J) := revert J; asimpl; intros J.

Tactic Notation "auto_case" := auto_case ltac:(asimpl; cbn; eauto).

Ltac substify := auto_unfold; try setoid_rewrite rinstInst'_ltm_pointwise;
                  try setoid_rewrite rinstInst'_ltm;
                  try setoid_rewrite rinstInst'_lty_pointwise;
                  try setoid_rewrite rinstInst'_lty;
                  try setoid_rewrite rinstInst'_tm_pointwise;
                  try setoid_rewrite rinstInst'_tm;
                  try setoid_rewrite rinstInst'_ty_pointwise;
                  try setoid_rewrite rinstInst'_ty.

Ltac renamify := auto_unfold;
                  try setoid_rewrite_left rinstInst'_ltm_pointwise;
                  try setoid_rewrite_left rinstInst'_ltm;
                  try setoid_rewrite_left rinstInst'_lty_pointwise;
                  try setoid_rewrite_left rinstInst'_lty;
                  try setoid_rewrite_left rinstInst'_tm_pointwise;
                  try setoid_rewrite_left rinstInst'_tm;
                  try setoid_rewrite_left rinstInst'_ty_pointwise;
                  try setoid_rewrite_left rinstInst'_ty.

End Core.

Module Extra.

Import Core.

#[global] Hint Opaque subst_ltm: rewrite.

#[global] Hint Opaque ren_ltm: rewrite.

#[global] Hint Opaque subst_lty: rewrite.

#[global] Hint Opaque ren_lty: rewrite.

#[global] Hint Opaque subst_tm: rewrite.

#[global] Hint Opaque ren_tm: rewrite.

#[global] Hint Opaque subst_ty: rewrite.

#[global] Hint Opaque ren_ty: rewrite.

End Extra.

Module interface.

Export Core.

Export Extra.

End interface.

Export interface.

