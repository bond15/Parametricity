Require Import Revive.gen.core Revive.gen.unscoped.

Require Import Setoid Morphisms Relation_Definitions.


Module Core.

Inductive utm : Type :=
  | var_utm : nat -> utm
  | ULam : utm -> utm
  | UApp : utm -> utm -> utm
  | UTru : utm
  | UFls : utm
  | UIf : utm -> utm -> utm -> utm.

Lemma congr_ULam {s0 : utm} {t0 : utm} (H0 : s0 = t0) : ULam s0 = ULam t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => ULam x) H0)).
Qed.

Lemma congr_UApp {s0 : utm} {s1 : utm} {t0 : utm} {t1 : utm} (H0 : s0 = t0)
  (H1 : s1 = t1) : UApp s0 s1 = UApp t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => UApp x s1) H0))
         (ap (fun x => UApp t0 x) H1)).
Qed.

Lemma congr_UTru : UTru = UTru.
Proof.
exact (eq_refl).
Qed.

Lemma congr_UFls : UFls = UFls.
Proof.
exact (eq_refl).
Qed.

Lemma congr_UIf {s0 : utm} {s1 : utm} {s2 : utm} {t0 : utm} {t1 : utm}
  {t2 : utm} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  UIf s0 s1 s2 = UIf t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => UIf x s1 s2) H0))
            (ap (fun x => UIf t0 x s2) H1)) (ap (fun x => UIf t0 t1 x) H2)).
Qed.

Lemma upRen_utm_utm (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_utm (xi_utm : nat -> nat) (s : utm) {struct s} : utm :=
  match s with
  | var_utm s0 => var_utm (xi_utm s0)
  | ULam s0 => ULam (ren_utm (upRen_utm_utm xi_utm) s0)
  | UApp s0 s1 => UApp (ren_utm xi_utm s0) (ren_utm xi_utm s1)
  | UTru => UTru
  | UFls => UFls
  | UIf s0 s1 s2 =>
      UIf (ren_utm xi_utm s0) (ren_utm xi_utm s1) (ren_utm xi_utm s2)
  end.

Lemma up_utm_utm (sigma : nat -> utm) : nat -> utm.
Proof.
exact (scons (var_utm var_zero) (funcomp (ren_utm shift) sigma)).
Defined.

Fixpoint subst_utm (sigma_utm : nat -> utm) (s : utm) {struct s} : utm :=
  match s with
  | var_utm s0 => sigma_utm s0
  | ULam s0 => ULam (subst_utm (up_utm_utm sigma_utm) s0)
  | UApp s0 s1 => UApp (subst_utm sigma_utm s0) (subst_utm sigma_utm s1)
  | UTru => UTru
  | UFls => UFls
  | UIf s0 s1 s2 =>
      UIf (subst_utm sigma_utm s0) (subst_utm sigma_utm s1)
        (subst_utm sigma_utm s2)
  end.

Lemma upId_utm_utm (sigma : nat -> utm) (Eq : forall x, sigma x = var_utm x)
  : forall x, up_utm_utm sigma x = var_utm x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_utm shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_utm (sigma_utm : nat -> utm)
(Eq_utm : forall x, sigma_utm x = var_utm x) (s : utm) {struct s} :
subst_utm sigma_utm s = s :=
  match s with
  | var_utm s0 => Eq_utm s0
  | ULam s0 =>
      congr_ULam
        (idSubst_utm (up_utm_utm sigma_utm) (upId_utm_utm _ Eq_utm) s0)
  | UApp s0 s1 =>
      congr_UApp (idSubst_utm sigma_utm Eq_utm s0)
        (idSubst_utm sigma_utm Eq_utm s1)
  | UTru => congr_UTru
  | UFls => congr_UFls
  | UIf s0 s1 s2 =>
      congr_UIf (idSubst_utm sigma_utm Eq_utm s0)
        (idSubst_utm sigma_utm Eq_utm s1) (idSubst_utm sigma_utm Eq_utm s2)
  end.

Lemma upExtRen_utm_utm (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_utm_utm xi x = upRen_utm_utm zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_utm (xi_utm : nat -> nat) (zeta_utm : nat -> nat)
(Eq_utm : forall x, xi_utm x = zeta_utm x) (s : utm) {struct s} :
ren_utm xi_utm s = ren_utm zeta_utm s :=
  match s with
  | var_utm s0 => ap (var_utm) (Eq_utm s0)
  | ULam s0 =>
      congr_ULam
        (extRen_utm (upRen_utm_utm xi_utm) (upRen_utm_utm zeta_utm)
           (upExtRen_utm_utm _ _ Eq_utm) s0)
  | UApp s0 s1 =>
      congr_UApp (extRen_utm xi_utm zeta_utm Eq_utm s0)
        (extRen_utm xi_utm zeta_utm Eq_utm s1)
  | UTru => congr_UTru
  | UFls => congr_UFls
  | UIf s0 s1 s2 =>
      congr_UIf (extRen_utm xi_utm zeta_utm Eq_utm s0)
        (extRen_utm xi_utm zeta_utm Eq_utm s1)
        (extRen_utm xi_utm zeta_utm Eq_utm s2)
  end.

Lemma upExt_utm_utm (sigma : nat -> utm) (tau : nat -> utm)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_utm_utm sigma x = up_utm_utm tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_utm shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_utm (sigma_utm : nat -> utm) (tau_utm : nat -> utm)
(Eq_utm : forall x, sigma_utm x = tau_utm x) (s : utm) {struct s} :
subst_utm sigma_utm s = subst_utm tau_utm s :=
  match s with
  | var_utm s0 => Eq_utm s0
  | ULam s0 =>
      congr_ULam
        (ext_utm (up_utm_utm sigma_utm) (up_utm_utm tau_utm)
           (upExt_utm_utm _ _ Eq_utm) s0)
  | UApp s0 s1 =>
      congr_UApp (ext_utm sigma_utm tau_utm Eq_utm s0)
        (ext_utm sigma_utm tau_utm Eq_utm s1)
  | UTru => congr_UTru
  | UFls => congr_UFls
  | UIf s0 s1 s2 =>
      congr_UIf (ext_utm sigma_utm tau_utm Eq_utm s0)
        (ext_utm sigma_utm tau_utm Eq_utm s1)
        (ext_utm sigma_utm tau_utm Eq_utm s2)
  end.

Lemma up_ren_ren_utm_utm (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_utm_utm zeta) (upRen_utm_utm xi) x = upRen_utm_utm rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_utm (xi_utm : nat -> nat) (zeta_utm : nat -> nat)
(rho_utm : nat -> nat)
(Eq_utm : forall x, funcomp zeta_utm xi_utm x = rho_utm x) (s : utm) {struct
 s} : ren_utm zeta_utm (ren_utm xi_utm s) = ren_utm rho_utm s :=
  match s with
  | var_utm s0 => ap (var_utm) (Eq_utm s0)
  | ULam s0 =>
      congr_ULam
        (compRenRen_utm (upRen_utm_utm xi_utm) (upRen_utm_utm zeta_utm)
           (upRen_utm_utm rho_utm) (up_ren_ren _ _ _ Eq_utm) s0)
  | UApp s0 s1 =>
      congr_UApp (compRenRen_utm xi_utm zeta_utm rho_utm Eq_utm s0)
        (compRenRen_utm xi_utm zeta_utm rho_utm Eq_utm s1)
  | UTru => congr_UTru
  | UFls => congr_UFls
  | UIf s0 s1 s2 =>
      congr_UIf (compRenRen_utm xi_utm zeta_utm rho_utm Eq_utm s0)
        (compRenRen_utm xi_utm zeta_utm rho_utm Eq_utm s1)
        (compRenRen_utm xi_utm zeta_utm rho_utm Eq_utm s2)
  end.

Lemma up_ren_subst_utm_utm (xi : nat -> nat) (tau : nat -> utm)
  (theta : nat -> utm) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_utm_utm tau) (upRen_utm_utm xi) x = up_utm_utm theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_utm shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_utm (xi_utm : nat -> nat) (tau_utm : nat -> utm)
(theta_utm : nat -> utm)
(Eq_utm : forall x, funcomp tau_utm xi_utm x = theta_utm x) (s : utm) {struct
 s} : subst_utm tau_utm (ren_utm xi_utm s) = subst_utm theta_utm s :=
  match s with
  | var_utm s0 => Eq_utm s0
  | ULam s0 =>
      congr_ULam
        (compRenSubst_utm (upRen_utm_utm xi_utm) (up_utm_utm tau_utm)
           (up_utm_utm theta_utm) (up_ren_subst_utm_utm _ _ _ Eq_utm) s0)
  | UApp s0 s1 =>
      congr_UApp (compRenSubst_utm xi_utm tau_utm theta_utm Eq_utm s0)
        (compRenSubst_utm xi_utm tau_utm theta_utm Eq_utm s1)
  | UTru => congr_UTru
  | UFls => congr_UFls
  | UIf s0 s1 s2 =>
      congr_UIf (compRenSubst_utm xi_utm tau_utm theta_utm Eq_utm s0)
        (compRenSubst_utm xi_utm tau_utm theta_utm Eq_utm s1)
        (compRenSubst_utm xi_utm tau_utm theta_utm Eq_utm s2)
  end.

Lemma up_subst_ren_utm_utm (sigma : nat -> utm) (zeta_utm : nat -> nat)
  (theta : nat -> utm)
  (Eq : forall x, funcomp (ren_utm zeta_utm) sigma x = theta x) :
  forall x,
  funcomp (ren_utm (upRen_utm_utm zeta_utm)) (up_utm_utm sigma) x =
  up_utm_utm theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_utm shift (upRen_utm_utm zeta_utm)
                (funcomp shift zeta_utm) (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_utm zeta_utm shift (funcomp shift zeta_utm)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_utm shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_utm (sigma_utm : nat -> utm) (zeta_utm : nat -> nat)
(theta_utm : nat -> utm)
(Eq_utm : forall x, funcomp (ren_utm zeta_utm) sigma_utm x = theta_utm x)
(s : utm) {struct s} :
ren_utm zeta_utm (subst_utm sigma_utm s) = subst_utm theta_utm s :=
  match s with
  | var_utm s0 => Eq_utm s0
  | ULam s0 =>
      congr_ULam
        (compSubstRen_utm (up_utm_utm sigma_utm) (upRen_utm_utm zeta_utm)
           (up_utm_utm theta_utm) (up_subst_ren_utm_utm _ _ _ Eq_utm) s0)
  | UApp s0 s1 =>
      congr_UApp (compSubstRen_utm sigma_utm zeta_utm theta_utm Eq_utm s0)
        (compSubstRen_utm sigma_utm zeta_utm theta_utm Eq_utm s1)
  | UTru => congr_UTru
  | UFls => congr_UFls
  | UIf s0 s1 s2 =>
      congr_UIf (compSubstRen_utm sigma_utm zeta_utm theta_utm Eq_utm s0)
        (compSubstRen_utm sigma_utm zeta_utm theta_utm Eq_utm s1)
        (compSubstRen_utm sigma_utm zeta_utm theta_utm Eq_utm s2)
  end.

Lemma up_subst_subst_utm_utm (sigma : nat -> utm) (tau_utm : nat -> utm)
  (theta : nat -> utm)
  (Eq : forall x, funcomp (subst_utm tau_utm) sigma x = theta x) :
  forall x,
  funcomp (subst_utm (up_utm_utm tau_utm)) (up_utm_utm sigma) x =
  up_utm_utm theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_utm shift (up_utm_utm tau_utm)
                (funcomp (up_utm_utm tau_utm) shift) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_utm tau_utm shift
                      (funcomp (ren_utm shift) tau_utm) (fun x => eq_refl)
                      (sigma n'))) (ap (ren_utm shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_utm (sigma_utm : nat -> utm) (tau_utm : nat -> utm)
(theta_utm : nat -> utm)
(Eq_utm : forall x, funcomp (subst_utm tau_utm) sigma_utm x = theta_utm x)
(s : utm) {struct s} :
subst_utm tau_utm (subst_utm sigma_utm s) = subst_utm theta_utm s :=
  match s with
  | var_utm s0 => Eq_utm s0
  | ULam s0 =>
      congr_ULam
        (compSubstSubst_utm (up_utm_utm sigma_utm) (up_utm_utm tau_utm)
           (up_utm_utm theta_utm) (up_subst_subst_utm_utm _ _ _ Eq_utm) s0)
  | UApp s0 s1 =>
      congr_UApp (compSubstSubst_utm sigma_utm tau_utm theta_utm Eq_utm s0)
        (compSubstSubst_utm sigma_utm tau_utm theta_utm Eq_utm s1)
  | UTru => congr_UTru
  | UFls => congr_UFls
  | UIf s0 s1 s2 =>
      congr_UIf (compSubstSubst_utm sigma_utm tau_utm theta_utm Eq_utm s0)
        (compSubstSubst_utm sigma_utm tau_utm theta_utm Eq_utm s1)
        (compSubstSubst_utm sigma_utm tau_utm theta_utm Eq_utm s2)
  end.

Lemma renRen_utm (xi_utm : nat -> nat) (zeta_utm : nat -> nat) (s : utm) :
  ren_utm zeta_utm (ren_utm xi_utm s) = ren_utm (funcomp zeta_utm xi_utm) s.
Proof.
exact (compRenRen_utm xi_utm zeta_utm _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_utm_pointwise (xi_utm : nat -> nat) (zeta_utm : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_utm zeta_utm) (ren_utm xi_utm))
    (ren_utm (funcomp zeta_utm xi_utm)).
Proof.
exact (fun s => compRenRen_utm xi_utm zeta_utm _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_utm (xi_utm : nat -> nat) (tau_utm : nat -> utm) (s : utm) :
  subst_utm tau_utm (ren_utm xi_utm s) = subst_utm (funcomp tau_utm xi_utm) s.
Proof.
exact (compRenSubst_utm xi_utm tau_utm _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_utm_pointwise (xi_utm : nat -> nat) (tau_utm : nat -> utm) :
  pointwise_relation _ eq (funcomp (subst_utm tau_utm) (ren_utm xi_utm))
    (subst_utm (funcomp tau_utm xi_utm)).
Proof.
exact (fun s => compRenSubst_utm xi_utm tau_utm _ (fun n => eq_refl) s).
Qed.

Lemma substRen_utm (sigma_utm : nat -> utm) (zeta_utm : nat -> nat) (s : utm)
  :
  ren_utm zeta_utm (subst_utm sigma_utm s) =
  subst_utm (funcomp (ren_utm zeta_utm) sigma_utm) s.
Proof.
exact (compSubstRen_utm sigma_utm zeta_utm _ (fun n => eq_refl) s).
Qed.

Lemma substRen_utm_pointwise (sigma_utm : nat -> utm) (zeta_utm : nat -> nat)
  :
  pointwise_relation _ eq (funcomp (ren_utm zeta_utm) (subst_utm sigma_utm))
    (subst_utm (funcomp (ren_utm zeta_utm) sigma_utm)).
Proof.
exact (fun s => compSubstRen_utm sigma_utm zeta_utm _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_utm (sigma_utm : nat -> utm) (tau_utm : nat -> utm)
  (s : utm) :
  subst_utm tau_utm (subst_utm sigma_utm s) =
  subst_utm (funcomp (subst_utm tau_utm) sigma_utm) s.
Proof.
exact (compSubstSubst_utm sigma_utm tau_utm _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_utm_pointwise (sigma_utm : nat -> utm)
  (tau_utm : nat -> utm) :
  pointwise_relation _ eq (funcomp (subst_utm tau_utm) (subst_utm sigma_utm))
    (subst_utm (funcomp (subst_utm tau_utm) sigma_utm)).
Proof.
exact (fun s => compSubstSubst_utm sigma_utm tau_utm _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_utm_utm (xi : nat -> nat) (sigma : nat -> utm)
  (Eq : forall x, funcomp (var_utm) xi x = sigma x) :
  forall x, funcomp (var_utm) (upRen_utm_utm xi) x = up_utm_utm sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_utm shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_utm (xi_utm : nat -> nat) (sigma_utm : nat -> utm)
(Eq_utm : forall x, funcomp (var_utm) xi_utm x = sigma_utm x) (s : utm)
{struct s} : ren_utm xi_utm s = subst_utm sigma_utm s :=
  match s with
  | var_utm s0 => Eq_utm s0
  | ULam s0 =>
      congr_ULam
        (rinst_inst_utm (upRen_utm_utm xi_utm) (up_utm_utm sigma_utm)
           (rinstInst_up_utm_utm _ _ Eq_utm) s0)
  | UApp s0 s1 =>
      congr_UApp (rinst_inst_utm xi_utm sigma_utm Eq_utm s0)
        (rinst_inst_utm xi_utm sigma_utm Eq_utm s1)
  | UTru => congr_UTru
  | UFls => congr_UFls
  | UIf s0 s1 s2 =>
      congr_UIf (rinst_inst_utm xi_utm sigma_utm Eq_utm s0)
        (rinst_inst_utm xi_utm sigma_utm Eq_utm s1)
        (rinst_inst_utm xi_utm sigma_utm Eq_utm s2)
  end.

Lemma rinstInst'_utm (xi_utm : nat -> nat) (s : utm) :
  ren_utm xi_utm s = subst_utm (funcomp (var_utm) xi_utm) s.
Proof.
exact (rinst_inst_utm xi_utm _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_utm_pointwise (xi_utm : nat -> nat) :
  pointwise_relation _ eq (ren_utm xi_utm)
    (subst_utm (funcomp (var_utm) xi_utm)).
Proof.
exact (fun s => rinst_inst_utm xi_utm _ (fun n => eq_refl) s).
Qed.

Lemma instId'_utm (s : utm) : subst_utm (var_utm) s = s.
Proof.
exact (idSubst_utm (var_utm) (fun n => eq_refl) s).
Qed.

Lemma instId'_utm_pointwise :
  pointwise_relation _ eq (subst_utm (var_utm)) id.
Proof.
exact (fun s => idSubst_utm (var_utm) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_utm (s : utm) : ren_utm id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_utm s) (rinstInst'_utm id s)).
Qed.

Lemma rinstId'_utm_pointwise : pointwise_relation _ eq (@ren_utm id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_utm s) (rinstInst'_utm id s)).
Qed.

Lemma varL'_utm (sigma_utm : nat -> utm) (x : nat) :
  subst_utm sigma_utm (var_utm x) = sigma_utm x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_utm_pointwise (sigma_utm : nat -> utm) :
  pointwise_relation _ eq (funcomp (subst_utm sigma_utm) (var_utm)) sigma_utm.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_utm (xi_utm : nat -> nat) (x : nat) :
  ren_utm xi_utm (var_utm x) = var_utm (xi_utm x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_utm_pointwise (xi_utm : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_utm xi_utm) (var_utm))
    (funcomp (var_utm) xi_utm).
Proof.
exact (fun x => eq_refl).
Qed.

Class Up_utm X Y :=
    up_utm : X -> Y.

#[global] Instance Subst_utm : (Subst1 _ _ _) := @subst_utm.

#[global] Instance Up_utm_utm : (Up_utm _ _) := @up_utm_utm.

#[global] Instance Ren_utm : (Ren1 _ _ _) := @ren_utm.

#[global]
Instance VarInstance_utm : (Var _ _) := @var_utm.

Notation "s [ sigma_utm ]" := (subst_utm sigma_utm s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__utm" := up_utm (only printing)  : subst_scope.

Notation "↑__utm" := up_utm_utm (only printing)  : subst_scope.

Notation "s ⟨ xi_utm ⟩" := (ren_utm xi_utm s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := var_utm ( at level 1, only printing)  : subst_scope.

Notation "x '__utm'" := (@ids _ _ VarInstance_utm x)
( at level 5, format "x __utm", only printing)  : subst_scope.

Notation "x '__utm'" := (var_utm x) ( at level 5, format "x __utm")  :
subst_scope.

#[global]
Instance subst_utm_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_utm)).
Proof.
exact (fun f_utm g_utm Eq_utm s t Eq_st =>
       eq_ind s (fun t' => subst_utm f_utm s = subst_utm g_utm t')
         (ext_utm f_utm g_utm Eq_utm s) t Eq_st).
Qed.

#[global]
Instance subst_utm_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_utm)).
Proof.
exact (fun f_utm g_utm Eq_utm s => ext_utm f_utm g_utm Eq_utm s).
Qed.

#[global]
Instance ren_utm_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq)) (@ren_utm)).
Proof.
exact (fun f_utm g_utm Eq_utm s t Eq_st =>
       eq_ind s (fun t' => ren_utm f_utm s = ren_utm g_utm t')
         (extRen_utm f_utm g_utm Eq_utm s) t Eq_st).
Qed.

#[global]
Instance ren_utm_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_utm)).
Proof.
exact (fun f_utm g_utm Eq_utm s => extRen_utm f_utm g_utm Eq_utm s).
Qed.

Ltac auto_unfold := repeat
                     unfold VarInstance_utm, Var, ids, Ren_utm, Ren1, ren1,
                      Up_utm_utm, Up_utm, up_utm, Subst_utm, Subst1, subst1.

Tactic Notation "auto_unfold" "in" "*" := repeat
                                           unfold VarInstance_utm, Var, ids,
                                            Ren_utm, Ren1, ren1, Up_utm_utm,
                                            Up_utm, up_utm, Subst_utm,
                                            Subst1, subst1 in *.

Ltac asimpl' := repeat (first
                 [ progress setoid_rewrite substSubst_utm_pointwise
                 | progress setoid_rewrite substSubst_utm
                 | progress setoid_rewrite substRen_utm_pointwise
                 | progress setoid_rewrite substRen_utm
                 | progress setoid_rewrite renSubst_utm_pointwise
                 | progress setoid_rewrite renSubst_utm
                 | progress setoid_rewrite renRen'_utm_pointwise
                 | progress setoid_rewrite renRen_utm
                 | progress setoid_rewrite varLRen'_utm_pointwise
                 | progress setoid_rewrite varLRen'_utm
                 | progress setoid_rewrite varL'_utm_pointwise
                 | progress setoid_rewrite varL'_utm
                 | progress setoid_rewrite rinstId'_utm_pointwise
                 | progress setoid_rewrite rinstId'_utm
                 | progress setoid_rewrite instId'_utm_pointwise
                 | progress setoid_rewrite instId'_utm
                 | progress unfold up_utm_utm, upRen_utm_utm, up_ren
                 | progress cbn[subst_utm ren_utm]
                 | progress fsimpl ]).

Ltac asimpl := check_no_evars;
                repeat
                 unfold VarInstance_utm, Var, ids, Ren_utm, Ren1, ren1,
                  Up_utm_utm, Up_utm, up_utm, Subst_utm, Subst1, subst1 
                  in *; asimpl'; minimize.

Tactic Notation "asimpl" "in" hyp(J) := revert J; asimpl; intros J.

Tactic Notation "auto_case" := auto_case ltac:(asimpl; cbn; eauto).

Ltac substify := auto_unfold; try setoid_rewrite rinstInst'_utm_pointwise;
                  try setoid_rewrite rinstInst'_utm.

Ltac renamify := auto_unfold;
                  try setoid_rewrite_left rinstInst'_utm_pointwise;
                  try setoid_rewrite_left rinstInst'_utm.

End Core.

Module Extra.

Import Core.

#[global] Hint Opaque subst_utm: rewrite.

#[global] Hint Opaque ren_utm: rewrite.

End Extra.

Module interface.

Export Core.

Export Extra.

End interface.

Export interface.

