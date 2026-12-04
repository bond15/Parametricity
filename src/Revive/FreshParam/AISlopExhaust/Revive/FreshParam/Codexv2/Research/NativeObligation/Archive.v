(* Realization of the entire modal deduction calculus in the original
   archived target. Its fresh rule is derived from XiNew with scoped
   hypotheses. The implementation never invokes F_Alloc or F_IdExt. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.NativeProof.Archive Require Current.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import Rule Modality Translation Deduction.
Import ListNotations.
Module E := Current.E.
Module N := Current.Native.
Module F := Current.F.

Lemma formation G D p t : fltyped G D p t -> F.fltyped G D (Current.include_formula p) t.
Proof. induction 1;cbn;try solve[econstructor;eauto]. Qed.

Lemma conditional_new G D H A B m n :
 TCase A::G ⊢Fc m:B -> TCase A::G ⊢Fc n:B ->
 F.fderiv G D H (E.PImp (E.PAllV (TCase A) (N.PEqC B m n)) (N.PEqC B (New A m) (New A n))).
Proof.
 intros M W;apply F.F_ImpI,F.F_XiNew;[apply F.FL_Eq;apply T_Thunk;assumption|].
 set (p:=N.PEqC B m n).
 assert (Q : F.fderiv (TCase A::G) D (map N.lift_vl (E.PAllV (TCase A) p::H))
                      (N.lift_vl (E.PAllV (TCase A) p))) by (apply F.F_Hyp;left;reflexivity).
 unfold N.lift_vl in Q;cbn [E.ren_ltm ren_vty] in Q;rewrite rinstId'_vty in Q.
 pose proof (F.F_AllVE _ _ _ _ _ (var_vl 0) Q ltac:(apply T_Var;reflexivity)) as X.
 unfold N.instP_vl in X;rewrite E.renSubst_ltm in X.
 match type of X with F.fderiv _ _ _ ?r=>replace r with p in X end;[exact X|].
 symmetry;apply E.idSubst_ltm;intros [|i];reflexivity.
Qed.
Theorem realizes G D H p : proves G D H p ->
 F.fderiv G D (map Current.include_formula H) (Current.include_formula p).
Proof.
 unfold proves;induction 1;cbn [Current.include_formula map] in *.
 - destruct H;[apply F.F_BetaU|apply F.F_NewDrop|apply conditional_new];assumption.
 - apply F.F_Hyp,in_map;assumption.
 - eapply F.F_Conv;[exact IHfderiv|apply Current.conversion;assumption].
 - apply F.F_ImpI,IHfderiv.
 - eapply F.F_ImpE;eassumption.
 - apply F.F_AllVI;unfold lift_vl,N.lift_vl in *;rewrite <-Current.lift_assumptions;assumption.
 - rewrite Current.inst_value;eapply F.F_AllVE;eassumption.
 - apply F.F_AllLI;unfold lift_ltm,N.lift_ltm in *;rewrite <-Current.lift_assumptions;assumption.
 - rewrite Current.inst_predicate;eapply F.F_AllLE;[exact IHfderiv|apply formation;assumption].
 - apply F.F_AllTVI;unfold lift_vty,N.lift_vty in *;rewrite <-Current.lift_assumptions;assumption.
 - rewrite Current.inst_vtype;apply F.F_AllTVE;assumption.
 - apply F.F_AllTCI;unfold lift_cty,N.lift_cty in *;rewrite <-Current.lift_assumptions;assumption.
 - rewrite Current.inst_ctype;apply F.F_AllTCE;assumption.
 - apply F.F_Refl;assumption.
 - rewrite Current.inst_value;eapply F.F_Subst;[eapply formation;eassumption|exact IHfderiv1|now rewrite <-Current.inst_value].
Qed.
Corollary modal_deduction G D H p : deduction G D H p ->
 F.fderiv G D (map Current.include_formula (canonical D H)) (Current.include_formula (translate p)).
Proof. intros P;apply realizes,closed_preservation,P. Qed.
Print Assumptions modal_deduction.
