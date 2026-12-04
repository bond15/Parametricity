(* A single higher-order axiom for garbage collection by the generic
   allocator. Clients instantiate it at a payload, answer, and computation. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra Algebra.
From Revive.FreshParam.Codexv2.Research.Boundary Require UniformContexts.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import TypeInstances.
Import ListNotations.

Definition dictionary D X := TProd (TU (TArr X (FTy D))) (TU (TArr D (optional X))).
Definition generator D := TU (TAllV (FTy (dictionary (ren_vty shift id D) (var_vty 0)))).
Definition operation X B g := TAppC (TAppV (Force g) X) B.
Definition invoke D X B g m := App (operation X B g) (VThunk (Lam (dictionary D X) m)).
Definition instance D X B g := PAllV (TU B) (PEqC B
  (invoke D X B (ren_vl id id shift g) (Force (var_vl 1))) (Force (var_vl 0))).
Definition law D g := PAllTV (PAllTC (instance (ren_vty shift shift D) (var_vty 0) (var_cty 0) (ren_vl shift shift id g))).

Lemma F_sub a b A : subst_cty a b (FTy A)=FTy (subst_vty a b A).
Proof. unfold FTy;cbn [subst_cty subst_vty];rewrite shift_subC;reflexivity. Qed.
Lemma dict_sub a b D X : subst_vty a b (dictionary D X)=dictionary (subst_vty a b D) (subst_vty a b X).
Proof. unfold dictionary;cbn [subst_vty subst_cty];rewrite F_sub,optional_sub;reflexivity. Qed.
Lemma gen_at D X : vinst (FTy (dictionary (ren_vty shift id D) (var_vty 0))) X=FTy (dictionary D X).
Proof. unfold vinst;rewrite F_sub,dict_sub,dropV;reflexivity. Qed.
Lemma typed_operation G D X B g : G ⊢PLv g:generator D -> plV X=true -> plC B=true ->
 G ⊢PLc operation X B g:TArr (TU (TArr (dictionary D X) B)) B.
Proof.
 intros T U V;unfold operation;rewrite <-(FTy_inst (dictionary D X) B);apply T_TAppC;[exact V|].
 change (G ⊢PLc TAppV (Force g) X:FTy (dictionary D X)).
 rewrite <-(gen_at D X);apply T_TAppV;[exact U|apply T_Force,T].
Qed.

Lemma instance_types D X B g a b :
 sf a b (instance D X B g)=instance (subst_vty a b D) (subst_vty a b X) (subst_cty a b B) (sv a b g).
Proof. unfold instance,PEqC,invoke,operation;cbn [sf sv sc subst_cty subst_vty];rewrite dict_sub,sv_shift;reflexivity. Qed.
Lemma law_at_payload D g X :
 instP_vty (PAllTC (instance (ren_vty shift shift D) (var_vty 0) (var_cty 0) (ren_vl shift shift id g))) X =
 PAllTC (instance (ren_vty id shift D) (ren_vty id shift X) (var_cty 0) (ren_vl id shift id g)).
Proof.
 unfold instP_vty;rewrite <-sf_sub;cbn [sf];rewrite instance_types;f_equal;f_equal.
 - rewrite renSubst_vty,rinstInst'_vty;apply ext_vty;reflexivity.
 - rewrite (proj1 sv_sc),renSubst_vl,rinstInst'_vl;apply ext_vl;reflexivity.
Qed.
Lemma law_at_answer D X g B :
 instP_cty (instance (ren_vty id shift D) (ren_vty id shift X) (var_cty 0) (ren_vl id shift id g)) B=instance D X B g.
Proof.
 unfold instP_cty;rewrite <-sf_sub,instance_types,!dropC;f_equal;rewrite (proj1 sv_sc),renSubst_vl;apply idSubst_vl;reflexivity.
Qed.
Lemma law_at G Δ H D g X B : plV X=true -> plC B=true -> G ⨾ Δ ⨾ H ⊩ law D g ->
 G ⨾ Δ ⨾ H ⊩ instance D X B g.
Proof.
 intros Xp Bp P;pose proof (D_AllTVE _ _ _ _ _ P Xp) as Q;rewrite law_at_payload in Q.
 pose proof (D_AllTCE _ _ _ _ _ Q Bp) as R;now rewrite law_at_answer in R.
Qed.
Lemma at_value D X B g v :
 instP_vl (PEqC B (invoke D X B (ren_vl id id shift g) (Force (var_vl 1))) (Force (var_vl 0))) v =
 PEqC B (invoke D X B g (Force (ren_vl id id shift v))) (Force v).
Proof.
 unfold instP_vl,PEqC,invoke,operation;cbn [subst_ltm subst_vl subst_cm];rewrite ?instId'_cty,?instId'_vty.
 rewrite renSubst_vl;assert (E:forall x,subst_vl (funcomp var_vty id) (funcomp var_cty id) (funcomp (scons v var_vl) shift) x=x)
 by (intro;apply idSubst_vl;reflexivity);rewrite E;reflexivity.
Qed.
Lemma dict_pure D X : plV D=true -> plV X=true -> plV (dictionary D X)=true.
Proof. intros P Q;unfold dictionary,FTy,optional;cbn;rewrite !(proj1 pl_ren),P,Q;reflexivity. Qed.
Theorem discard G Δ H D X B g m : plV D=true -> plV X=true -> plC B=true ->
 G ⊢PLv g:generator D -> G ⊢PLc m:B -> G ⨾ Δ ⨾ H ⊩ law D g ->
 G ⨾ Δ ⨾ H ⊩ PEqC B (invoke D X B g (ren_cm id id shift m)) m.
Proof.
 intros DP XP BP GT MT Law.
 pose proof (law_at _ _ _ _ _ _ _ XP BP Law) as Q.
 pose proof (D_AllVE _ _ _ _ _ (VThunk m) Q (T_Thunk _ _ _ _ _ MT)) as R.
 unfold instance in R;rewrite at_value in R.
 set (Dty:=dictionary D X);assert (Pd:plV Dty=true) by (apply dict_pure;assumption).
 assert (MW : Dty::G ⊢PLc ren_cm id id shift m:B).
 { pose proof (weakenV _ Dty _ _ (T_Thunk _ _ _ _ _ MT)) as U;inversion U;subst;assumption. }
 assert (C : G ⨾ Δ ⨾ H ⊩ PEqC B (invoke D X B g (Force (ren_vl id id shift (VThunk m))))
     (invoke D X B g (ren_cm id id shift m))).
 { apply UniformContexts.unary_arg with (A:=TU(TArr Dty B)).
   - apply typed_operation;assumption.
   - apply T_Thunk,T_Lam;[exact Pd|apply T_Force,T_Thunk,MW].
   - apply D_XiLam;[apply L_Eq;apply T_Thunk;[apply T_Force,T_Thunk,MW|exact MW]|apply D_BetaU;exact MW]. }
 assert (IL:G ⊢PLc invoke D X B g (ren_cm id id shift m):B)
 by (eapply T_App;[eapply typed_operation;eassumption|apply T_Thunk,T_Lam;assumption]).
 assert (IT:G ⊢PLc invoke D X B g (Force (ren_vl id id shift (VThunk m))):B)
 by (eapply T_App;[eapply typed_operation;eassumption|apply T_Thunk,T_Lam;[exact Pd|apply T_Force,T_Thunk,MW]]).
 eapply eq_trans;[eapply eq_sym;[apply T_Thunk,IT|exact C]| |apply T_Thunk,IL].
 eapply eq_trans;[exact R|apply D_BetaU,MT|apply T_Thunk,IT].
Qed.
Print Assumptions discard.

Lemma instance_formation G Δ D X B g : plV D = true -> plV X = true -> plC B = true ->
 G ⊢PLv g : generator D -> G ⨾ Δ ⊢ₗ instance D X B g : LProp.
Proof.
 intros P Q R Tg. apply L_AllV;[exact R|]. apply L_Eq;apply T_Thunk.
 - eapply T_App.
   + apply typed_operation;[apply weakenV,Tg|exact Q|exact R].
   + apply T_Thunk,T_Lam;[apply dict_pure;assumption|].
     apply T_Force,T_Var;reflexivity.
 - apply T_Force,T_Var;reflexivity.
Qed.
Lemma generator_ren a b D : ren_vty a b (generator D)=generator (ren_vty a b D).
Proof.
 unfold generator,dictionary,FTy,optional. cbn. asimpl. reflexivity.
Qed.
Theorem formation G Δ D g : plV D = true -> G ⊢PLv g : generator D -> G ⨾ Δ ⊢ₗ law D g : LProp.
Proof.
 intros P T. apply L_AllTV,L_AllTC,instance_formation;[now rewrite (proj1 pl_ren)|reflexivity|reflexivity|].
 pose proof (typed_shiftV _ _ _ _ _ T) as V.
 pose proof (typed_shiftC _ _ _ _ _ V) as C.
 rewrite renRen_vty,renRen_vl in C. rewrite <-generator_ren.
 exact C.
Qed.
Print Assumptions formation.
