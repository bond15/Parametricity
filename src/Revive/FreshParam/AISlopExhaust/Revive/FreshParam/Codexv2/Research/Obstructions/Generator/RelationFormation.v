(* Formation of the ordinary relational interpretation in an arbitrary
   native term and predicate context. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Reindex.
Import ListNotations.

Record well G D r := {
 values:forall i,G ⨾ D ⊢ₗF vRel r i:Rel (vL r i) (vR r i);
 computations:forall i,G ⨾ D ⊢ₗF cRel r i:CRel (cL r i) (cR r i)
}.
Lemma weaken_many_scope G (K:list vty) : ren_ok id id (fun i=>length K+i) G (K++G).
Proof. intro i;rewrite nth_error_app2 by lia;replace (length K + i-length K) with i by lia.
 destruct (nth_error G i);cbn;[rewrite rinstId'_vty|];reflexivity. Qed.
Lemma well_prefix G D r K : well G D r -> well (K++G) D (envV (length K) r).
Proof.
 intros [V C];constructor;intro i;cbn [vRel cRel vL vR cL cR envV];
 match goal with |- _ ⨾ _ ⊢ₗF _ : ?t => rewrite <-(rinstId'_lty t) end;
 eapply retype_native;[apply V|apply weaken_many_scope|apply lscope_id|apply C|apply weaken_many_scope|apply lscope_id].
Qed.
Lemma twice_vty A : ren_vty shift id (ren_vty shift id A)=ren_vty sh2 id A.
Proof. rewrite renRen_vty;apply extRen_vty;reflexivity. Qed.
Lemma twice_cty A : ren_vty id shift (ren_vty id shift A)=ren_vty id sh2 A.
Proof. rewrite renRen_vty;apply extRen_vty;reflexivity. Qed.
Lemma twice_vsort t : ren_lty shift id (ren_lty shift id t)=ren_lty sh2 id t.
Proof. rewrite renRen_lty;apply extRen_lty;reflexivity. Qed.
Lemma twice_csort t : ren_lty id shift (ren_lty id shift t)=ren_lty id sh2 t.
Proof. rewrite renRen_lty;apply extRen_lty;reflexivity. Qed.
Lemma ren2V G : ren_ok sh2 id id G (shiftV (shiftV G)).
Proof. intro i;change (nth_error (shiftV (shiftV G)) i=option_map (ren_vty sh2 id) (nth_error G i));unfold shiftV;rewrite !nth_error_map;destruct (nth_error G i);cbn;[rewrite twice_vty|];reflexivity. Qed.
Lemma ren2C G : ren_ok id sh2 id G (shiftC (shiftC G)).
Proof. intro i;change (nth_error (shiftC (shiftC G)) i=option_map (ren_vty id sh2) (nth_error G i));unfold shiftC;rewrite !nth_error_map;destruct (nth_error G i);cbn;[rewrite twice_cty|];reflexivity. Qed.
Lemma lren2V t D : lscope sh2 id shift D (t::shiftLV (shiftLV D)).
Proof. intro i;change (nth_error (shiftLV (shiftLV D)) i=option_map (ren_lty sh2 id) (nth_error D i));unfold shiftLV;rewrite !nth_error_map;
 destruct (nth_error D i);cbn;[rewrite twice_vsort|];reflexivity. Qed.
Lemma lren2C t D : lscope id sh2 shift D (t::shiftLC (shiftLC D)).
Proof. intro i;change (nth_error (shiftLC (shiftLC D)) i=option_map (ren_lty id sh2) (nth_error D i));unfold shiftLC;rewrite !nth_error_map;
 destruct (nth_error D i);cbn;[rewrite twice_csort|];reflexivity. Qed.
Lemma well_extV G D r : well G D r ->
 well (shiftV (shiftV G)) (Rel (var_vty 1) (var_vty 0)::shiftLV (shiftLV D)) (extV r).
Proof.
 intros [V C];constructor;[intros [|i]|intro i];[apply FL_Var;reflexivity| |];
 first [exact (retype_native _ _ _ _ (V i) _ _ _ _ _ _ (ren2V G) (lren2V _ D))
       |exact (retype_native _ _ _ _ (C i) _ _ _ _ _ _ (ren2V G) (lren2V _ D))].
Qed.
Lemma well_extC G D r : well G D r ->
 well (shiftC (shiftC G)) (CRel (var_cty 1) (var_cty 0)::shiftLC (shiftLC D)) (extC r).
Proof.
 intros [V C];constructor;[intro i|intros [|i]];[|apply FL_Var;reflexivity|];
 first [exact (retype_native _ _ _ _ (V i) _ _ _ _ _ _ (ren2C G) (lren2C _ D))
       |exact (retype_native _ _ _ _ (C i) _ _ _ _ _ _ (ren2C G) (lren2C _ D))].
Qed.
Lemma eq_typed G D A : G ⨾ D ⊢ₗF eqR A:Rel A A.
Proof. apply FL_LamV,FL_LamV,FL_Eq;apply T_Var;reflexivity. Qed.
Lemma well_eq G D : well G D eqEnv.
Proof. constructor;intro;apply eq_typed. Qed.
Lemma and_typed G D p q : G ⨾ D ⊢ₗF p:LProp -> G ⨾ D ⊢ₗF q:LProp -> G ⨾ D ⊢ₗF PAnd p q:LProp.
Proof.
 intros P Q;apply FL_AllL,FL_Imp;[apply FL_Imp;[|apply FL_Imp]|];try (apply FL_Var;reflexivity).
 - exact (retype_native _ _ _ _ P _ _ _ _ _ _ (same_scope G) (lscope_wk _ _)).
 - exact (retype_native _ _ _ _ Q _ _ _ _ _ _ (same_scope G) (lscope_wk _ _)).
Qed.
Lemma ex_typed G D A p : A::G ⨾ D ⊢ₗF p:LProp -> G ⨾ D ⊢ₗF PExV A p:LProp.
Proof.
 intro P;apply FL_AllL,FL_Imp;[apply FL_AllV,FL_Imp|];try (apply FL_Var;reflexivity).
 exact (retype_native _ _ _ _ P _ _ _ _ _ _ (same_scope (A::G)) (lscope_wk _ _)).
Qed.
Lemma app_typed G D A B q x y : G ⨾ D ⊢ₗF q:Rel A B -> G ⊢Fv x:A -> G ⊢Fv y:B -> G ⨾ D ⊢ₗF app2 q x y:LProp.
Proof. intros Q X Y;eapply FL_AppV;[eapply FL_AppV;[exact Q|exact X]|exact Y]. Qed.
Lemma call_typed G D A B q m n : G ⨾ D ⊢ₗF q:CRel A B -> G ⊢Fc m:A -> G ⊢Fc n:B -> G ⨾ D ⊢ₗF appC q m n:LProp.
Proof. intros Q X Y;eapply app_typed;[exact Q|apply T_Thunk,X|apply T_Thunk,Y]. Qed.
Lemma crel_typed G D A B q : G ⨾ D ⊢ₗF q:CRel A B -> G ⨾ D ⊢ₗF CompRel A B q:LProp.
Proof. intro Q;apply and_typed;[eapply call_typed;[exact Q|apply T_Err;exact I|apply T_Err;exact I]|apply FL_Adm,Q]. Qed.

Lemma bind_v B a b k :
 vinst (ren_cty (up_ren sh2) id (subst_cty (up_vty_vty a) (up_vty_cty b) B)) (var_vty k)=
 subst_cty (scons (var_vty k) (fun i=>ren_vty sh2 id (a i))) (fun i=>ren_cty sh2 id (b i)) B.
Proof.
 unfold vinst;rewrite renSubst_cty,substSubst_cty;apply ext_cty;
 [intros [|i];[reflexivity|]|intro i];
 unfold funcomp,up_vty_vty,up_vty_cty,scons;cbn;rewrite ?renSubst_vty,?renSubst_cty;
 unfold funcomp;rewrite ?renSubst_vty,?renSubst_cty;
 symmetry;rewrite ?rinstInst'_vty,?rinstInst'_cty;[apply ext_vty|apply ext_cty];reflexivity.
Qed.
Lemma bind_c B a b k :
 cinst (ren_cty id (up_ren sh2) (subst_cty (up_cty_vty a) (up_cty_cty b) B)) (var_cty k)=
 subst_cty (fun i=>ren_vty id sh2 (a i)) (scons (var_cty k) (fun i=>ren_cty id sh2 (b i))) B.
Proof.
 unfold cinst;rewrite renSubst_cty,substSubst_cty;apply ext_cty;
 [intro i|intros [|i];[reflexivity|]];
 unfold funcomp,up_cty_vty,up_cty_cty,scons;cbn;rewrite ?renSubst_vty,?renSubst_cty;
 unfold funcomp;rewrite ?renSubst_vty,?renSubst_cty;
 symmetry;rewrite ?rinstInst'_vty,?rinstInst'_cty;[apply ext_vty|apply ext_cty];reflexivity.
Qed.
Lemma call_v G B (a:nat->vty) (b:nat->cty) (k i:nat) : nth_error G i=Some (TU (subst_cty a b (TAllV B))) ->
 shiftV (shiftV G) ⊢Fc TAppV (Force (var_vl i)) (var_vty k):
 subst_cty (scons (var_vty k) (fun i=>ren_vty sh2 id (a i))) (fun i=>ren_cty sh2 id (b i)) B.
Proof.
 intro H;rewrite <-bind_v;apply T_TAppV;[exact I|apply T_Force,T_Var];unfold shiftV;rewrite !nth_error_map,H;cbn [Datatypes.option_map];
 rewrite twice_vty;reflexivity.
Qed.
Lemma call_c G B (a:nat->vty) (b:nat->cty) (k i:nat) : nth_error G i=Some (TU (subst_cty a b (TAllC B))) ->
 shiftC (shiftC G) ⊢Fc TAppC (Force (var_vl i)) (var_cty k):
 subst_cty (fun i=>ren_vty id sh2 (a i)) (scons (var_cty k) (fun i=>ren_cty id sh2 (b i))) B.
Proof.
 intro H;rewrite <-bind_c;apply T_TAppC;[exact I|apply T_Force,T_Var];unfold shiftC;rewrite !nth_error_map,H;cbn [Datatypes.option_map];
 rewrite twice_cty;reflexivity.
Qed.

Theorem relation_formation :
 (forall A,plV A=true -> forall G D r,well G D r -> G ⨾ D ⊢ₗF relV A r:Rel (tLV r A) (tRV r A)) /\
 (forall B,plC B=true -> forall G D r,well G D r -> G ⨾ D ⊢ₗF relC B r:CRel (tLC r B) (tRC r B)).
Proof.
 apply vty_cty_ind;intros;cbn [relV relC];try discriminate.
 - apply values;assumption.
 - apply eq_typed.
 - match goal with H:plV (TProd _ _)=true |- _=>apply Bool.andb_true_iff in H as [PA PB] end.
   apply FL_LamV,FL_LamV,ex_typed,ex_typed,ex_typed,ex_typed.
   apply and_typed;[apply FL_Eq;[apply T_Var|apply T_Pair;apply T_Var];reflexivity|].
   apply and_typed;[apply FL_Eq;[apply T_Var|apply T_Pair;apply T_Var];reflexivity|].
   apply and_typed;[apply app_typed with (A:=tLV r v) (B:=tRV r v)|apply app_typed with (A:=tLV r v0) (B:=tRV r v0)].
   all: try (apply T_Var;reflexivity).
   all: pose proof (well_prefix G D r [tRV r v0;tRV r v;tLV r v0;tLV r v;tRV r (TProd v v0);tLV r (TProd v v0)] H2) as E.
   + exact (H PA _ _ _ E).
   + exact (H0 PB _ _ _ E).
 - apply H;assumption.
 - apply computations;assumption.
 - apply eq_typed.
 - match goal with H:plC (TArr _ _)=true |- _=>apply Bool.andb_true_iff in H as [PA PB] end.
   apply FL_LamV,FL_LamV,FL_AllV,FL_AllV,FL_Imp.
   + eapply app_typed;[eapply H;[exact PA|]|apply T_Var;reflexivity|apply T_Var;reflexivity].
     apply (well_prefix G D r [tRV r v;tLV r v;TU (tRC r (TArr v c));TU (tLC r (TArr v c))]);assumption.
   + eapply call_typed;[eapply H0;[exact PB|]| |].
     * apply (well_prefix G D r [tRV r v;tLV r v;TU (tRC r (TArr v c));TU (tLC r (TArr v c))]);assumption.
     * eapply T_App;[apply T_Force,T_Var;reflexivity|apply T_Var;reflexivity].
     * eapply T_App;[apply T_Force,T_Var;reflexivity|apply T_Var;reflexivity].
 - apply FL_LamV,FL_LamV,FL_AllTV,FL_AllTV,FL_AllL.
   eapply call_typed;[eapply H;[eassumption|apply well_extV]| |].
   + apply (well_prefix G D r [TU (tRC r (TAllV c));TU (tLC r (TAllV c))]);assumption.
   + eapply call_v;reflexivity.
   + eapply call_v;reflexivity.
 - apply FL_LamV,FL_LamV,FL_AllTC,FL_AllTC,FL_AllL,FL_Imp.
   + apply crel_typed,FL_Var;reflexivity.
   + eapply call_typed;[eapply H;[eassumption|apply well_extC]| |].
     * apply (well_prefix G D r [TU (tRC r (TAllC c));TU (tLC r (TAllC c))]);assumption.
     * eapply call_c;reflexivity.
     * eapply call_c;reflexivity.
Qed.
Print Assumptions relation_formation.
