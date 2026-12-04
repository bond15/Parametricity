(* Parametricity is natural in both the type template and the context where
   its relations live. The two reindexings need not coincide. *)
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.

Definition tyren a b := ren_ltm a b id id.
Definition tracks a b α β (r s:renv) :=
 (forall i,vL s (a i)=ren_vty α β (vL r i)) /\
 (forall i,vR s (a i)=ren_vty α β (vR r i)) /\
 (forall i,cL s (b i)=ren_cty α β (cL r i)) /\
 (forall i,cR s (b i)=ren_cty α β (cR r i)) /\
 (forall i,vRel s (a i)=tyren α β (vRel r i)) /\
 (forall i,cRel s (b i)=tyren α β (cRel r i)).

Ltac ext_names := first [reflexivity|apply extRen_vty;reflexivity|apply extRen_cty;reflexivity|
 apply extRen_vl;reflexivity|apply extRen_cm;reflexivity|apply extRen_ltm;intros [|i];reflexivity].
Lemma lift_val_eq α β k p : lift_vln k (tyren α β p)=tyren α β (lift_vln k p).
Proof. unfold tyren,lift_vln;rewrite !renRen_ltm;ext_names. Qed.
Lemma tracks_env a b α β r s k : tracks a b α β r s ->
 tracks a b α β (envV k r) (envV k s).
Proof.
 intros (L & R & LC & RC & V & C);unfold tracks;cbn;repeat split;try assumption;
 intros i;rewrite ?V,?C;apply lift_val_eq.
Qed.
Lemma tracks_extV a b α β r s : tracks a b α β r s ->
 tracks (up_ren a) b (up_ren (up_ren α)) β (extV r) (extV s).
Proof.
 intros (L & R & LC & RC & V & C);unfold tracks;repeat split;intros [|i];
 unfold extV;cbn [up_ren scons vL vR vRel cL cR cRel funcomp];
 rewrite ?L,?R,?LC,?RC,?V,?C;unfold tyren;
 repeat first [rewrite renRen_vty|rewrite renRen_cty|rewrite renRen_ltm];ext_names.
Qed.
Lemma tracks_extC a b α β r s : tracks a b α β r s ->
 tracks a (up_ren b) α (up_ren (up_ren β)) (extC r) (extC s).
Proof.
 intros (L & R & LC & RC & V & C);unfold tracks;repeat split;intros [|i];
 unfold extC;cbn [up_ren scons vL vR vRel cL cR cRel funcomp];
 rewrite ?L,?R,?LC,?RC,?V,?C;unfold tyren;
 repeat first [rewrite renRen_vty|rewrite renRen_cty|rewrite renRen_ltm];ext_names.
Qed.

Lemma sides a b α β r s : tracks a b α β r s ->
 (forall A,tLV s (ren_vty a b A)=ren_vty α β (tLV r A)) /\
 (forall A,tRV s (ren_vty a b A)=ren_vty α β (tRV r A)) /\
 (forall B,tLC s (ren_cty a b B)=ren_cty α β (tLC r B)) /\
 (forall B,tRC s (ren_cty a b B)=ren_cty α β (tRC r B)).
Proof.
 intros (L & R & LC & RC & V & C);repeat split;unfold tLV,tRV,tLC,tRC;
 intros;rewrite ?renSubst_vty,?substRen_vty,?renSubst_cty,?substRen_cty;
 first [apply ext_vty|apply ext_cty];auto.
Qed.

Lemma tyren_lam α β A p : tyren α β (LLamV A p)=LLamV (ren_vty α β A) (tyren α β p).
Proof. unfold tyren;cbn;f_equal;ext_names. Qed.
Lemma tyren_allv α β A p : tyren α β (PAllV A p)=PAllV (ren_vty α β A) (tyren α β p).
Proof. unfold tyren;cbn;f_equal;ext_names. Qed.
Lemma tyren_allL α β A p : tyren α β (PAllL A p)=PAllL (ren_lty α β A) (tyren α β p).
Proof. unfold tyren;cbn;f_equal;ext_names. Qed.
Lemma tyren_imp α β p q : tyren α β (PImp p q)=PImp (tyren α β p) (tyren α β q).
Proof. reflexivity. Qed.
Lemma tyren_app2 α β p x y : tyren α β (app2 p x y)=app2 (tyren α β p) (ren_vl α β id x) (ren_vl α β id y).
Proof. reflexivity. Qed.
Lemma tyren_appC α β p x y : tyren α β (appC p x y)=appC (tyren α β p) (ren_cm α β id x) (ren_cm α β id y).
Proof. reflexivity. Qed.
Lemma tyren_Eq α β A x y : tyren α β (PEq A x y)=PEq (ren_vty α β A) (ren_vl α β id x) (ren_vl α β id y).
Proof. reflexivity. Qed.
Lemma tyren_eqR α β A : tyren α β (eqR A)=eqR (ren_vty α β A).
Proof. reflexivity. Qed.
Lemma tyren_ex α β A p : tyren α β (PExV A p)=PExV (ren_vty α β A) (tyren α β p).
Proof. unfold tyren,PExV,lift_ltm;cbn;f_equal;f_equal;f_equal;f_equal;rewrite !renRen_ltm;ext_names. Qed.
Lemma tyren_and α β p q : tyren α β (PAnd p q)=PAnd (tyren α β p) (tyren α β q).
Proof. unfold tyren,PAnd,lift_ltm;cbn;rewrite !renRen_ltm;repeat first [reflexivity|solve [ext_names]|f_equal]. Qed.
Lemma tyren_alltv α β p : tyren α β (PAllTV p)=PAllTV (tyren (up_ren α) β p).
Proof. reflexivity. Qed.
Lemma tyren_alltc α β p : tyren α β (PAllTC p)=PAllTC (tyren α (up_ren β) p).
Proof. reflexivity. Qed.
Lemma tyren_comprel α β A B p :
 tyren α β (CompRel A B p)=CompRel (ren_cty α β A) (ren_cty α β B) (tyren α β p).
Proof. unfold CompRel;rewrite tyren_and;reflexivity. Qed.

Theorem rel_natural :
 (forall A a b α β r s, tracks a b α β r s ->
   relV (ren_vty a b A) s=tyren α β (relV A r)) /\
 (forall B a b α β r s, tracks a b α β r s ->
   relC (ren_cty a b B) s=tyren α β (relC B r)).
Proof.
 apply vty_cty_ind;intros;match goal with H:tracks _ _ _ _ _ _ |- _ =>
   pose proof (sides _ _ _ _ _ _ H) as (LV & RV & LC & RC) end;
 cbn [ren_vty ren_cty relV relC];
 repeat first [rewrite tyren_lam|rewrite tyren_ex|rewrite tyren_and|rewrite tyren_allv|
   rewrite tyren_allL|rewrite tyren_alltv|rewrite tyren_alltc|rewrite tyren_imp|
   rewrite tyren_comprel|rewrite tyren_appC|rewrite tyren_app2|rewrite tyren_Eq|rewrite tyren_eqR];
 try reflexivity;
 try solve [match goal with H:tracks _ _ _ _ _ _ |- _ => destruct H as (_ & _ & _ & _ & HV & HC);apply HV || apply HC end];
 repeat first [progress rewrite <-?LV,<-?RV,<-?LC,<-?RC|
  solve [eauto 5 using tracks_extV,tracks_extC,tracks_env] | reflexivity |
  progress f_equal].
 all: match goal with |- TU _ = ren_vty _ _ (TU (tLC _ ?B)) => exact (f_equal TU (LC B))
                    | |- TU _ = ren_vty _ _ (TU (tRC _ ?B)) => exact (f_equal TU (RC B)) end.
Qed.

Lemma tracks_eqenv a b : tracks a b a b eqEnv eqEnv.
Proof. repeat split;reflexivity. Qed.
Definition post a b r := REnv (fun i=>ren_vty a b (vL r i)) (fun i=>ren_vty a b (vR r i))
 (fun i=>tyren a b (vRel r i)) (fun i=>ren_cty a b (cL r i)) (fun i=>ren_cty a b (cR r i))
 (fun i=>tyren a b (cRel r i)).
Lemma tracks_post a b r : tracks id id a b r (post a b r).
Proof. repeat split;reflexivity. Qed.
Corollary template_post a b r B :
 relC B (post a b r)=tyren a b (relC B r).
Proof. rewrite <-(rinstId'_cty B) at 1;apply (proj2 rel_natural),tracks_post. Qed.
