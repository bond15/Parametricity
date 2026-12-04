(* Structural type weakening, including both parametricity rules. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import RelationRenaming.
Import ListNotations.

Lemma ren_val G v A a b : G ⊢PLv v:A -> map (ren_vty a b) G ⊢PLv ren_vl a b id v:ren_vty a b A.
Proof. intro H;eapply (proj1 (typed_ren PL) [] _ _ _ H);intro i;apply nth_error_map. Qed.
Lemma ren_comp G m B a b : G ⊢PLc m:B -> map (ren_vty a b) G ⊢PLc ren_cm a b id m:ren_cty a b B.
Proof. intro H;eapply (proj2 (typed_ren PL) [] _ _ _ H);intro i;apply nth_error_map. Qed.
Lemma ren_plL a b t : plL (ren_lty a b t)=plL t.
Proof. induction t;cbn;rewrite ?(proj1 pl_ren),?IHt,?IHt1,?IHt2;reflexivity. Qed.
Lemma shiftD_V a b D : map (ren_lty (up_ren a) b) (shiftLV D) = shiftLV (map (ren_lty a b) D).
Proof. unfold shiftLV;rewrite !map_map;apply map_ext;intro x;rewrite !renRen_lty;apply extRen_lty;reflexivity. Qed.
Lemma shiftD_C a b D : map (ren_lty a (up_ren b)) (shiftLC D) = shiftLC (map (ren_lty a b) D).
Proof. unfold shiftLC;rewrite !map_map;apply map_ext;intro x;rewrite !renRen_lty;apply extRen_lty;reflexivity. Qed.
Lemma tyren_llam a b t p : tyren a b (LLamL t p)=LLamL (ren_lty a b t) (tyren a b p).
Proof. unfold tyren;cbn;f_equal;ext_names. Qed.
Lemma tyren_lapp a b p v : tyren a b (LAppV p v)=LAppV (tyren a b p) (ren_vl a b id v).
Proof. reflexivity. Qed.
Lemma ren_formation G D p t : G ⨾ D ⊢ₗ p:t -> forall a b,
 map (ren_vty a b) G ⨾ map (ren_lty a b) D ⊢ₗ tyren a b p : ren_lty a b t.
Proof.
 induction 1;intros a b;rewrite ?tyren_lam,?tyren_llam,?tyren_allv,?tyren_allL,
  ?tyren_alltv,?tyren_alltc,?tyren_imp,?tyren_Eq,?tyren_lapp;
 cbn [ren_lty]; try solve [econstructor;eauto using ren_val;rewrite ?ren_plL,?(proj1 pl_ren),?(proj2 pl_ren);assumption].
 - apply L_Var;rewrite nth_error_map;exact (f_equal (option_map (ren_lty a b)) H).
 - apply L_AllTV;rewrite <-map_ren_shiftV,<-shiftD_V;apply IHltyped.
 - apply L_AllTC;rewrite <-map_ren_shiftC,<-shiftD_C;apply IHltyped.
Qed.

Lemma ren_iv a b p v : tyren a b (instP_vl p v)=instP_vl (tyren a b p) (ren_vl a b id v).
Proof. unfold tyren,instP_vl;rewrite substRen_ltm,renSubst_ltm;apply ext_ltm;intros [|i];reflexivity. Qed.
Lemma ren_il a b p q : tyren a b (instP_ltm p q)=instP_ltm (tyren a b p) (tyren a b q).
Proof. unfold tyren,instP_ltm;rewrite substRen_ltm,renSubst_ltm;apply ext_ltm;intros [|i];reflexivity. Qed.
Lemma ren_ia a b p A : tyren a b (instP_vty p A)=instP_vty (tyren (up_ren a) b p) (ren_vty a b A).
Proof. unfold tyren,instP_vty;rewrite substRen_ltm,renSubst_ltm;apply ext_ltm;intros [|i];reflexivity. Qed.
Lemma ren_ib a b p B : tyren a b (instP_cty p B)=instP_cty (tyren a (up_ren b) p) (ren_cty a b B).
Proof. unfold tyren,instP_cty;rewrite substRen_ltm,renSubst_ltm;apply ext_ltm;intros [|i];reflexivity. Qed.
Lemma ren_lstep p q : lstep p q -> forall a b,lstep (tyren a b p) (tyren a b q).
Proof.
 induction 1;intros a b;rewrite ?ren_iv,?tyren_lapp,?tyren_lam,?tyren_llam,?tyren_allv,
 ?tyren_allL,?tyren_alltv,?tyren_alltc,?tyren_imp;try solve [econstructor;eauto].
Qed.
Lemma ren_lconv p q a b : lconv p q -> lconv (tyren a b p) (tyren a b q).
Proof. induction 1;eauto using lconv,ren_lstep. Qed.

Lemma hyps_val a b H : map (tyren a b) (map lift_vl H)=map lift_vl (map (tyren a b) H).
Proof. rewrite !map_map;apply map_ext;intro p;unfold lift_vl,tyren;rewrite !renRen_ltm;ext_names. Qed.
Lemma hyps_l a b H : map (tyren a b) (map lift_ltm H)=map lift_ltm (map (tyren a b) H).
Proof. rewrite !map_map;apply map_ext;intro p;unfold lift_ltm,tyren;rewrite !renRen_ltm;ext_names. Qed.
Lemma hyps_V a b H : map (tyren (up_ren a) b) (map lift_vty H)=map lift_vty (map (tyren a b) H).
Proof. rewrite !map_map;apply map_ext;intro p;unfold lift_vty,tyren;rewrite !renRen_ltm;ext_names. Qed.
Lemma hyps_C a b H : map (tyren a (up_ren b)) (map lift_cty H)=map lift_cty (map (tyren a b) H).
Proof. rewrite !map_map;apply map_ext;intro p;unfold lift_cty,tyren;rewrite !renRen_ltm;ext_names. Qed.

Lemma tyren_PEqC a b B m n : tyren a b (PEqC B m n)=PEqC (ren_cty a b B) (ren_cm a b id m) (ren_cm a b id n).
Proof. reflexivity. Qed.
Lemma tyren_iff a b p q : tyren a b (PIff p q)=PIff (tyren a b p) (tyren a b q).
Proof. unfold PIff;rewrite tyren_and;reflexivity. Qed.
Lemma re_lam a b A m : ren_cm a b id (Lam A m)=Lam (ren_vty a b A) (ren_cm a b id m).
Proof. cbn;f_equal;apply extRen_cm;intros [|i];reflexivity. Qed.
Lemma re_fix a b B m : ren_cm a b id (Fix B m)=Fix (ren_cty a b B) (ren_cm a b id m).
Proof. cbn;f_equal;apply extRen_cm;intros [|i];reflexivity. Qed.
Lemma re_prod a b v m : ren_cm a b id (RecProd v m)=RecProd (ren_vl a b id v) (ren_cm a b id m).
Proof. cbn;f_equal;apply extRen_cm;intros [|[|i]];reflexivity. Qed.
Lemma re_sub1 a b m v : ren_cm a b id (vsubst1 m v)=vsubst1 (ren_cm a b id m) (ren_vl a b id v).
Proof. unfold vsubst1;rewrite substRen_cm,renSubst_cm;apply ext_cm;intros [|i];reflexivity. Qed.
Lemma re_sub2 a b m v w : ren_cm a b id (vsubst2 m v w)=vsubst2 (ren_cm a b id m) (ren_vl a b id v) (ren_vl a b id w).
Proof. unfold vsubst2;rewrite substRen_cm,renSubst_cm;apply ext_cm;intros [|[|i]];reflexivity. Qed.
Lemma re_subv a b m A : ren_cm a b id (tsubstV m A)=tsubstV (ren_cm (up_ren a) b id m) (ren_vty a b A).
Proof. unfold tsubstV;rewrite substRen_cm,renSubst_cm;apply ext_cm;intros [|i];reflexivity. Qed.
Lemma re_subc a b m B : ren_cm a b id (tsubstC m B)=tsubstC (ren_cm a (up_ren b) id m) (ren_cty a b B).
Proof. unfold tsubstC;rewrite substRen_cm,renSubst_cm;apply ext_cm;intros [|i];reflexivity. Qed.
Lemma re_wk a b m : ren_cm a b id (ren_cm id id shift m)=ren_cm id id shift (ren_cm a b id m).
Proof. rewrite !renRen_cm;ext_names. Qed.
Lemma re_wkv a b m : ren_cm (up_ren a) b id (ren_cm shift id id m)=ren_cm shift id id (ren_cm a b id m).
Proof. rewrite !renRen_cm;ext_names. Qed.
Lemma re_wkc a b m : ren_cm a (up_ren b) id (ren_cm id shift id m)=ren_cm id shift id (ren_cm a b id m).
Proof. rewrite !renRen_cm;ext_names. Qed.
Lemma re_2 a b v : ren_vl a b id (ren_vl id id sh2 v)=ren_vl id id sh2 (ren_vl a b id v).
Proof. rewrite !renRen_vl;ext_names. Qed.
Lemma hyps_vv a b H :
 map (tyren a b) (map (fun p=>lift_vl (lift_vl p)) H)=map (fun p=>lift_vl (lift_vl p)) (map (tyren a b) H).
Proof. rewrite !map_map;apply map_ext;intro p;unfold lift_vl,tyren;rewrite !renRen_ltm;ext_names. Qed.
Lemma tyren_fix_closed a b B C p :
 tyren a b (FixClosed B C p)=FixClosed (ren_cty a b B) (ren_cty a b C) (tyren a b p).
Proof.
 unfold FixClosed;repeat first [rewrite tyren_allv|rewrite tyren_imp|rewrite tyren_appC|rewrite tyren_app2|rewrite <-lift_val_eq];
 cbn [ren_vty ren_cty ren_cm ren_vl];reflexivity.
Qed.
Lemma re_plv a b A : plV A=true -> plV (ren_vty a b A)=true.
Proof. rewrite (proj1 pl_ren);trivial. Qed.
Lemma re_plc a b B : plC B=true -> plC (ren_cty a b B)=true.
Proof. rewrite (proj2 pl_ren);trivial. Qed.

Lemma cm_up_id a b m : ren_cm a b (up_ren id) m=ren_cm a b id m.
Proof. apply extRen_cm;intros [|i];reflexivity. Qed.
Lemma cm_up_up_id a b m : ren_cm a b (up_ren (up_ren id)) m=ren_cm a b id m.
Proof. apply extRen_cm;intros [|[|i]];reflexivity. Qed.

Ltac take_evidence a b :=
 match goal with
 | H:forall a b : nat -> nat, deriv _ _ _ _ |- _ =>
      let P:=fresh "base" in let V:=fresh "underV" in let C:=fresh "underC" in
      pose proof (H a b) as P; pose proof (H (up_ren a) b) as V; pose proof (H a (up_ren b)) as C;
      clear H;revert P V C;take_evidence a b;intros
 | H:vtyped PL [] _ _ _ |- _ =>
      generalize (ren_val _ _ _ a b H);clear H;take_evidence a b;intro
 | H:ctyped PL [] _ _ _ |- _ =>
      generalize (ren_comp _ _ _ a b H) (ren_comp _ _ _ (up_ren a) b H) (ren_comp _ _ _ a (up_ren b) H);
      clear H;take_evidence a b;intros
 | H:ltyped _ _ _ _ |- _ =>
      generalize (ren_formation _ _ _ _ H a b) (ren_formation _ _ _ _ H (up_ren a) b) (ren_formation _ _ _ _ H a (up_ren b));
      clear H;take_evidence a b;intros
 | _=>idtac
 end.
Ltac norm_evidence :=
 rewrite ?hyps_val,?hyps_l,?hyps_vv,?hyps_V,?hyps_C,?shiftD_V,?shiftD_C,
  ?map_ren_shiftV,?map_ren_shiftC,?tyren_PEqC,?tyren_Eq,?tyren_imp,?tyren_allv,?tyren_allL,
  ?tyren_alltv,?tyren_alltc,?ren_iv,?ren_il,?ren_ia,?ren_ib in *;
 cbn [map ren_cm ren_vl ren_vty ren_cty ren_lty upRen_vl_vl upRen_vty_vty upRen_vty_cty
   upRen_cty_vty upRen_cty_cty upRen_vty_vl upRen_cty_vl id] in *;
 rewrite ?cm_up_up_id,?cm_up_id,?re_wk,?re_wkv,?re_wkc in *.
Theorem rename_derivation G D K p : G ⨾ D ⨾ K ⊩ p -> forall a b,
 map (ren_vty a b) G ⨾ map (ren_lty a b) D ⨾ map (tyren a b) K ⊩ tyren a b p.
Proof.
 induction 1;intros a b;
 repeat first [rewrite tyren_iff|rewrite tyren_PEqC|rewrite tyren_Eq|rewrite tyren_imp|
               rewrite tyren_allv|rewrite tyren_allL|rewrite tyren_alltv|rewrite tyren_alltc|
               rewrite tyren_ex|rewrite tyren_appC|rewrite tyren_app2|rewrite tyren_fix_closed|
               rewrite ren_iv|rewrite ren_il|rewrite ren_ia|rewrite ren_ib|
               rewrite ren_vinst|rewrite ren_cinst|rewrite re_lam|rewrite re_fix|rewrite re_prod|
               rewrite re_sub1|rewrite re_sub2|rewrite re_subv|rewrite re_subc|rewrite re_2];
 try solve [eauto using D_Hyp,in_map,D_Conv,ren_lconv,D_ImpI,D_ImpE];
 try solve [econstructor;eauto 3 using ren_val,ren_comp,ren_formation,re_plv,re_plc].
 all: take_evidence a b;norm_evidence.
 all: try solve [eauto 2 using D_AllVI,D_AllVE,D_AllLI,D_AllLE,D_AllTVI,D_AllTCI,D_Subst,
   D_BetaLam,D_BetaTV,D_BetaTC,D_BetaProd,D_Fix,D_EtaU,D_EtaArr,D_EtaTV,D_EtaTC,D_SurjPair,
   D_CongApp,D_CongRecB,D_XiLam,D_XiTLamV,D_XiTLamC,D_XiProd,D_XiFix,D_ErrApp,D_IndB,re_plv,re_plc].
 all: try solve [eapply D_AllVE;eassumption|eapply D_Subst;eassumption].

 - apply D_BetaTV;[assumption|apply re_plv;assumption].
 - apply D_BetaTC;[assumption|apply re_plc;assumption].
 - apply D_Fix;[apply re_plc;assumption|assumption].
 - eapply D_ErrApp;[|eassumption]. change (plC (ren_cty a b (TArr A B))=true);apply re_plc;assumption.
 - rewrite <-(proj1 rel_natural A a b a b _ _ (tracks_eqenv a b)). apply D_IdExtV;assumption.
 - rewrite <-(proj2 rel_natural B a b a b _ _ (tracks_eqenv a b)). apply D_IdExtC;assumption.
 - rewrite tyren_comprel,<-template_post.
   pose proof (sides id id a b _ _ (tracks_post a b ρ)) as (_ & _ & L & R).
   specialize (L B);specialize (R B);rewrite rinstId'_cty in L,R. rewrite <-L,<-R.
   apply D_CompRel;[assumption| | |].
   + intro i;match goal with H:forall x,ltyped _ _ (vRel _ x) _ |- _ => exact (ren_formation _ _ _ _ (H i) a b) end.
   + intro i;match goal with H:forall x,ltyped _ _ (cRel _ x) _ |- _ => exact (ren_formation _ _ _ _ (H i) a b) end.
   + intro i;cbn [post cRel cL cR].
     rewrite <-tyren_comprel;auto.
Qed.
Print Assumptions rename_derivation.
