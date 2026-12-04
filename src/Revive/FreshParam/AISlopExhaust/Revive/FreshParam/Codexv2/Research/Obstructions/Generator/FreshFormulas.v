(* Use the same local compilation at every program occurrence of an
   assertion. Logical types, binders and hypotheses are ordinary. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL LocalPrograms LocalSubstitution.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Literal.
Import ListNotations.

Fixpoint map_values (f:vl->vl) (p:ltm) := match p with
 | var_ltm i => var_ltm i
 | LLamV A p => LLamV A (map_values f p)
 | LAppV p v => LAppV (map_values f p) (f v)
 | LLamL t p => LLamL t (map_values f p)
 | LAppL p q => LAppL (map_values f p) (map_values f q)
 | PEq A v w => PEq A (f v) (f w)
 | PImp p q => PImp (map_values f p) (map_values f q)
 | PAllV A p => PAllV A (map_values f p)
 | PAllL t p => PAllL t (map_values f p)
 | PAllTV p => PAllTV (map_values f p)
 | PAllTC p => PAllTC (map_values f p)
 | PAdm B C p => PAdm B C (map_values f p)
 end.
Definition fresh_formula := map_values (elabV true).
Definition normalized_proves N G D H p :=
 proves G D (map (map_values N) H) (map_values N p).

Lemma fresh_formation G D p t : G ⨾ D ⊢ₗ p:t -> G ⨾ D ⊢ₗF fresh_formula p:t.
Proof.
 induction 1;cbn [fresh_formula map_values] in *;try solve [econstructor;eauto].
 all: econstructor;first [eassumption|apply (proj1 (LocalPrograms.typed true)),(proj1 use_source);eassumption].
Qed.

Lemma fresh_ren p : forall a b g l,
 fresh_formula (ren_ltm a b g l p)=ren_ltm a b g l (fresh_formula p).
Proof.
 unfold fresh_formula;induction p;intros;cbn [map_values ren_ltm];
 rewrite ?(proj1 (commute_ren true)),?IHp,?IHp1,?IHp2;reflexivity.
Qed.

Ltac fresh_lifts :=
 intros [|i];unfold up_vl_vty,up_vl_cty,up_vl_vl,up_vl_ltm,up_ltm_vty,up_ltm_cty,
 up_ltm_vl,up_ltm_ltm,up_vty_vty,up_vty_cty,up_vty_vl,up_vty_ltm,up_cty_vty,up_cty_cty,
 up_cty_vl,up_cty_ltm,funcomp; cbn;unfold funcomp;
 rewrite ?fresh_ren,?(proj1 (commute_ren true));reflexivity.
Theorem fresh_sub p : forall a b s t,
 fresh_formula (subst_ltm a b s t p)=subst_ltm a b (fun i=>elabV true (s i))
     (fun i=>fresh_formula (t i)) (fresh_formula p).
Proof.
 induction p;intros;cbn [fresh_formula map_values subst_ltm];
   rewrite ?(proj1 (commute_sub true)),?IHp,?IHp1,?IHp2;
   try reflexivity;f_equal;apply ext_ltm;fresh_lifts.
Qed.

Definition erases_source (N:vl->vl) := forall G v A,G ⊢PLv v:A -> N (elabV true v)=v.
Lemma erase_formula N G D p t : erases_source N -> G ⨾ D ⊢ₗ p:t ->
 map_values N (fresh_formula p)=p.
Proof.
 intros E T;induction T;cbn [fresh_formula map_values];f_equal;eauto.
Qed.
Lemma erase_hypotheses N G D H : erases_source N -> Forall (fun p=>G ⨾ D ⊢ₗ p:LProp) H ->
 map (map_values N) (map fresh_formula H)=H.
Proof.
 intros E T;induction T;cbn;[reflexivity|f_equal;[eapply erase_formula;eassumption|exact IHT]].
Qed.
Theorem transport N G D H p : erases_source N ->
 pureG G -> Forall (fun t=>plL t=true) D -> Forall (fun h=>G ⨾ D ⊢ₗ h:LProp) H ->
 G ⨾ D ⊢ₗ p:LProp -> G ⨾ D ⨾ H ⊩ p ->
 normalized_proves N G D (map fresh_formula H) (fresh_formula p).
Proof.
 intros Er PG PD PH TP Dp;unfold normalized_proves.
 rewrite (erase_formula _ _ _ _ _ Er TP),(erase_hypotheses _ _ _ _ Er PH).
 exact (embed _ _ _ _ PG PD PH TP Dp).
Qed.
Print Assumptions fresh_sub.
Print Assumptions transport.
