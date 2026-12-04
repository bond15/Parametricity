(* Ordinary identity extension may compare native expressions, even
   expressions that allocate or inspect packets. The relation expression
   itself is built from the source type and has only ordinary annotations. *)
From Stdlib Require Import List Bool.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language RelationRenaming ProofRenaming Literal.
Import ListNotations.

Fixpoint plainV v : Prop := match v with
 | VPair a b => plainV a /\ plainV b | VThunk m => plainC m
 | VName _ | VInj _ _ => False | _ => True end
with plainC m : Prop := match m with
 | Force v | Halt v => plainV v | Lam A m => plV A=true /\ plainC m
 | App m v => plainC m /\ plainV v | TLamV m | TLamC m => plainC m
 | TAppV m A => plainC m /\ plV A=true | TAppC m B => plainC m /\ plC B=true
 | RecB v m n => plainV v /\ plainC m /\ plainC n | RecProd v m => plainV v /\ plainC m
 | Fix B m => plC B=true /\ plainC m | New _ _ | RecOSum _ _ _ _=>False | Err=>True end.
Fixpoint plain p : Prop := match p with
 | var_ltm _=>True | LLamV A p | PAllV A p=>plV A=true /\ plain p
 | LAppV p x=>plain p /\ plainV x | LLamL t p | PAllL t p=>plL t=true /\ plain p
 | LAppL p q | PImp p q=>plain p /\ plain q
 | PEq A x y=>plV A=true /\ plainV x /\ plainV y
 | PAllTV p | PAllTC p=>plain p | PAdm B C p=>plC B=true /\ plC C=true /\ plain p end.

Lemma plain_ren_program :
 (forall v a b g,plainV v -> plainV (ren_vl a b g v)) /\
 (forall m a b g,plainC m -> plainC (ren_cm a b g m)).
Proof. apply ord_ind;cbn;intros;rewrite ?(proj1 pl_ren),?(proj2 pl_ren);intuition. Qed.
Definition plain_val_ren := proj1 plain_ren_program.
Lemma plain_ren p : forall a b g l,plain p -> plain (ren_ltm a b g l p).
Proof.
 induction p;intros;cbn in *;rewrite ?(proj1 pl_ren),?(proj2 pl_ren),?ren_plL;
 intuition eauto using plain_val_ren.
Qed.
Lemma marked_program k :
 (forall v w,lowerV k v w -> plainV v -> forall e a b,represents e a b -> value e w=ren_vl a b id v) /\
 (forall m n,lowerC k m n -> plainC m -> forall e a b,represents e a b -> comp e n=ren_cm a b id m).
Proof.
 apply (lowering_ind (fun k v w _=>plainV v -> forall e a b,represents e a b -> value e w=ren_vl a b id v)
 (fun k m n _=>plainC m -> forall e a b,represents e a b -> comp e n=ren_cm a b id m));intros;cbn [plainV plainC] in *;try contradiction;
 repeat match goal with H:_ /\ _ |- _=>destruct H end;
 rewrite ?re_lam,?re_fix,?re_prod;cbn [value comp ren_vl ren_cm];
 rewrite ?(proj1 convert_literal),?(proj2 convert_literal) by assumption;
 f_equal;auto using ord_val,ord_comp,rep_V,rep_C.
Qed.
Definition marked_value k := proj1 (marked_program k).
Lemma plain_mark e G p q : formula e G p q -> plain p ->
 forall a b,represents e a b -> q=tyren a b p.
Proof.
 induction 1;cbn [plain];intros;repeat match goal with H:_ /\ _ |- _=>destruct H end;
 rewrite ?tyren_lam,?tyren_llam,?tyren_allv,?tyren_allL,?tyren_alltv,?tyren_alltc,?tyren_imp,?tyren_Eq,?tyren_lapp;
 repeat match goal with H:vi _ _ _ _ |- _ => destruct H as [? ?] end;
 cbn [tyren ren_ltm];f_equal;eauto using ordinary_hV,ordinary_hC,ordinary_hL,rep_V,rep_C,marked_value.
Qed.

Record pure_env (r:renv) := {
 left_pure:Safety.plS (vL r) (cL r); right_pure:Safety.plS (vR r) (cR r);
 vr_pure:forall i,plain (vRel r i); cr_pure:forall i,plain (cRel r i)
}.
Lemma pure_eqenv : pure_env eqEnv.
Proof. constructor;repeat split;intros;repeat split;reflexivity. Qed.
Lemma pure_envv k r : pure_env r -> pure_env (envV k r).
Proof. intros [L R V C];constructor;auto;intro i;apply plain_ren;auto. Qed.
Lemma pure_extV r : pure_env r -> pure_env (extV r).
Proof. intros [[L CL] [R CR] V C];constructor;cbn;
 try (split;[intros [|i]|intro i];unfold scons;cbn;rewrite ?(proj1 pl_ren),?(proj2 pl_ren);auto;reflexivity);
 try (intros [|i];cbn;[exact I|apply plain_ren;auto]);intro;apply plain_ren;auto. Qed.
Lemma pure_extC r : pure_env r -> pure_env (extC r).
Proof. intros [[L CL] [R CR] V C];constructor;cbn;
 try (split;[intro i|intros [|i]];unfold scons;cbn;rewrite ?(proj1 pl_ren),?(proj2 pl_ren);auto;reflexivity);
 try (intros [|i];cbn;[exact I|apply plain_ren;auto]);intro;apply plain_ren;auto. Qed.
Lemma plain_and p q : plain p -> plain q -> plain (PAnd p q).
Proof. intros E F;cbn [PAnd plain lift_ltm];repeat split;try assumption;unfold lift_ltm;apply plain_ren;assumption. Qed.
Lemma plain_ex A p : plV A=true -> plain p -> plain (PExV A p).
Proof. intros E F;cbn [PExV plain lift_ltm];repeat split;try assumption;unfold lift_ltm;apply plain_ren;assumption. Qed.
Lemma plain_lv r A : pure_env r -> plV A=true -> plV (tLV r A)=true.
Proof. intros E T;apply (proj1 Safety.pl_subst);[apply left_pure,E|exact T]. Qed.
Lemma plain_rv r A : pure_env r -> plV A=true -> plV (tRV r A)=true.
Proof. intros E T;apply (proj1 Safety.pl_subst);[apply right_pure,E|exact T]. Qed.
Lemma plain_lc r B : pure_env r -> plC B=true -> plC (tLC r B)=true.
Proof. intros E T;apply (proj2 Safety.pl_subst);[apply left_pure,E|exact T]. Qed.
Lemma plain_rc r B : pure_env r -> plC B=true -> plC (tRC r B)=true.
Proof. intros E T;apply (proj2 Safety.pl_subst);[apply right_pure,E|exact T]. Qed.
Lemma plain_rel :
 (forall A r,plV A=true -> pure_env r -> plain (relV A r)) /\
 (forall B r,plC B=true -> pure_env r -> plain (relC B r)).
Proof.
 apply vty_cty_ind;intros;cbn [relV relC];try discriminate;
 try solve [eapply vr_pure;eassumption|eapply cr_pure;eassumption|cbn [eqR plain plainV];repeat split|eauto].
 all: repeat match goal with H:plV (TProd _ _)=true |- _=>apply Bool.andb_true_iff in H as [? ?]
 | H:plC (TArr _ _)=true |- _=>apply Bool.andb_true_iff in H as [? ?] end.
 all: repeat first [
   match goal with |- plain (PExV _ _) => apply plain_ex | |- plain (PAnd _ _) => apply plain_and
     | |- plain (CompRel _ _ _) => unfold CompRel | |- plain (Pointed _) => unfold Pointed
     | |- plain (LLamV _ _) => split | |- plain (PAllV _ _) => split
     | |- plain (PAllL _ _) => split | |- plain (PImp _ _) => split
     | |- plain (PAdm _ _ _) => split | |- plain (app2 _ _ _) => split
     | |- plain (appC _ _ _) => split | |- plain (LAppV _ _) => split
     | |- plain (PEq _ _ _) => split
     | |- ( _ /\ _) => split
     | |- plV (tLV _ _)=true => apply plain_lv
     | |- plV (tRV _ _)=true => apply plain_rv
     | |- plC (tLC _ _)=true => apply plain_lc
     | |- plC (tRC _ _)=true => apply plain_rc
     | |- plain (relV _ _) => apply H || apply H0 | |- plain (relC _ _) => apply H || apply H0
     | |- pure_env (extC _) => apply pure_extC | |- pure_env (extV _) => apply pure_extV
     | |- pure_env (envV _ _) => apply pure_envv end |
   (progress cbn [plain plainV plainC Rel CRel plL plV plC]) |
   (progress rewrite Bool.andb_true_iff) | reflexivity|exact I|assumption].
Qed.
Print Assumptions plain_rel.
