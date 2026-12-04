(* Stability is preserved under every HOL quantifier, including
   impredicative quantification over arbitrary native predicates. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import Rule Modality Structural.
Import ListNotations.
Lemma value_generic p : instP_vl (ren_ltm id id (up_ren shift) id p) (var_vl 0)=p.
Proof. unfold instP_vl;rewrite renSubst_ltm;apply idSubst_ltm;intros [|i];reflexivity. Qed.
Lemma predicate_generic p : instP_ltm (ren_ltm id id id (up_ren shift) p) (var_ltm 0)=p.
Proof. unfold instP_ltm;rewrite renSubst_ltm;apply idSubst_ltm;intros [|i];reflexivity. Qed.
Lemma type_generic p : instP_vty (ren_ltm (up_ren shift) id id id p) (var_vty 0)=p.
Proof. unfold instP_vty;rewrite renSubst_ltm;apply idSubst_ltm;intros [|i];reflexivity. Qed.
Lemma ctype_generic p : instP_cty (ren_ltm id (up_ren shift) id id p) (var_cty 0)=p.
Proof. unfold instP_cty;rewrite renSubst_ltm;apply idSubst_ltm;intros [|i];reflexivity. Qed.

Theorem values_stable G D H A p : stable (A::G) D (map lift_vl H) p -> stable G D H (PAllV A p).
Proof.
 intro S;apply F_ImpI,F_AllVI;cbn [map]. unfold lift_vl at 1;rewrite J_ren.
 eapply F_ImpE;[apply front,S|]. eapply F_ImpE;[apply map_J|apply F_Hyp;left;reflexivity].
 apply F_ImpI;rewrite <-value_generic with (p:=p). eapply (F_AllVE _ _ _ _ A);[|apply T_Var;reflexivity].
 apply F_Hyp;left;cbn;now rewrite rinstId'_vty,value_generic.
Qed.
Theorem predicates_stable G D H t p : stable G (t::D) (map lift_ltm H) p -> stable G D H (PAllL t p).
Proof.
 intro S;apply F_ImpI,F_AllLI;cbn [map]. unfold lift_ltm at 1;rewrite J_ren.
 eapply F_ImpE;[apply front,S|]. eapply F_ImpE;[apply map_J|apply F_Hyp;left;reflexivity].
 apply F_ImpI;rewrite <-predicate_generic with (p:=p). eapply (F_AllLE _ _ _ _ t);[|apply FL_Var;reflexivity].
 apply F_Hyp;left;cbn;now rewrite rinstId'_lty,predicate_generic.
Qed.
Theorem types_stable G D H p : stable (shiftV G) (shiftLV D) (map lift_vty H) p -> stable G D H (PAllTV p).
Proof.
 intro S;apply F_ImpI,F_AllTVI;cbn [map]. unfold lift_vty at 1;rewrite J_ren.
 eapply F_ImpE;[apply front,S|]. eapply F_ImpE;[apply map_J|apply F_Hyp;left;reflexivity].
 apply F_ImpI;rewrite <-type_generic with (p:=p). apply F_AllTVE,F_Hyp;left;cbn;now rewrite type_generic.
Qed.
Theorem ctypes_stable G D H p : stable (shiftC G) (shiftLC D) (map lift_cty H) p -> stable G D H (PAllTC p).
Proof.
 intro S;apply F_ImpI,F_AllTCI;cbn [map]. unfold lift_cty at 1;rewrite J_ren.
 eapply F_ImpE;[apply front,S|]. eapply F_ImpE;[apply map_J|apply F_Hyp;left;reflexivity].
 apply F_ImpI;rewrite <-ctype_generic with (p:=p). apply F_AllTCE,F_Hyp;left;cbn;now rewrite ctype_generic.
Qed.
Print Assumptions predicates_stable.
