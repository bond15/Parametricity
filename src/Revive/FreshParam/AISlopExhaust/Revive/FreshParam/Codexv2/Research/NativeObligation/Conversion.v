From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import Rule Modality Structural Translation.
Import ListNotations.
Lemma ren_at p v a b g l :
 ren_ltm a b g l (instP_vl p v) =
 instP_vl (ren_ltm a b (up_ren g) l p) (ren_vl a b g v).
Proof.
 unfold instP_vl;rewrite substRen_ltm,renSubst_ltm;apply ext_ltm;intros [|i];reflexivity.
Qed.
Lemma ren_step p q : lstep p q -> forall a b g l,
 lstep (ren_ltm a b g l p) (ren_ltm a b g l q).
Proof.
 induction 1;intros;cbn [ren_ltm];try solve [constructor;eauto].
 rewrite ren_at;apply LS_BetaV.
Qed.
Lemma ren_conversion p q : lconv p q -> forall a b g l,lconv (ren_ltm a b g l p) (ren_ltm a b g l q).
Proof. induction 1;eauto using lconv,ren_step. Qed.

Ltac in_ctx f := apply (lconv_ctx f);[intros;constructor;assumption|].
Lemma J_conversion p q : lconv p q -> lconv (J p) (J q).
Proof.
 intro C;unfold J,testing. in_ctx PAllTC. in_ctx (PAllV (TU (var_cty 0))). in_ctx (PAllV (TU (var_cty 0))).
 in_ctx (fun u=>PImp u answer). in_ctx (fun u=>PImp u answer). apply ren_conversion,C.
Qed.
Lemma case_conversion A p q : lconv p q -> lconv (under_case A p) (under_case A q).
Proof. intro C;unfold under_case;in_ctx (PAllV (TCase A));apply ren_conversion,C. Qed.
Lemma good_conversion t : forall f k,lconv f k -> lconv (good t f) (good t k).
Proof.
 induction t;intros f k C;cbn [good].
 - eapply LC_Trans;[in_ctx (fun u=>PImp u f);apply J_conversion,C|].
   in_ctx (PImp (J k));exact C.
 - in_ctx (PAllV v);apply IHt;unfold val_app;in_ctx (fun u=>LAppV u (var_vl 0));apply ren_conversion,C.
 - in_ctx (PAllL t1);in_ctx (PImp (good t1 (var_ltm 0)));apply IHt2.
   unfold pred_app;in_ctx (fun u=>LAppL u (var_ltm 0));apply ren_conversion,C.
Qed.

Lemma translated_step p q : lstep p q -> lconv (translate p) (translate q).
Proof.
 induction 1;cbn [translate];try solve [eapply lconv_ctx;[intros;constructor;assumption|eassumption]].
 - rewrite at_value;apply LC_Step,LS_BetaV.
 - in_ctx (fun u=>LAppV u V);assumption.
 - in_ctx (fun u=>LAppL u (translate e2));assumption.
 - in_ctx (fun u=>PImp u (translate ψ));assumption.
 - in_ctx (PAllL τ);in_ctx (PImp (good τ (var_ltm 0)));assumption.
 - in_ctx PAllTV;apply case_conversion;assumption.
 - apply J_conversion;in_ctx (PAdm B B');assumption.
Qed.
Theorem translated_conversion p q : lconv p q -> lconv (translate p) (translate q).
Proof. induction 1;eauto using lconv,translated_step. Qed.
