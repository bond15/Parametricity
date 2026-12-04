(* Why the finite sum of the single-pass interpreter cannot be enlarged
   by one case for an arbitrary bound X. W is chosen outside forall X,
   so its weakening in the body is upV W. An encode/decode pair at that
   wire would define a Boolean observation that reads an abstract input. *)
From Stdlib Require Import List.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import PLLogic Erase.
From Revive.FreshParam.codexClean2.Interaction Require Import Model.
From Revive.FreshParam.codexClean2.Target Require Import Observational.
From Revive.FreshParam.codexClean2.Direct.Schemas Require Import Codecs Rows.
Import ListNotations PL.

Local Definition X := var_vty 0.
Local Definition success := UThunk (ULam (UHalt (var_uv 0))).
Local Definition discard := UThunk UErr.
Local Definition decode (c:codec) :=
  ULam (ULam (project_payload c (var_uv 1) (var_uv 0) discard)).
Local Definition test c x := UApp (UApp (decode c) (embed_payload c x)) success.

(* Generalize the decoder before applying it at Bool. *)
Local Lemma decode_at c W G :
  typed W X c -> rawC G (decode c) (decode c)
     (TAllV (TArr W (TArr (TU (TArr X TObs)) TObs))).
Proof.
  intros [_ D]. apply c_tlamV, c_lam, c_lam, D.
  - apply raw_var; reflexivity.
  - apply raw_var; reflexivity.
  - apply v_thunk, raw_err.
Qed.

(* A closed typing judgement can be used under a new type variable. *)
Local Lemma lift_closed G m B : rawC [] m m B ->
  rawC G m m (ren_cty shift Datatypes.id B).
Proof.
  intros typed ρ γ δ W _. apply (proj2 sem_ren B shift Datatypes.id ρ). apply typed.
  - destruct W as [V C]; split; intro i; [apply V|apply C].
  - intros [|i] A H; discriminate.
Qed.

Local Lemma generic_test W c : typed (Language.upV W) X c ->
  rawC [X] (test c (var_uv 0)) (test c (var_uv 0)) TObs.
Proof.
  intro codec_at_X.
  pose proof (c_tappV [] _ _ _ TBool (decode_at c _ [] codec_at_X)) as D.
  assert (instantiate:subst_vty (scons TBool var_vty) var_cty (Language.upV W)=W).
  { unfold Language.upV;rewrite renSubst_vty;apply idSubst_vty;reflexivity. }
  unfold vinst in D;cbn [subst_cty subst_vty scons] in D;rewrite instantiate in D.
  pose proof (lift_closed [X] _ _ D) as decoder_at_bool.
  eapply c_app;[eapply c_app;[exact decoder_at_bool|apply codec_at_X,raw_var;reflexivity]|].
  apply v_thunk,c_lam,c_halt,raw_var;reflexivity.
Qed.

Local Lemma beta_test c x : test c x ⤳* UHalt x.
Proof.
  unfold test,decode. eapply USt_step;[apply US_App,US_Beta|].
  eapply USt_step;[apply US_Beta|].
  unfold usubst1; cbn [subst_uc]; rewrite !project_sub.
  change (project_payload c
    (subst_uv (scons success var_uv) (ren_uv shift (embed_payload c x)))
    success discard ⤳* UHalt x).
  rewrite shift_apply.
  eapply usteps_trans;[apply roundtrip|].
  unfold Machine.call,success.
  eapply USt_step;[apply US_App,US_Force|].
  eapply USt_step;[apply US_Beta|constructor].
Qed.

Local Lemma substitute_test c x σ : subst_uc σ (test c x) = test c (subst_uv σ x).
Proof.
  unfold test,decode,success,discard. cbn [subst_uc subst_uv]. rewrite project_sub,embed_sub.
  reflexivity.
Qed.

Local Definition relate_all : VPER.
Proof. refine {|Model.vper := fun _ _=>True|}; firstorder. Defined.
Local Definition env := PEnv (fun _=>relate_all) (fun _=>obsC).

(* A decoder checked at an arbitrary type can be instantiated at Bool.
   Feeding it the encoding of an abstract input would then reveal that
   input at Bool, contradicting the relation that identifies all inputs. *)
Theorem no_abstract_codec W c : ~ typed (Language.upV W) (var_vty 0) c.
Proof.
  intro encoded.
  set (on_true:=scons UTru var_uv).
  set (on_false:=scons UFls var_uv).
  assert (args:Grel (diag env) [X] on_true on_false).
  { apply Grel_cons;[intros [|i] A H;discriminate|exact I|exact I|exact I]. }
  pose proof (generic_test W c encoded (diag env) on_true on_false (wf_diag _) args
       [] [] empty_test) as both.
  cbn [plug] in both. rewrite !substitute_test in both.
  change (obsEq (test c UTru) (test c UFls)) in both.
  assert (answers:obsEq (UHalt UTru) (UHalt UFls)).
  { eapply obsEq_trans;[apply obsEq_sym;exact (obsEq_steps [] _ _ (beta_test c UTru))|].
    eapply obsEq_trans;[exact both|exact (obsEq_steps [] _ _ (beta_test c UFls))]. }
  pose proof (proj1 (obsEq_traces _ _) answers [] (UHalt UTru) ltac:(unfold obs;auto)) as agreement.
  rewrite !terminal_accepts in agreement by constructor.
  destruct (proj1 agreement (conj eq_refl eq_refl)) as [_ impossible]; discriminate.
Qed.
Print Assumptions no_abstract_codec.
