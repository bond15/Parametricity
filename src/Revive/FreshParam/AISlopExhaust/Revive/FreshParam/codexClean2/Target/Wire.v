(* Both dictionaries send a value of a common wire type. The client holds
   a suspended encoder; the receiver inspects its result at the same type. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Derived Erase.
From Revive.FreshParam.codexClean2.Source Require Import Soundness.
From Revive.FreshParam.codexClean2.Target Require Import Language Encoding.
Import ListNotations.

Module WireRules (O : OBSERVATIONS).
Module PL := Soundness.Soundness O.
Import PL.
Lemma option_inst X B : cinst (TArr (TU (TArr (ren_vty id shift X) (var_cty 0))) (TArr (TU (var_cty 0)) (var_cty 0))) B =
 TArr (TU (TArr X B)) (TArr (TU B) B).
Proof. cbn;rewrite renSubst_vty;f_equal;f_equal;f_equal;apply idSubst_vty;reflexivity. Qed.

Lemma run_producer G A B p q k l : rawC G p q (FTy A) -> rawC (A::G) k l B ->
 rawC G (UApp p (UThunk (ULam k))) (UApp q (UThunk (ULam l))) B.
Proof.
 intros P K;eapply c_app;[|apply v_thunk,c_lam,K].
 rewrite <-(FTy_inst A B);apply c_tappC,P.
Qed.

Lemma emit_inj G W X s t v w : rawV G s t (dictionary W X) -> rawV G v w X ->
 rawV G (packet s v) (packet t w) (TU (FTy W)).
Proof.
 intros S V;unfold packet;apply v_thunk;eapply c_recProd;[exact S|].
 eapply c_app;[apply c_force,raw_var;reflexivity|]. apply raw_weaken with (G:=G);[reflexivity|exact V].
Qed.

Lemma emit_match G W X B s t v w m n f h :
 rawV G s t (dictionary W X) -> rawV G v w (TU (FTy W)) -> rawC (X::G) m n B -> rawC G f h B ->
 rawC G (request s v m f) (request t w n h) B.
Proof.
 intros S V C D;unfold request,inspect,call; eapply run_producer;[apply c_force,V|].
 unfold body;eapply c_recProd;[eapply (raw_weaken G);[reflexivity|exact S]|].
 unfold call3,call2,call. eapply c_app;[|eapply (raw_weaken G);[reflexivity|apply v_thunk,D]].
 eapply c_app;[|eapply (raw_weaken G);[reflexivity|apply v_thunk,c_lam,C]].
 rewrite <-(option_inst X B);apply c_tappC.
 eapply c_app with (A:=W);[apply c_force,raw_var;reflexivity|apply raw_var;reflexivity].
Qed.
End WireRules.
