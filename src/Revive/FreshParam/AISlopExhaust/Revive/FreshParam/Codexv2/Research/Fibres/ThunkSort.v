(* Computation carriers used for Adm and the thunk-value carrier in the
   paper are isomorphic under its actual contextual equivalences. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Stacks NativeAlgebra.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel PublicPredicates ProgramPredicates.
Import ListNotations.

Definition return_to_argument A := CAppR (Lam A (ret A (var_vl 0))) (VCThunk CHole).
Definition force_return B := CAppL (CTAppC CHole B) (VThunk (Lam (TU B) (Force (var_vl 0)))).
Lemma returning Γ B : FPL ∣ Γ ⊢ B ⇝c return_to_argument (TU B):Γ ⊢ FTy (TU B).
Proof. apply (CT_AppR _ _ _ _ _ _ (TU B));[apply T_Lam;[exact I|apply T_Ret;[exact I|apply T_Var;reflexivity]]|apply VCT_Thunk,CT_Hole]. Qed.
Lemma forcing Γ B : FPL ∣ Γ ⊢ FTy (TU B) ⇝c force_return B:Γ ⊢ B.
Proof.
 apply (CT_AppL _ _ _ _ _ _ (TU (TArr (TU B) B))).
 - rewrite <-FTy_inst;apply CT_TAppC;[exact I|constructor].
 - apply T_Thunk,T_Lam;[exact I|apply T_Force,T_Var;reflexivity].
Qed.
Lemma fill_ret A v : vsubst1 (ret A (var_vl 0)) v=ret A v.
Proof. unfold vsubst1;rewrite ret_sub instId'_vty;reflexivity. Qed.
Lemma return_step B m : pure_steps (cplug (return_to_argument (TU B)) m) (ret (TU B) (VThunk m)).
Proof. econstructor;[intros;apply S_Beta|rewrite fill_ret;constructor]. Qed.
Lemma force_steps B v : pure_steps (cplug (force_return B) (ret (TU B) v)) (Force v).
Proof.
 econstructor;[intros;apply S_App,S_BetaC|]. cbn [ret tsubstC subst_cm].
 econstructor;[intros;apply S_Beta|]. unfold vsubst1,tsubstC;cbn.
 rewrite renSubst_vl substSubst_vl.
 replace (subst_vl _ _ _ v) with v by (symmetry;apply idSubst_vl;reflexivity).
 econstructor;[intros;apply S_App,S_Force|]. econstructor;[intros;apply S_Beta|constructor].
Qed.
Lemma pure_equal G B m n : FPL ∣ [] ∣ G ⊢c m:B -> FPL ∣ [] ∣ G ⊢c n:B ->
 pure_steps m n -> ctx_equiv FPL G m n B.
Proof. intros M N S;apply Kernel.sound,equation_rule;[exact M|exact N|apply internal,S]. Qed.
Lemma value_return G B m : FPL ∣ [] ∣ G ⊢c m:B ->
 ctx_equiv FPL G (cplug (return_to_argument (TU B)) m) (ret (TU B) (VThunk m)) (FTy (TU B)).
Proof.
 intro M;apply pure_equal;[exact (proj1 (plug_typed _ _ _ _ M) _ _ _ (returning _ _))|
 apply T_Ret;[exact I|apply T_Thunk,M]|apply return_step].
Qed.
Lemma value_force G B v : FPL ∣ [] ∣ G ⊢v v:TU B ->
 ctx_equiv FPL G (cplug (force_return B) (ret (TU B) v)) (Force v) B.
Proof.
 intro V;apply pure_equal;[exact (proj1 (plug_typed _ _ _ _ (T_Ret FPL [] G (TU B) v I V)) _ _ _ (forcing _ _))|
 apply T_Force,V|apply force_steps].
Qed.
Lemma thunks_respect G B m n : ctx_equiv FPL G m n B -> ctx_equiv_v FPL G (VThunk m) (VThunk n) (TU B).
Proof.
 intro E;unfold ctx_equiv_v;eapply ctx_equiv_trans;[apply ctx_equiv_sym,value_return;exact (proj1 E)|].
 eapply ctx_equiv_trans;[eapply ctx_equiv_cong;[exact E|apply returning]|apply value_return;exact (proj1 (proj2 E))].
Qed.
Lemma force_respects G B v w : FPL ∣ [] ∣ G ⊢v v:TU B -> FPL ∣ [] ∣ G ⊢v w:TU B ->
 ctx_equiv_v FPL G v w (TU B) -> ctx_equiv FPL G (Force v) (Force w) B.
Proof.
 intros V W E;unfold ctx_equiv_v in E;eapply ctx_equiv_trans;[apply ctx_equiv_sym,value_force,V|].
 eapply ctx_equiv_trans;[eapply ctx_equiv_cong;[exact E|apply forcing]|apply value_force,W].
Qed.
Lemma force_thunk G B m : FPL ∣ [] ∣ G ⊢c m:B -> ctx_equiv FPL G (Force (VThunk m)) m B.
Proof. intro M;apply pure_equal;[apply T_Force,T_Thunk,M|exact M|econstructor;[intros;apply S_Force|constructor]]. Qed.
Lemma thunk_force G B v : FPL ∣ [] ∣ G ⊢v v:TU B -> ctx_equiv_v FPL G (VThunk (Force v)) v (TU B).
Proof.
 intro V;unfold ctx_equiv_v;apply Kernel.sound.
 rewrite -(fill_ret (TU B) (VThunk (Force v))) -(fill_ret (TU B) v).
 apply (thunk_eta_rule G B (FTy (TU B)));[exact V|apply T_Ret;[exact I|apply T_Var;reflexivity]].
Qed.
Theorem thunk_sort G B v w : FPL ∣ [] ∣ G ⊢v v:TU B -> FPL ∣ [] ∣ G ⊢v w:TU B ->
 (ctx_equiv_v FPL G v w (TU B) <-> ctx_equiv FPL G (Force v) (Force w) B).
Proof.
 intros V W;split;[apply force_respects;assumption|intro E].
 eapply ctx_equiv_trans;[apply ctx_equiv_sym,thunk_force,V|].
 eapply ctx_equiv_trans;[apply thunks_respect,E|apply thunk_force,W].
Qed.
Print Assumptions thunk_sort.
