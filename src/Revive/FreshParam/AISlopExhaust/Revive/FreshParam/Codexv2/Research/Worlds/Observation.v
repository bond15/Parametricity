(* A test run at a physical target heap can be executed by an ordinary
   closing context. This quantifies over the complete FPL language; a
   closing abstraction may bind the term and type variables of the hole. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Operational Require Import Approximants FreshStacks.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import HeapAbstraction.
Import ListNotations.

Definition install B h k :=
 CAppR (Lam (TU B) (initialize [] h k)) (VCThunk CHole).
Definition test k m := vsubst1 k (VThunk m).
Lemma install_typed h k B : FPL ∣ h ∣ [TU B] ⊢c k:TObs ->
 ctx_typed FPL (install B h k) [] B.
Proof.
 intro H;apply (CT_AppR _ _ _ _ _ _ (TU B));[apply T_Lam;[exact I|apply initialize_typed,H]|constructor;constructor].
Qed.
Lemma install_steps h k B m :
 steps [] (cplug (install B h k) m) h (test k m).
Proof.
 eapply St_step;[apply S_Beta|].
 pose proof (initialize_run [] h k var_vty var_cty (scons (VThunk m) var_vl) [] eq_refl) as E.
 assert (I : map (subst_vty var_vty var_cty) h=h) by (clear E;induction h;cbn [map];[reflexivity|now rewrite instId'_vty, IHh]).
 cbn [app] in E;now rewrite I in E.
Qed.

Definition heap_test Γ B h F C k :=
 FPL ∣ Γ ⊢ B ⇝c C : [] ⊢ F /\ FPL ∣ h ∣ [TU F] ⊢c k:TObs.

Theorem contextual_at_heap Γ B m n h F C k :
 ctx_equiv FPL Γ m n B -> heap_test Γ B h F C k ->
 forall o,reached h (test k (cplug C m)) o <-> reached h (test k (cplug C n)) o.
Proof.
 intros E [H K] o. pose proof (ctx_equiv_cong FPL Γ m n B C [] F E H) as EC.
 pose proof (proj2 (contextual_observations_exact _ _ _ _ (proj1 EC) (proj1 (proj2 EC))) EC) as Obs.
 rewrite <-(head_prefix _ _ _ _ (install_steps h k F (cplug C m)) o).
 rewrite <-(head_prefix _ _ _ _ (install_steps h k F (cplug C n)) o).
 apply Obs,install_typed,K.
Qed.

Theorem contextual_iff_heap_tests Γ m n B :
 FPL ∣ [] ∣ Γ ⊢c m:B -> FPL ∣ [] ∣ Γ ⊢c n:B ->
 (ctx_equiv FPL Γ m n B <->
  forall h F C k,heap_test Γ B h F C k ->
   forall o,reached h (test k (cplug C m)) o <-> reached h (test k (cplug C n)) o).
Proof.
 intros M N;split;[intros E h F C k;apply contextual_at_heap,E|].
 intro H;apply (contextual_observations_exact _ _ _ _ M N).
 intros C T o.
 assert (K:FPL ∣ [] ∣ [TU TObs] ⊢c Force (var_vl 0):TObs) by (apply T_Force,T_Var;reflexivity).
 specialize (H [] TObs C (Force (var_vl 0)) (conj T K) o).
 pose proof (fun p=>head_prefix [] (test (Force (var_vl 0)) p) [] p
   (St_step _ _ _ _ _ _ (S_Force [] p) (St_refl [] p)) o) as E.
 rewrite !E in H;exact H.
Qed.
Print Assumptions contextual_iff_heap_tests.
