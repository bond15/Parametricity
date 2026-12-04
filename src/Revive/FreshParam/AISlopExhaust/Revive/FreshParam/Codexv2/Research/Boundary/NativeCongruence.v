(* The native equational calculus is compatible with the operations on
   cases and named sums, including open code under a branch binder. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv PLRules.
From Revive.FreshParam.Codex.Bridge Require Import WrapperSubst Stacks.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Congruence
 Patterns Values Environments LocalRules.
Import ListNotations.
Local Notation wk := (ren_cm id id unscoped.shift).
Local Notation wv := (ren_vl id id unscoped.shift).
Lemma inject_left Γ A s t x : vequation Γ (TCase A) s t -> FPL ∣ [] ∣ Γ ⊢v x:A ->
 vequation Γ TOSum (VInj s x) (VInj t x).
Proof.
 intros E;remember (TCase A) as T eqn:Eq;revert A Eq x.
 induction E;intros A0 Eq x Hx;subst.
 - apply value_refl;eapply T_Inj;[reflexivity|exact H|exact Hx].
 - apply value_sym;eapply IHE;[reflexivity|exact Hx].
 - eapply value_trans;[eapply IHE1|eapply IHE2];[reflexivity|exact Hx|reflexivity|exact Hx].
 - eapply (value_plug _ _ _ _ (VCInjL K x));[exact H|econstructor;[reflexivity|exact H0|exact Hx]].
 - pose proof (value_thunk_eta_under Γ B TOSum v (VInj f (wv x)) H
    ltac:(eapply T_Inj;[reflexivity|exact H0|apply typed_wk,Hx])) as E.
   change (vequation Γ TOSum
     (VInj (fill_value f (VThunk (Force v))) (fill_value (wv x) (VThunk (Force v))))
     (VInj (fill_value f v) (fill_value (wv x) v))) in E;now rewrite !fill_weaken_value in E.
Qed.
Lemma inject_right Γ A s v w : vequation Γ A v w -> FPL ∣ [] ∣ Γ ⊢v s:TCase A ->
 vequation Γ TOSum (VInj s v) (VInj s w).
Proof.
 intro E;revert s;induction E;intros s Hs.
 - apply value_refl;eapply T_Inj;[reflexivity|exact Hs|exact H].
 - apply value_sym,IHE,Hs.
 - eapply value_trans;[apply IHE1,Hs|apply IHE2,Hs].
 - eapply (value_plug _ _ _ _ (VCInjR s K));[exact H|econstructor;[reflexivity|exact Hs|exact H0]].
 - pose proof (value_thunk_eta_under Γ B TOSum v (VInj (wv s) f) H
    ltac:(eapply T_Inj;[reflexivity|apply typed_wk,Hs|exact H0])) as E.
   change (vequation Γ TOSum
     (VInj (fill_value (wv s) (VThunk (Force v))) (fill_value f (VThunk (Force v))))
     (VInj (fill_value (wv s) v) (fill_value f v))) in E;now rewrite !fill_weaken_value in E.
Qed.
Lemma inject_congr Γ A s t v w : vequation Γ (TCase A) s t -> vequation Γ A v w ->
 vequation Γ TOSum (VInj s v) (VInj t w).
Proof. intros K X;eapply value_trans;[apply (inject_left _ _ _ _ _ K (proj1 (veq_typed _ _ _ _ X)))|apply (inject_right _ _ _ _ _ X (proj2 (veq_typed _ _ _ _ K)))]. Qed.
Lemma sum_fill s x m n v :
 vsubst1 (RecOSum s x (ren_cm id id (up_ren unscoped.shift) m) (wk n)) v=
 RecOSum (fill_value s v) (fill_value x v) m n.
Proof. unfold vsubst1,fill_value;cbn [subst_cm];f_equal;rewrite renSubst_cm;apply idSubst_cm;intros [|i];reflexivity. Qed.
Lemma sum_components Γ A B s t v w m n : vequation Γ (TCase A) s t -> vequation Γ TOSum v w ->
 FPL ∣ [] ∣ A::Γ ⊢c m:B -> FPL ∣ [] ∣ Γ ⊢c n:B -> equation Γ B (RecOSum s v m n) (RecOSum t w m n).
Proof.
 intros K X M N. destruct (veq_typed _ _ _ _ K) as [Ts Tt];destruct (veq_typed _ _ _ _ X) as [Tv Tw].
 set (body:=ren_cm id id (up_ren unscoped.shift) m).
 assert (W:forall D,FPL ∣ [] ∣ A::D::Γ ⊢c body:B).
 { intro D;eapply (typed_cren FPL [] (A::Γ));[intros [|i];reflexivity|exact M]. }
 pose proof (use_value _ _ _ _ (RecOSum (var_vl 0) (wv v) body (wk n)) B K
  ltac:(eapply T_RecOSum;[reflexivity|apply T_Var;reflexivity|apply typed_wk,Tv|apply W|apply typed_cwk,N])) as L.
 pose proof (use_value _ _ _ _ (RecOSum (wv t) (var_vl 0) body (wk n)) B X
  ltac:(eapply T_RecOSum;[reflexivity|apply typed_wk,Tt|apply T_Var;reflexivity|apply W|apply typed_cwk,N])) as R.
 unfold body in L,R;rewrite !sum_fill !fill_weaken_value in L,R;eapply transitivity_rule;[exact L|exact R].
Qed.
Lemma sum_congr Γ A B s t v w m m' n n' : vequation Γ (TCase A) s t -> vequation Γ TOSum v w ->
 equation (A::Γ) B m m' -> equation Γ B n n' -> equation Γ B (RecOSum s v m n) (RecOSum t w m' n').
Proof.
 intros K X M N;destruct (veq_typed _ _ _ _ K) as [Ts Tt];destruct (veq_typed _ _ _ _ X) as [Tv Tw];
 destruct (equation_typed _ _ _ _ M) as [Tm Tm'];destruct (equation_typed _ _ _ _ N) as [Tn Tn'].
 eapply transitivity_rule;[exact (sum_components _ _ _ _ _ _ _ _ _ K X Tm Tn)|].
 eapply transitivity_rule;[eapply (context_rule _ _ _ _ (CRecOSum2 t w CHole n) _ _ M);econstructor;[reflexivity|exact Tt|exact Tw|constructor|exact Tn]|].
 eapply (context_rule _ _ _ _ (CRecOSum3 t w m' CHole) _ _ N);econstructor;[reflexivity|exact Tt|exact Tw|exact Tm'|constructor].
Qed.
