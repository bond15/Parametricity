(* Source programs cannot mention the case bound by a fresh abstraction.
   They elaborate structurally, at ordinary interfaces. Foreign bodies
   that do use the local case can use Local.abstract directly. *)
From Stdlib Require Import List Bool.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate.
From Revive.FreshParam.Codex.Bridge Require Import TTSound.
From Revive.FreshParam.Codexv2.Research.Boundary Require Kernel.
From Revive.FreshParam.Codexv2.Research.Parametric Require Local.
Import ListNotations.

Definition insert (active:bool) m := if active then New (var_vty 0)
 (ren_cm id id unscoped.shift m) else m.

Fixpoint elabV active v := match v with
| var_vl x => var_vl x | VTru => VTru | VFls => VFls
| VPair v w => VPair (elabV active v) (elabV active w)
| VThunk m => VThunk (elabC active m)
| VInj k v => VInj (elabV active k) (elabV active v)
| VName i => VName i end
with elabC active m := match m with
| Force v => Force (elabV active v)
| Lam A m => Lam A (elabC active m)
| App m v => App (elabC active m) (elabV active v)
| TLamV m => TLamV (insert active (elabC active m))
| TAppV m A => TAppV (elabC active m) A
| TLamC m => TLamC (elabC active m)
| TAppC m B => TAppC (elabC active m) B
| RecB v m n => RecB (elabV active v) (elabC active m) (elabC active n)
| RecProd v m => RecProd (elabV active v) (elabC active m)
| Halt v => Halt (elabV active v) | Err => Err
| Fix B m => Fix B (elabC active m)
| New A m => New A (elabC active m)
| RecOSum k v m n => RecOSum (elabV active k) (elabV active v) (elabC active m) (elabC active n)
end.

Scheme value_induction := Induction for vl Sort Prop
 with computation_induction := Induction for cm Sort Prop.
Combined Scheme syntax_induction from value_induction, computation_induction.

Lemma plain : (forall v,elabV false v=v) /\ (forall m,elabC false m=m).
Proof. apply syntax_induction;cbn;congruence. Qed.

Theorem typed active :
 (forall S Γ v A, FPL ∣ S ∣ Γ ⊢v v : A -> FPL ∣ S ∣ Γ ⊢v elabV active v : A) /\
 (forall S Γ m B, FPL ∣ S ∣ Γ ⊢c m : B -> FPL ∣ S ∣ Γ ⊢c elabC active m : B).
Proof.
 apply (typed_ind FPL);intros;cbn [elabV elabC];try solve [econstructor;eassumption|constructor].
 apply T_TLamV. destruct active;cbn [insert];[apply T_New;[reflexivity|apply typed_cwk]|]; assumption.
Qed.

Section fundamental.
Context `{fplG Σ}.
Lemma insert_compat a b Γ B m n :
 qC true Γ m n B ⊢ qC true Γ (insert a m) (insert b n) B.
Proof.
 destruct a,b;cbn [insert];try reflexivity.
 - iIntros "#H". iApply Kernel.garbage_left. iApply Kernel.garbage_right. done.
 - apply Kernel.garbage_left.
 - apply Kernel.garbage_right.
Qed.

Local Ltac use_relation := match goal with IH : _ = _ → bi_emp_valid _ |- _ => iApply (IH eq_refl) end.
Theorem related a b :
 (forall S Γ v A, FPL ∣ S ∣ Γ ⊢v v : A -> S=[] ->
   ⊢ qV true Γ (elabV a v) (elabV b v) A) /\
 (forall S Γ m B, FPL ∣ S ∣ Γ ⊢c m : B -> S=[] ->
   ⊢ qC true Γ (elabC a m) (elabC b m) B).
Proof.
 apply (typed_ind FPL);intros;subst;cbn [elabV elabC].
 - iApply q_var;done.
 - iApply q_true.
 - iApply q_false.
 - iApply q_pair;use_relation.
 - iApply q_thunk;use_relation.
 - iApply q_inj;use_relation.
 - destruct n;discriminate.
 - iApply q_force;use_relation.
 - iApply q_lam;use_relation.
 - iApply q_app;use_relation.
 - iApply q_tlamV. iApply insert_compat. use_relation.
 - iApply q_tappV;use_relation.
 - iApply q_tlamC;use_relation.
 - iApply q_tappC;use_relation.
 - iApply q_recB;use_relation.
 - iApply q_recPair;use_relation.
 - iApply q_halt;use_relation.
 - iApply q_err.
 - iApply q_fix;use_relation.
 - iApply q_new;use_relation.
 - iApply q_recOSum;use_relation.
Qed.
End fundamental.

Theorem elaboration Γ B m : FPL ∣ [] ∣ Γ ⊢c m : B ->
 ctx_equiv FPL Γ (elabC true m) m B.
Proof.
 intro M. rewrite <-(proj2 plain m) at 2.
 apply native_sound; [apply (proj2 (typed true)),M|apply (proj2 (typed false)),M| |];
   intros;apply (proj2 (related _ _) _ _ _ _ M eq_refl).
Qed.
Print Assumptions elaboration.
