(* A single closed function refutes the native fundamental theorem for the
   naive limit of the finite arrow interpretation with unbounded answers.
   Its argument gives the function a key; the function closes over no names. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Dynamic Spans Physical FiniteDepth Towers.
Import ListNotations.

Definition read_type:=TArr (TCase TBool) (TArr TOSum TObs).
Definition read:=Lam (TCase TBool) (Lam TOSum
  (RecOSum (var_vl 1) (var_vl 0) (Halt (var_vl 0)) Err)).
Lemma read_typed:FPL ∣ [] ∣ [] ⊢c read:read_type.
Proof.
 apply T_Lam;[reflexivity|];apply T_Lam;[reflexivity|].
 eapply T_RecOSum with (A:=TBool);[reflexivity|apply T_Var;reflexivity|apply T_Var;reflexivity|
 apply T_Halt,T_Var;reflexivity|constructor;exact Logic.I].
Qed.
Lemma read_eval b s:steps s (App (App read (VName 0)) (packet 0 b)) s (Halt(bit b)).
Proof.
 eapply St_step;[apply S_App,S_Beta|];eapply St_step;[apply S_Beta|];
 eapply St_step;[apply S_Match|constructor].
Qed.
Lemma empty_access_zero (I:Set) n:access n (@nil ((I->option vty)*label n I)) 0 [].
Proof. induction n as [|n IH];[apply access_here|eapply access_trans;[apply access_lower,access_here|exact IH]]. Qed.
Lemma physical_future_zero n:access n (@nil ((bool->option vty)*label n bool)) 0 (physical 0).
Proof. apply access_extend,access_extend,empty_access_zero. Qed.

Theorem closed_function_fails n (e:env bool) :
 ~ native_computation outcomes read_type bool e n bool identifier [] (constant read).
Proof.
 intro F.
 specialize (F bool identifier 0 (physical 0) (physical_future_zero n) (constant(VName 0))).
 assert (K:key (native_value outcomes TBool bool e) 0 bool identifier (physical 0) (constant(VName 0))) by apply kbool.
 specialize (F K).
 apply now in F.
 specialize (F (packet 0) (indistinguishable_at_level 0)).
 apply now in F;specialize (F false true yes).
 destruct (proj2 F (ex_intro _ _ (read_eval true [TBool;TOSum]))) as [h H].
 pose proof (steps_halt_det _ _ _ _ (read_eval false [TBool;TOSum]) _ _ H) as Z;discriminate.
Qed.
Corollary closed_function_fails_limit e:
 ~limit (native_computation outcomes read_type bool e) bool identifier (empty bool) (constant read).
Proof. intros H;apply (closed_function_fails 0 e),(H 0). Qed.
Print Assumptions closed_function_fails_limit.
