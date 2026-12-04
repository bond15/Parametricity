(* The negative OSum beta law needs two distinct runtime names.  Two
   different program variables can denote the same name. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv OblTests.
Import ListNotations.

Definition key := TCase TBool.
Definition compare_variables :=
  RecOSum (var_vl 0) (VInj (var_vl 1) VTru) (Halt VTru) (Halt VFls).

Lemma compare_typed : FPL ∣ [] ∣ [key;key] ⊢c compare_variables : TObs.
Proof.
  eapply T_RecOSum with (A:=TBool); try reflexivity.
  - apply T_Var; reflexivity.
  - eapply T_Inj; [reflexivity|apply T_Var;reflexivity|constructor].
  - constructor; constructor.
  - constructor; constructor.
Qed.

Definition alias := CNew TBool (CAppL (CLam key CHole) (var_vl 0)).
Definition apart := CNew TBool (CNew TBool CHole).

Lemma alias_typed : ctx_typed FPL alias [key;key] TObs.
Proof.
  apply CT_New; [reflexivity|]. eapply CT_AppL.
  - apply CT_Lam; [exact I|apply CT_Hole].
  - apply T_Var; reflexivity.
Qed.
Lemma apart_typed : ctx_typed FPL apart [key;key] TObs.
Proof. apply CT_New; [reflexivity|]. apply CT_New; [reflexivity|apply CT_Hole]. Qed.

Lemma alias_hits heap : steps heap (cplug alias compare_variables) (heap++[TBool]) (Halt VTru).
Proof.
  eapply St_step; [apply S_New|]. cbn.
  eapply St_step; [apply S_Beta|]. cbn.
  eapply St_step; [apply S_Match|constructor].
Qed.
Lemma apart_misses heap : steps heap (cplug apart compare_variables)
  ((heap++[TBool])++[TBool]) (Halt VFls).
Proof.
  eapply St_step; [apply S_New|]. cbn.
  eapply St_step; [apply S_New|]. cbn.
  eapply St_step; [apply S_NoMatch; rewrite length_app; cbn; lia|constructor].
Qed.

Theorem distinct_variables_do_not_justify_miss :
  ~ctx_equiv FPL [key;key] compare_variables (Halt VFls) TObs.
Proof.
  intros [_ [_ contexts]].
  destruct (contexts _ alias_typed) as [halting _].
  assert (hit : halts (cplug alias compare_variables) VTru)
    by (exists [TBool]; apply (alias_hits [])).
  assert (miss : halts (cplug alias (Halt VFls)) VFls).
  { exists [TBool]. eapply St_step; [apply S_New|]. cbn.
    eapply St_step; [apply S_Beta|constructor]. }
  discriminate (halts_det _ _ _ (proj1 (halting VTru) hit) miss).
Qed.
Print Assumptions distinct_variables_do_not_justify_miss.

(* At the open context the two keys are distinguishable.  Nevertheless
   another closing context aliases them.  Object-language apartness cannot
   be interpreted as the negation of the open contextual-equivalence test. *)
Definition observe_key :=
  CNew TBool (CNew TBool
    (CAppL (CTAppC CHole TObs) (VThunk (Lam key compare_variables)))).

Lemma observe_key_typed : ctx_typed FPL observe_key [key;key] (FTy key).
Proof.
  apply CT_New; [reflexivity|]. apply CT_New; [reflexivity|].
  eapply CT_AppL with (A:=TU (TArr key TObs)).
  - rewrite <- (FTy_inst key TObs). apply CT_TAppC; [exact I|apply CT_Hole].
  - apply T_Thunk,T_Lam; [exact I|]. unfold compare_variables.
    eapply T_RecOSum with (A:=TBool); try reflexivity.
    + apply T_Var; reflexivity.
    + eapply T_Inj; [reflexivity|apply T_Var;reflexivity|constructor].
    + constructor; constructor.
    + constructor; constructor.
Qed.

Lemma observe_key_runs : forall i b, (i=0 /\ b=VTru) \/ (i=1 /\ b=VFls) ->
  halts (cplug observe_key (ret key (var_vl i))) b.
Proof.
  intros i b [[-> ->]|[-> ->]]; exists [TBool;TBool].
  all: eapply St_step; [apply S_New|cbn].
  all: eapply St_step; [apply S_New|cbn].
  all: eapply St_step; [apply S_App,S_BetaC|cbn].
  all: eapply St_step; [apply S_Beta|cbn].
  all: eapply St_step; [apply S_App,S_Force|cbn].
  all: eapply St_step; [apply S_Beta|cbn].
  all: eapply St_step; [first [apply S_Match|apply S_NoMatch;discriminate]|constructor].
Qed.

Theorem open_inequivalence_does_not_justify_miss :
  ~ctx_equiv_v FPL [key;key] (var_vl 0) (var_vl 1) key /\
  ~ctx_equiv FPL [key;key] compare_variables (Halt VFls) TObs.
Proof.
  split; [|apply distinct_variables_do_not_justify_miss].
  intros [_ [_ E]]. destruct (E _ observe_key_typed) as [H _].
  pose proof (proj1 (H VTru) (observe_key_runs 0 VTru ltac:(auto))) as T.
  discriminate (halts_det _ _ _ T (observe_key_runs 1 VFls ltac:(auto))).
Qed.
Print Assumptions open_inequivalence_does_not_justify_miss.
