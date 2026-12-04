(* A native observer for the literal PL interface. The provider allocates
   at its type variable X and gives its caller both methods of that key. *)
From Stdlib Require Import List.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import PLRules PLLogic Derived CtxEquiv OblTests.
From Revive.FreshParam.codexClean.Operational Require Import ChurchDictionary.
From Revive.FreshParam.codexClean.Pure Require Contexts.
From Revive.FreshParam.codexClean2 Require Import Literal.
From Revive.FreshParam.codexClean2.Target Require Import Encoding.
Import ListNotations.

Definition seal := VThunk (TLamV (New (var_vty 0)
  (ret (dict (var_vty 0) TOSum) (VPair encoder decoder)))).
Definition client := CAppL (CTAppV CHole TOSum) seal.

Lemma seal_typed : [] ∣ [] ⊢FPLv seal : TU (provider TOSum).
Proof.
  unfold seal; apply T_Thunk, T_TLamV, T_New; [reflexivity|].
  apply T_Ret; [exact I|]; apply T_Pair.
  - apply T_Thunk, T_Lam; [exact I|]; apply T_Ret; [exact I|].
    eapply T_Inj; [reflexivity|apply T_Var; reflexivity|apply T_Var; reflexivity].
  - apply T_Thunk, T_Lam; [exact I|].
    eapply T_RecOSum; [reflexivity|apply T_Var; reflexivity|apply T_Var; reflexivity| |apply T_Err; exact I].
    apply T_Ret; [exact I|apply T_Var; reflexivity].
Qed.
Lemma client_typed : ctx_typed FPL client [] interface.
Proof.
  unfold client,ctx_typed. eapply CT_AppL; [|exact seal_typed].
  change (FPL ∣ [] ⊢ interface ⇝c CTAppV CHole TOSum : [] ⊢ vinst (TArr (TU (provider (var_vty 0))) TObs) TOSum).
  apply CT_TAppV; [exact I|constructor].
Qed.
Example allocation_sites : context_sites client = [var_vty 0].
Proof. reflexivity. Qed.
Lemma left_returns_true : halts (cplug client (roundtrip VTru)) VTru.
Proof. eexists; run. Qed.
Lemma right_returns_false : halts (cplug client (roundtrip VFls)) VFls.
Proof. eexists; run. Qed.
Lemma separated : ~ ctx_equiv FPL [] (roundtrip VTru) (roundtrip VFls) interface.
Proof.
  intros [_ [_ H]]. destruct (H client client_typed) as [values _].
  discriminate (halts_det _ _ _ (proj1 (values VTru) left_returns_true) right_returns_false).
Qed.

Theorem boundary : ctx_equiv PL [] (roundtrip VTru) (roundtrip VFls) interface /\
  ~ ([] ⨾ [] ⨾ [] ⊩ PEqC interface (roundtrip VTru) (roundtrip VFls)).
Proof.
  split; [exact Contexts.source_contextual|]. intros eq; apply separated.
  exact (literal [] interface _ _ (Forall_nil _) eq_refl roundtrip_typed_true roundtrip_typed_false eq).
Qed.

(* In particular a union of ordinary PL context observations cannot
   describe what this single native client sees at the literal interface. *)
Theorem no_source_tests {J : Type} (accept : J -> cm -> Prop) :
  (forall j m n, ctx_equiv PL [] m n interface -> (accept j m <-> accept j n)) ->
  ~ (forall m, [] ⊢PLc m : interface ->
       (halts (cplug client m) VTru <-> exists j, accept j m)).
Proof.
  intros invariant exact_tests.
  destruct (proj1 (exact_tests _ roundtrip_typed_true) left_returns_true) as [j accepts].
  pose proof (proj1 (invariant j _ _ Contexts.source_contextual) accepts) as accepts'.
  pose proof (proj2 (exact_tests _ roundtrip_typed_false) (ex_intro _ j accepts')) as wrong.
  discriminate (halts_det _ _ _ wrong right_returns_false).
Qed.
Print Assumptions no_source_tests.
Print Assumptions boundary.
