(* A native split boundary has a genuine obstruction in the free allocator
   theory. The test never examines the supplied public implementation. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Adequacy OblTests Derived CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts Adapters.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Patterns Values NativePatterns PositiveGraph UniformContexts.
Import ListNotations.
Definition A := TU (TAllV TObs).
Definition always := VThunk (TLamV (Halt VTru)).
Definition arg := VThunk (Lam A (TAppV (Force (var_vl 0)) TBool)).
Definition aborting := VThunk Err.
Definition observe := CAppL (CLam abstract_generator (CAppL (CTAppC CHole TObs) arg)) aborting.
Lemma observation_typed : ctx_typed PL observe [abstract_generator] (compiled_result (FTy A)).
Proof.
 unfold ctx_typed,observe;eapply CT_AppL;[eapply CT_Lam;[reflexivity|]|apply T_Thunk,T_Err;reflexivity].
 eapply CT_AppL with (A:=TU (TArr A TObs));[|apply T_Thunk,T_Lam;[reflexivity|]].
 - change (PL ∣ [abstract_generator] ⊢ FTy A ⇝c CTAppC CHole TObs : [abstract_generator] ⊢ cinst (TArr (TU (TArr (ren_vty id shift A) (var_cty 0))) (var_cty 0)) TObs).
   eapply CT_TAppC;[reflexivity|constructor].
 - change (PL ∣ [] ∣ [A;abstract_generator] ⊢c TAppV (Force (var_vl 0)) TBool:vinst TObs TBool).
   apply T_TAppV;[reflexivity|apply T_Force,T_Var;reflexivity].
Qed.

Ltac exposed_code :=
 repeat match goal with
 | H:lowerC _ (TLamV _) _ |- _ => inversion H;clear H;subst
 | H:lowerC _ (TLamC _) _ |- _ => inversion H;clear H;subst
 | H:lowerC _ (Lam _ _) _ |- _ => inversion H;clear H;subst
 | H:lowerC _ (App _ _) _ |- _ => inversion H;clear H;subst
 | H:lowerC _ (Force _) _ |- _ => inversion H;clear H;subst
 | H:lowerC _ (Halt _) _ |- _ => inversion H;clear H;subst
 | H:lowerC _ (New _ _) _ |- _ => inversion H;clear H;subst
 | H:lowerV _ (VThunk _) _ |- _ => inversion H;clear H;subst
 | H:lowerV _ (var_vl _) _ |- _ => inversion H;clear H;subst
 | H:lowerV _ VTru _ |- _ => inversion H;clear H;subst
 end.
Lemma all_inputs_fail z p : lowerC (compiler_env []) (return_map true false A z) p ->
 errs (cplug observe (comp schematic p)).
Proof. intro L;cbn in L;exposed_code;exists [];unfold observe,arg,A,aborting;run. Qed.
Lemma private_returns q : lowerC (compiler_env []) (ret A always) q ->
 halts (cplug observe (comp schematic q)) VTru.
Proof. intro L;unfold ret,always,A in L;cbn in L;exposed_code;exists [];unfold observe,arg,A,aborting;run. Qed.

Lemma incompatible s p t v : steps s p t (Halt v) -> forall u, ~steps s p u Err.
Proof.
 intro H;remember (Halt v) as last eqn:E;induction H;subst;intros u Bad.
 - inversion Bad;subst;match goal with S:step _ (Halt _) _ _ |- _=>inversion S end.
 - inversion Bad;subst;[inversion H|]. match goal with S:step _ _ _ _ |- _=>
   first [pose proof (step_det _ _ _ _ H _ _ S) as [P Q];subst;apply (IHsteps eq_refl u);assumption] end.
Qed.
Theorem uniform_witness_impossible z : ~proves [] [] [] (graph A z always).
Proof.
 intro E;destruct (certificate _ _ _ _ E) as (p & q & P & Q & D).
 pose proof (Adequacy.adequacy _ _ _ _ (component_typed _ _ _ _ P) (component_typed _ _ _ _ Q) D) as [_ [_ T]].
 destruct (private_returns _ (proj1 Q)) as [s H].
 destruct (proj1 (proj2 (T _ observation_typed)) (all_inputs_fail _ _ (proj1 P))) as [u U].
 exact (incompatible _ _ _ _ H _ U).
Qed.
Definition good := converted false true A always.
Lemma always_typed : [] ⊢Fv always:A.
Proof. apply T_Thunk,T_TLamV,T_Halt,T_True. Qed.
Theorem native_graph : NativePatterns.entails [] [] [] (graph A good always).
Proof. apply graph_export;[reflexivity|apply always_typed|exact I]. Qed.
Theorem canonical_mark_exists : exists q,
 formula schematic [] (graph A good always) q /\ hG schematic [] ⨾ [] ⊢ₗ q:LProp.
Proof.
 apply (formula_total [] [] _ LProp);[eapply graph_formed;[reflexivity|exact (converted_typed false true A [] always eq_refl I always_typed)|apply always_typed]|apply basic_pl].
Qed.
Theorem native_proof_does_not_transfer :
 NativePatterns.entails [] [] [] (graph A good always) /\ ~proves [] [] [] (graph A good always).
Proof. split;[apply native_graph|apply uniform_witness_impossible]. Qed.
Print Assumptions uniform_witness_impossible.
Print Assumptions native_graph.
Print Assumptions canonical_mark_exists.
