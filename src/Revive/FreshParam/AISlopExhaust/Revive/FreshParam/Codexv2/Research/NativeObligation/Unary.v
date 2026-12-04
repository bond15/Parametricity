(* The target archive's AdmUEq declares every equation on one thunk
   admissible. Its actual unary-to-binary conversion is P(x) and x=y.
   Literal native observational equality interprets this formula here. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules OblTests.
From Revive.FreshParam.Codex.Logic Require Marked.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Operational Require Import Approximants FreshStacks.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Observation.
From Revive.FreshParam.Codexv2.Research.Obstructions Require Import LogicalTags.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import ChurchTest NativeHOL.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import Definable HeapAnswers Ground ModalChurch.
Import ListNotations.

Definition unary_formula := LLamV (TU answer) (PEqC TObs once_test twice_test).
Lemma unary_formed G D : G ⨾ D ⊢ₗF unary_formula:LArrV (TU answer) LProp.
Proof.
 apply FL_LamV,FL_Eq;apply T_Thunk;unfold once_test,twice_test,check_same;repeat first
 [reflexivity|exact I|apply T_Bind|apply T_Force|eapply (T_RecOSum _ _ _ _ _ _ _ TBool)
 |eapply (T_Inj _ _ _ _ _ TBool)|apply T_Var;reflexivity|apply T_Halt|apply T_True|apply T_False].
Qed.
Definition unary w m := equal_at [] TObs (once m) (twice m) w.
Definition diagonal w m n := unary w m /\ equal_at [] answer m n w.
Lemma equation_stable m w : modal (fun u=>unary u m) w <-> unary w m.
Proof. apply semantic_stability. Qed.
Lemma native_equal_refl B m s : equal_at [] B m m s.
Proof. intros u U F C k K o;reflexivity. Qed.
Lemma common_result p q e :
 (forall a b g s,steps s (subst_cm a b g p) s (Marked.result_cm e)) ->
 (forall a b g s,steps s (subst_cm a b g q) s (Marked.result_cm e)) -> included p q.
Proof.
 intros P Q a b g a' b' g' s o [h R].
 destruct (to_path _ _ _ _ (P a b g s)) as [i I], (to_path _ _ _ _ R) as [j J].
 destruct (path_terminal_prefix _ _ _ _ _ I _ _ _ J ltac:(destruct o;constructor)) as [z [_ Z]].
 assert (Eq:Marked.result_cm e=Marked.result_cm o) by (eapply terminal_path_eq;[destruct e;constructor|exact Z]).
 exists s;rewrite <-Eq;apply Q.
Qed.
Lemma callback_diagonal s v w : name_at s v w ->
 diagonal s (apply_callback callback v) (apply_callback callback w).
Proof.
 intros [i [T [-> ->]]];split;[|apply native_equal_refl].
 assert (K: forall a b g h,steps h (subst_cm a b g (once (apply_callback callback (VName i)))) h (Halt VTru)).
 { intros;unfold once,bind,check_same,callback,apply_callback,ret;cbn;run. }
 assert (L: forall a b g h,steps h (subst_cm a b g (twice (apply_callback callback (VName i)))) h (Halt VTru)).
 { intros;unfold twice,bind,check_same,callback,apply_callback,ret;cbn;run. }
 apply ground_heap;eapply (common_result _ _ (Some VTru));assumption.
Qed.
Lemma true_at_empty m n : equal_at [] TObs m n [] ->
 FPL ∣ [] ∣ [] ⊢c m:TObs -> FPL ∣ [] ∣ [] ⊢c n:TObs ->
 forall o,reached [] m o <-> reached [] n o.
Proof.
 intros E M N o. pose (k:=Force (var_vl 0)).
 assert (K:heap_test [] TObs [] TObs CHole k) by (split;[constructor|apply T_Force,T_Var;reflexivity]).
 pose proof (E [] (future_id []) TObs CHole k (conj K (conj M N)) o) as H.
 change (reached [] (Force (VThunk m)) o <-> reached [] (Force (VThunk n)) o) in H.
 now rewrite (head_prefix _ _ _ _ (St_step _ _ _ _ _ _ (S_Force [] m) (St_refl _ _)) o),
    (head_prefix _ _ _ _ (St_step _ _ _ _ _ _ (S_Force [] n) (St_refl _ _)) o) in H.
Qed.
Lemma typed_new_generator : FPL ∣ [] ∣ [] ⊢c wrapped_name:FTy token.
Proof.
 set (X:=var_vty 0). set (G:=[TU (FTy X)]).
 assert (O:FPL ∣ [] ∣ G ⊢c Wc (FTy X) (Force (var_vl 0)):trC (FTy X)).
 { eapply (proj2 W_typed);apply T_Force,T_Var;reflexivity. }
 apply (proj2 (typed_subst FPL) _ _ _ _ O (fun _=>token) (fun _=>TObs)
    (scons (VThunk (newF TBool)) var_vl) [] I).
 intros [|[|i]] A U;[injection U as <-;apply T_Thunk,T_NewF|discriminate|discriminate].
Qed.
Lemma typed_callback : FPL ∣ [] ∣ [] ⊢v callback:TU (TArr token answer).
Proof. apply T_Thunk,T_Lam;[exact I|apply T_Ret;[exact I|apply T_Var;reflexivity]]. Qed.
Lemma typed_call : FPL ∣ [] ∣ [] ⊢c native_call:answer.
Proof.
 eapply T_App;[apply (T_TAppC FPL [] [] wrapped_name _ answer I typed_new_generator)|apply typed_callback].
Qed.
Theorem native_unary_equation_refutes_church :
 ~native_church_instance (fun R=>R=diagonal).
Proof.
 intro C. assert (D:diagonal [] native_call native_call) by (apply C;[reflexivity|apply callback_diagonal]).
 destruct D as [E _]. pose proof (closed_test [] _ _ _ (proj1 (probes_typed [])) typed_call) as L.
 pose proof (closed_test [] _ _ _ (proj2 (probes_typed [])) typed_call) as R.
 rewrite (proj1 (probes _)) in L;rewrite (proj2 (probes _)) in R.
 exact (native_call_distinguished (true_at_empty _ _ E L R)).
Qed.
Print Assumptions native_unary_equation_refutes_church.

Definition under_new (R:computation_family) := forall h A p q,
 FPL ∣ h ∣ [TCase A] ⊢c p:answer -> FPL ∣ h ∣ [TCase A] ⊢c q:answer ->
 R (h++[A]) (vsubst1 p (VName (length h))) (vsubst1 q (VName (length h))) ->
 R h (New A p) (New A q).
Lemma fixed_name s i : diagonal s (ret token (VName i)) (ret token (VName i)).
Proof.
 split;[|apply native_equal_refl].
 assert (K: forall a b g h,steps h (subst_cm a b g (once (ret token (VName i)))) h (Halt VTru)).
 { intros;unfold once,bind,check_same,ret;cbn;run. }
 assert (L: forall a b g h,steps h (subst_cm a b g (twice (ret token (VName i)))) h (Halt VTru)).
 { intros;unfold twice,bind,check_same,ret;cbn;run. }
 apply ground_heap;eapply (common_result _ _ (Some VTru));assumption.
Qed.
Theorem admissible_unary_equation_not_closed_under_new : ~under_new diagonal.
Proof.
 intro H. set (p:=ret token (var_vl 0)).
 assert (P:FPL ∣ [] ∣ [token] ⊢c p:answer) by (apply T_Ret;[exact I|apply T_Var;reflexivity]).
 assert (C:diagonal [] direct direct) by (apply (H [] TBool p p P P);apply (fixed_name _ 0)).
 assert (T:FPL ∣ [] ∣ [] ⊢c direct:answer) by (apply T_New;[reflexivity|exact P]).
 pose proof (closed_test [] _ _ _ (proj1 (probes_typed [])) T) as L.
 pose proof (closed_test [] _ _ _ (proj2 (probes_typed [])) T) as R.
 rewrite (proj1 (probes _)) in L;rewrite (proj2 (probes _)) in R.
 pose proof (true_at_empty _ _ (proj1 C) L R (boolean true)) as E.
 assert (X:halts (once direct) VTru) by (eexists;unfold once,direct;run).
 assert (Y:halts (twice direct) VFls) by (eexists;unfold twice,direct;run).
 discriminate (halts_det _ _ _ (proj1 E X) Y).
Qed.
Print Assumptions admissible_unary_equation_not_closed_under_new.
