(* Allocation weakening is sound for the native allocator. It does not
   follow from the type of an arbitrary allocator. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Adequacy OblTests.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Boundary Require Kernel.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language.
Import ListNotations.

Definition finish := Halt VTru.
Definition unused := New TBool finish.
Definition law := PEqC TObs unused finish.
Definition aborting := VThunk Err.
Definition test := CAppL (CLam abstract_generator CHole) aborting.

Lemma test_is_typed : ctx_typed PL test [abstract_generator] TObs.
Proof.
 unfold ctx_typed,test; eapply CT_AppL;[eapply CT_Lam;[reflexivity|constructor]|].
 apply T_Thunk,T_Err;reflexivity.
Qed.
Lemma native_law : ctx_equiv FPL [] unused finish TObs.
Proof.
 apply Kernel.sound,Kernel.equation_rule.
 - apply T_New;[reflexivity|apply T_Halt,T_True].
 - apply T_Halt,T_True.
 - apply (Kernel.drop TBool finish).
Qed.
Lemma error_on_new result :
 errs (cplug test (comp schematic (generate (var_vl 0) TBool result finish))).
Proof. exists [];unfold test,aborting,generate,finish;run. Qed.
Lemma finish_never_errors : ~errs (cplug test finish).
Proof.
 intros [s X];inversion X as [|? ? L m ? ? Step Rest];subst.
 pose proof (step_det _ _ _ _ Step _ _ (S_Beta [] abstract_generator finish aborting)) as [_ E];subst.
 inversion Rest;subst;match goal with T:step _ _ _ _ |- _ => inversion T end.
Qed.
Lemma aborting_separates result :
 ~ctx_equiv PL [abstract_generator]
   (comp schematic (generate (var_vl 0) TBool result finish)) finish TObs.
Proof. intros [_ [_ H]];exact (finish_never_errors (proj1 (proj2 (H _ test_is_typed)) (error_on_new result))). Qed.

Theorem private_allocation_missing : ~ proves [] [] [] law.
Proof.
 intro H;destruct (certificate _ _ _ _ H) as (p & q & [L P] & [R Q] & D).
 assert (Tp: [abstract_generator] ⊢PLc comp schematic p:TObs).
 { exact (proj2 abstract_typed [] _ _ _ P (proj2 (lowered_ordinary _) _ _ L (basic_ordinary [])) _ basic_pl). }
 assert (Tq: [abstract_generator] ⊢PLc comp schematic q:TObs).
 { exact (proj2 abstract_typed [] _ _ _ Q (proj2 (lowered_ordinary _) _ _ R (basic_ordinary [])) _ basic_pl). }
 pose proof (Adequacy.adequacy _ _ _ _ Tp Tq D) as Bad.
 unfold unused,finish in L,R;inversion L;subst;inversion R;subst;
 repeat match goal with H:lowerC _ (Halt _) _ |- _ => inversion H;clear H;subst
                    | H:lowerV _ VTru _ |- _ => inversion H;clear H;subst end.
 eapply aborting_separates;exact Bad.
Qed.
Print Assumptions native_law.
Print Assumptions private_allocation_missing.
