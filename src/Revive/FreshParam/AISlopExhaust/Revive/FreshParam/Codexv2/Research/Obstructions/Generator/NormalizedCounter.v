(* A strictly syntactic garbage test cannot commute with all native
   equations. Here a beta step removes the only occurrence of the key. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Adequacy OblTests.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Parametric Require Garbage.
From Revive.FreshParam.Codexv2.Research.Boundary Require Kernel.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language FreshFormulas Incomplete.
Import ListNotations.

Definition token := TCase TBool.
Definition apparent_use := App (Lam token finish) (var_vl 0).
Definition live := New TBool apparent_use.
Definition eqn := PEqC TObs live unused.
Definition body_eq := PEqC TObs apparent_use finish.

Lemma retained : Garbage.C live=live /\ Garbage.C unused=finish.
Proof. split;reflexivity. Qed.
Lemma body_typed : [token] ⊢Fc apparent_use:TObs.
Proof. eapply T_App;[apply T_Lam;[exact I|apply T_Halt,T_True]|apply T_Var;reflexivity]. Qed.
Lemma body_native_beta : Kernel.equation [token] TObs apparent_use finish.
Proof.
 apply Kernel.equation_rule;[exact body_typed|apply T_Halt,T_True|].
 apply Kernel.internal. econstructor;[intros;apply S_Beta|constructor].
Qed.
Theorem native_new_congruence : ctx_equiv FPL [] live unused TObs.
Proof.
 apply Kernel.sound. change (Kernel.equation [] TObs (cplug (CNew TBool CHole) apparent_use)
                                                     (cplug (CNew TBool CHole) finish)).
 eapply Kernel.context_rule;[apply body_native_beta|apply CT_New;[reflexivity|constructor]].
Qed.

Lemma before_allocation : normalized_proves Garbage.V [token] [] [] body_eq.
Proof.
 change (proves [token] [] [] (PEqC TObs apparent_use finish)).
 assert (T: [token] ⨾ [] ⊢ₗF body_eq:LProp).
 { apply FL_Eq;apply T_Thunk;[exact body_typed|apply T_Halt,T_True]. }
 destruct (formula_total _ _ _ _ T schematic basic_pl) as (p & P & _).
 exists [],p;split;[constructor|split;[exact P|]].
 unfold body_eq,PEqC in P;inversion P;subst.
 repeat match goal with
 | H:vi _ _ _ _ |- _ => destruct H as [? _]
 | H:lowerV _ (VThunk _) _ |- _ => inversion H;clear H;subst
 | H:lowerC _ apparent_use _ |- _ => unfold apparent_use in H
 | H:lowerC _ finish _ |- _ => unfold finish in H
 | H:lowerC _ (App _ _) _ |- _ => inversion H;clear H;subst
 | H:lowerC _ (Lam _ _) _ |- _ => inversion H;clear H;subst
 | H:lowerC _ (Halt _) _ |- _ => inversion H;clear H;subst
 | H:lowerV _ VTru _ |- _ => inversion H;clear H;subst
 | H:lowerV _ (var_vl _) _ |- _ => inversion H;clear H;subst
 end.
 apply (D_BetaLam _ _ _ (compiled_type token) (Halt VTru) (var_vl 0) TObs);
 [apply T_Halt,T_True|apply T_Var;reflexivity].
Qed.

Lemma any_aborted result m :
 errs (cplug test (comp schematic (generate (var_vl 0) TBool result m))).
Proof. exists [];unfold test,aborting,generate;run. Qed.
Theorem after_allocation : ~ normalized_proves Garbage.V [] [] [] eqn.
Proof.
 change (~proves [] [] [] (PEqC TObs live finish)).
 intro H;destruct (certificate _ _ _ _ H) as (p & q & [L P] & [R Q] & D).
 assert (Tp:[abstract_generator] ⊢PLc comp schematic p:TObs).
 { exact (proj2 abstract_typed [] _ _ _ P (proj2 (lowered_ordinary _) _ _ L (basic_ordinary [])) _ basic_pl). }
 assert (Tq:[abstract_generator] ⊢PLc comp schematic q:TObs).
 { exact (proj2 abstract_typed [] _ _ _ Q (proj2 (lowered_ordinary _) _ _ R (basic_ordinary [])) _ basic_pl). }
 destruct (Adequacy.adequacy _ _ _ _ Tp Tq D) as [_ [_ Sep]].
 unfold live in L;inversion L;subst.
 unfold finish in R;inversion R;subst;repeat match goal with H:lowerV _ VTru _ |- _=>inversion H;clear H;subst end.
 eapply finish_never_errors.
 eapply (proj1 (proj2 (Sep test test_is_typed)));apply any_aborted.
Qed.

Theorem no_native_new_rule :
 ~(forall G A B m n,
   normalized_proves Garbage.V (TCase A::G) [] [] (PEqC B m n) ->
   normalized_proves Garbage.V G [] [] (PEqC B (New A m) (New A n))).
Proof. intros F;exact (after_allocation (F [] TBool TObs apparent_use finish before_allocation)). Qed.
Print Assumptions before_allocation.
Print Assumptions native_new_congruence.
Print Assumptions no_native_new_rule.
