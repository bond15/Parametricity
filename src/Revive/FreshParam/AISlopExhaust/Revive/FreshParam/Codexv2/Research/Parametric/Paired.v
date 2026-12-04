(* The typed allocation operation for two different payload types is derived.
   Put both binders in the same context, use one variable on each side, and
   cancel the unused allocation on each side by native garbage collection. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Safety.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import Subalgebras.
From Revive.FreshParam.Codexv2.Research.Boundary Require Kernel.
Import ListNotations.

Definition pair {T:Type} (l r:T) (i:bool) := if i then l else r.
Local Notation wk := (ren_cm id id unscoped.shift).
Local Notation under := (ren_cm id id (upRen_vl_vl unscoped.shift)).

Lemma weaken Γ m B A : FPL ∣ [] ∣ Γ ⊢c m : B -> FPL ∣ [] ∣ A::Γ ⊢c wk m : B.
Proof.
 intros H. pose proof (proj2 (typed_ren FPL) _ _ _ _ H id id unscoped.shift (A::Γ)) as K.
 rewrite rinstId'_cty in K. apply K. intro i. simpl.
 destruct (nth_error Γ i);cbn;[rewrite rinstId'_vty|];reflexivity.
Qed.
Lemma beneath_new A m : wk (New A m) = New A (under m).
Proof. cbn. rewrite rinstId'_vty. reflexivity. Qed.
Lemma garbage Γ A B m : FPL ∣ [] ∣ Γ ⊢c m : B ->
 ctx_equiv FPL Γ (New A (wk m)) m B.
Proof. intro M. apply Kernel.sound,Kernel.equation_rule;auto using Kernel.drop.
 apply T_New;[reflexivity|apply weaken,M].
Qed.

Theorem paired_allocation (P:relation bool) A A' B B' :
 subalgebra (pair B B') P -> forall Γ m n,
 FPL ∣ [] ∣ TCase A::Γ ⊢c m : B ->
 FPL ∣ [] ∣ TCase A'::Γ ⊢c n : B' ->
 P (TCase A'::TCase A::Γ) (pair (wk m) (under n)) ->
 P Γ (pair (New A m) (New A' n)).
Proof.
 intros S Γ m n M N H.
 assert (N' : FPL ∣ [] ∣ TCase A::Γ ⊢c New A' (under n) : B').
 { rewrite <- beneath_new. apply weaken,T_New;[reflexivity|exact N]. }
 assert (NT : FPL ∣ [] ∣ TCase A'::TCase A::Γ ⊢c under n : B') by (inversion N';subst;assumption).
 set (q:=pair (wk m) (under n)).
 assert (QT : typed_tuple (pair B B') (TCase A'::TCase A::Γ) q).
 { intros []; cbn; [apply weaken,M|exact NT]. }
 pose proof (allocate_together S _ A' _ QT H) as H1.
 assert (QT1 : typed_tuple (pair B B') (TCase A::Γ) (fun i=>New A' (q i))).
 { intros i. apply T_New; [reflexivity|apply QT]. }
 pose proof (allocate_together S _ A _ QT1 H1) as H2.
 eapply (respects S Γ _ _ _ H2).
Unshelve.
 intros []; cbn.
 - eapply (ctx_equiv_cong _ _ _ _ _ (CNew A CHole));[apply garbage,M|constructor;[reflexivity|constructor]].
 - rewrite <- beneath_new. apply garbage,T_New;[reflexivity|exact N].
Qed.
Print Assumptions paired_allocation.
