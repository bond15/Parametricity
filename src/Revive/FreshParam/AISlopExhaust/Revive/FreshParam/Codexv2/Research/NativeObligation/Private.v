(* Two physical native stores need not have the same size. Allocation
   introduces one pair of previously unavailable names, carrying a label
   for their common representation invariant. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests Translate.
From Revive.FreshParam.Codex.Operational Require Import Approximants FreshStacks.
Import ListNotations.
Section pairs.
Context (label:Type).
Record world := World { left_heap:list vty; right_heap:list vty; names:list (nat*nat*label) }.
Definition push w A B r := World (left_heap w++[A]) (right_heap w++[B])
 ((length (left_heap w),length (right_heap w),r)::names w).
Inductive future : world->world->Prop :=
| now w : future w w
| grow w u A B r : future w u -> future w (push u A B r).
Definition registered w A B r i j := nth_error (left_heap w) i=Some A /\
 nth_error (right_heap w) j=Some B /\ In (i,j,r) (names w).
Lemma push_registers w A B r :
 registered (push w A B r) A B r (length (left_heap w)) (length (right_heap w)).
Proof. unfold registered,push;cbn;rewrite !nth_error_app2 by lia;rewrite !PeanoNat.Nat.sub_diag;auto. Qed.
Lemma private_names w A B r : forall C D,
 ~registered w C D r (length (left_heap w)) (length (right_heap w)) /\
 registered (push w A B r) A B r (length (left_heap w)) (length (right_heap w)).
Proof.
 intros C D;split;[intros [X _]|apply push_registers].
 assert (N:nth_error (left_heap w) (length (left_heap w))=None) by (apply nth_error_None;lia);congruence.
Qed.
Definition family := world->cm->cm->Prop.
Definition binds (R:family) := forall w A B r p q x y,
 steps (left_heap w) p (left_heap w++[A]) x ->
 steps (right_heap w) q (right_heap w++[B]) y ->
 R (push w A B r) x y -> R w p q.
Definition branch m (h:list vty) := vsubst1 m (VName (length h)).
Theorem native_new R : binds R -> forall w A B r m n,
 R (push w A B r) (branch m (left_heap w)) (branch n (right_heap w)) ->
 R w (New A m) (New B n).
Proof.
 intros H w A B r m n K;eapply H;[eapply St_step;[apply S_New|constructor]|eapply St_step;[apply S_New|constructor]|exact K].
Qed.
Definition generator A := subst_cm (fun _=>TCase A) (fun _=>TObs)
 (scons (VThunk (newF A)) var_vl) (Wc (FTy (var_vty 0)) (Force (var_vl 0))).
Lemma generator_run w A B k : steps w (invoke (generator A) B k) (w++[A])
 (apply_callback k (VName (length w))).
Proof.
 unfold generator,invoke,apply_callback;cbn.
 repeat (eapply St_step;[solve [repeat econstructor;try (intros ?;discriminate)]|cbn]).
 match goal with |- steps (w++[?X]) _ _ _ => replace X with A end.
 - match goal with |- steps _ (App (Force ?x) _) _ _ => replace x with k end;[constructor|].
   symmetry;rewrite !renRen_vl,!renSubst_vl,!substSubst_vl;apply idSubst_vl;intros i;reflexivity.
 - symmetry;rewrite !renRen_vty,!renSubst_vty,!substSubst_vty;apply idSubst_vty;intros i;reflexivity.
Qed.
Theorem wrapped_church_private (R:family) w A B Q Q' r k l : binds R ->
 (forall u,future w u -> forall i j,registered u A B r i j ->
   R u (apply_callback k (VName i)) (apply_callback l (VName j))) ->
 R w (invoke (generator A) Q k) (invoke (generator B) Q' l).
Proof.
 intros H K;eapply (H w A B r);[apply generator_run|apply generator_run|].
 apply K;[apply grow,now|apply push_registers].
Qed.
Lemma same_wrapper : generator TBool=wrapped_name.
Proof. reflexivity. Qed.

(* Strict observation pairs give one independent operational source for
   the binding law, without fixing an admissibility syntax. *)
Inductive stack_at h : cty->list frame->Prop :=
| observation_stack : stack_at h TObs []
| argument_stack A B v k : FPL ∣ h ∣ [] ⊢v v:A -> stack_at h B k ->
 stack_at h (TArr A B) (argument v::k)
| value_type_stack A B k : stack_at h (vinst B A) k -> stack_at h (TAllV B) (value_type A::k)
| computation_type_stack B C k : stack_at h (cinst B C) k -> stack_at h (TAllC B) (comp_type C::k).
Definition agrees w k l p q := forall o,
 reached (left_heap w) (apply_stack k p) o <-> reached (right_heap w) (apply_stack l q) o.
Definition dual (R:family) w k l := forall u,future w u -> forall p q,R u p q -> agrees u k l p q.
Definition observably_closed Q Q' (R:family) := forall w p q,
 (forall k l,stack_at (left_heap w) Q k -> stack_at (right_heap w) Q' l ->
 dual R w k l -> agrees w k l p q) -> R w p q.
Theorem typed_stacks_bind Q Q' R : observably_closed Q Q' R -> binds R.
Proof.
 intros C w A B r p q x y L K E;apply C;intros k l Tk Tl D o.
 rewrite (head_prefix _ _ _ _ (stack_steps k _ _ _ _ L) o),
         (head_prefix _ _ _ _ (stack_steps l _ _ _ _ K) o).
 exact (D (push w A B r) (grow w w A B r (now w)) x y E o).
Qed.
End pairs.
Print Assumptions wrapped_church_private.
Print Assumptions typed_stacks_bind.
