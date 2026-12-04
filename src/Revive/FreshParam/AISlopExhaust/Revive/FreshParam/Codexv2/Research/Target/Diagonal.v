(* Native test of the diagonal rule used by a binary domain interpretation. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Operational Require Import Approximants FreshStacks.
From Revive.FreshParam.Codexv2.Research.Target Require Import CoordinateStacks.
Import ListNotations.

Definition two_applications : computation_family := fun s m n => forall o,
  reached s (App m VTru) o <-> reached s (App n VFls) o.
Lemma applications_stack_closed : stack_closed two_applications.
Proof. intros s m n E. exact (E [argument VTru] [argument VFls] (fun t _ x y H=>H)). Qed.

Definition constant := Lam TBool (Halt VTru).
Definition identity := Lam TBool (Halt (var_vl 0)).
Definition diagonal : computation_family := fun s m _ => two_applications s m m.
Lemma includes_constant s n : diagonal s constant n.
Proof.
  intro o. unfold constant. rewrite (head_prefix _ _ _ _ (St_step _ _ _ _ _ _ (S_Beta s TBool (Halt VTru) VTru) (St_refl _ _)) o).
  apply iff_sym. apply head_prefix. econstructor; [apply S_Beta|constructor].
Qed.
Lemma excludes_identity : ~ diagonal [] identity Err.
Proof.
  intro D. assert (reached [] (App identity VTru) (boolean true)) as T by
    (exists []; econstructor; [apply S_Beta|constructor]).
  destruct (proj1 (D (boolean true)) T) as (t&E).
  assert (S : step [] (App identity VFls) [] (Halt VFls)) by apply S_Beta.
  destruct (proj1 (head_prefix _ _ _ _ (St_step _ _ _ _ _ _ S (St_refl _ _)) (boolean true)) (ex_intro _ t E)) as (u&F).
  destruct (to_path _ _ _ _ F) as (k&K).
  discriminate (terminal_path_eq _ _ (Halt VFls) _ _ ltac:(constructor) K).
Qed.

Lemma error_stack s k : steps s (apply_stack k Err) s Err.
Proof.
  induction k as [|e k IH]; [constructor|]. simpl.
  eapply St_step; [apply stack_step; destruct e; constructor|exact IH].
Qed.
Lemma stack_not_terminal k B :
  (forall o, apply_stack k (loop B) <> final o) /\
  (forall o, apply_stack k (Force (VThunk (loop B))) <> final o).
Proof.
  assert (H: forall k m, (forall o, m <> final o) -> forall o, apply_stack k m <> final o).
  { intros l; induction l as [|e l IH]; simpl; intros m I; [exact I|].
    apply IH. destruct e, o as [[|]|]; discriminate. }
  split; apply H; destruct o as [[|]|]; discriminate.
Qed.
Lemma loop_stack s k B : ~reached s (apply_stack k (loop B)) error.
Proof.
  intros (h&E). set (p := apply_stack k (loop B)).
  set (q:=apply_stack k (Force (VThunk (loop B)))).
  assert (P:step s p s q) by (apply stack_step; exact (S_Fix s B (Force (var_vl 0)))).
  assert (Q:step s q s p) by (apply stack_step; constructor).
  destruct (closed_cycle _ _ _ P Q _ _ _ _ E eq_refl (or_introl eq_refl)) as [e|e];
    apply eq_sym in e; [exact (proj1 (stack_not_terminal k B) error e)|exact (proj2 (stack_not_terminal k B) error e)].
Qed.

Theorem fixed_sides_lose_diagonal : ~stack_closed diagonal.
Proof.
  intros C. apply excludes_identity. apply C. intros k l V. exfalso.
  pose proof (V [] (future_refl _) _ Err (includes_constant [] Err) error) as E.
  pose proof (V [] (future_refl _) _ (loop TObs) (includes_constant [] (loop TObs)) error) as F.
  apply (loop_stack [] l TObs),F,E. exists []; apply error_stack.
Qed.
Definition selected (x y:cm) (i:bool) := if i then x else y.
Theorem movable_sides_recover_diagonal : CoordinateStacks.closed
  (fun s (v:configuration bool) => diagonal s (v true) (v false)).
Proof.
  exact (closed_test true true [argument VTru] [argument VFls]).
Qed.
Print Assumptions fixed_sides_lose_diagonal.
Print Assumptions movable_sides_recover_diagonal.
