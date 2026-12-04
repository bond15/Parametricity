(* Abstract check of the counterexample in A-stepindexed.md, section 1.

   A first-order behaviour  g : bool -> beh  records, for each argument, whether the
   call diverges (None) or halts with a boolean after n steps (Some (n, b)).
   Sle is the order  x <= y  on booleans (false <= true): {(tt,tt), (ff,tt), (ff,ff)}.

   L1   : the extensional (Tarskian) relation at U(X -> Obs) with X |-> S.
   V1 j : the one-directional step-indexed relation at level j (R1-style):
          left halts within j steps  ==>  right halts with the same answer.
   L2, V2 j : the same at U(U(X -> Obs) -> Obs), where second-order values are
          maps on behaviours. h calls its argument at tt, h' calls its argument at ff
          (one administrative step each).

   Result: (h, h') is in L2, but for every j >= 1 it is not in V2 j. *)

From Stdlib Require Import Bool Lia PeanoNat.

Definition beh := option (nat * bool).

(* same observable outcome, ignoring step counts *)
Definition sameo (o o' : beh) : Prop :=
  match o, o' with
  | None, None => True
  | Some (_, b), Some (_, b') => b = b'
  | _, _ => False
  end.

(* left halts within j steps ==> right halts with the same answer *)
Definition obs (j : nat) (o o' : beh) : Prop :=
  forall n b, o = Some (n, b) -> n <= j -> exists m, o' = Some (m, b).

Definition Sle (x y : bool) : Prop := implb x y = true.

Definition L1 (g g' : bool -> beh) : Prop := forall x y, Sle x y -> sameo (g x) (g' y).
Definition V1 (j : nat) (g g' : bool -> beh) : Prop :=
  forall i, i <= j -> forall x y, Sle x y -> obs i (g x) (g' y).

Definition step (o : beh) : beh := match o with None => None | Some (n, b) => Some (S n, b) end.

Definition h  (g : bool -> beh) : beh := step (g true).
Definition h' (g : bool -> beh) : beh := step (g false).

Definition L2 (k k' : (bool -> beh) -> beh) : Prop :=
  forall g g', L1 g g' -> sameo (k g) (k' g').
Definition V2 (j : nat) (k k' : (bool -> beh) -> beh) : Prop :=
  forall i, i <= j -> forall g g', V1 i g g' -> obs i (k g) (k' g').

Lemma sameo_trans o1 o2 o3 : sameo o1 o2 -> sameo o2 o3 -> sameo o1 o3.
Proof. destruct o1 as [[]|], o2 as [[]|], o3 as [[]|]; cbn; congruence || tauto. Qed.
Lemma sameo_sym o1 o2 : sameo o1 o2 -> sameo o2 o1.
Proof. destruct o1 as [[]|], o2 as [[]|]; cbn; congruence || tauto. Qed.
Lemma sameo_step o o' : sameo o o' -> sameo (step o) (step o').
Proof. destruct o as [[]|], o' as [[]|]; cbn; tauto. Qed.

(* h and h' are extensionally related: L1-related arguments are constant across the zigzag
   tt ~ tt' , ff ~ tt' , ff ~ ff' *)
Theorem h_L2 : L2 h h'.
Proof.
  intros g g' Hg. unfold h, h'. apply sameo_step.
  assert (H1 : sameo (g true) (g' true)) by (apply Hg; reflexivity).
  assert (H2 : sameo (g false) (g' true)) by (apply Hg; reflexivity).
  assert (H3 : sameo (g false) (g' false)) by (apply Hg; reflexivity).
  eapply sameo_trans; [exact H1 |].
  eapply sameo_trans; [apply sameo_sym, H2 | exact H3].
Qed.

(* the witness: g diverges at ff; g' answers ff at ff *)
Definition g  (x : bool) : beh := if x then Some (0, true) else None.
Definition g' (y : bool) : beh := if y then Some (0, true) else Some (0, false).

Lemma g_V1 j : V1 j g g'.
Proof.
  intros i _ x y Hxy n b E _. destruct x, y; cbn in *; try discriminate.
  - injection E as <- <-. exists 0. reflexivity.
Qed.

Theorem h_not_V2 j : 1 <= j -> ~ V2 j h h'.
Proof.
  intros Hj H. destruct (H j (le_n j) g g' (g_V1 j) 1 true eq_refl Hj) as [m E].
  cbn in E. discriminate.
Qed.

(* the R1 function clause at the next order up therefore cannot be fed (h, h'):
   R1's limit is strictly smaller than the extensional relation at this type. *)
Corollary L2_not_in_Vinf : L2 h h' /\ ~ (forall j, V2 j h h').
Proof. split; [apply h_L2 | intros H; exact (h_not_V2 1 (le_n 1) (H 1))]. Qed.

(* the symmetric (two-directional) variant: slow witnesses of delay N > j *)
Definition gs  (N : nat) (x : bool) : beh := if x then Some (0, true) else Some (N, true).
Definition gs' (N : nat) (y : bool) : beh := if y then Some (0, true) else Some (N, false).

Definition V1sym (j : nat) (a a' : bool -> beh) : Prop :=
  V1 j a a' /\ forall i, i <= j -> forall x y, Sle x y -> obs i (a' y) (a x).
Definition V2sym (j : nat) (k k' : (bool -> beh) -> beh) : Prop :=
  forall i, i <= j -> forall a a', V1sym i a a' -> obs i (k a) (k' a').

Lemma gs_V1sym j N : j < N -> V1sym j (gs N) (gs' N).
Proof.
  intros HN. split.
  - intros i Hi x y Hxy n b E Hn. destruct x, y; cbn in *; try discriminate.
    + injection E as <- <-. exists 0. reflexivity.
    + injection E as <- <-. lia.
    + injection E as <- <-. lia.
  - intros i Hi x y Hxy n b E Hn. destruct x, y; cbn in *; try discriminate.
    + injection E as <- <-. exists 0. reflexivity.
    + injection E as <- <-. exists N. reflexivity.
    + injection E as <- <-. lia.
Qed.

Theorem h_not_V2sym j : 1 <= j -> ~ V2sym j h h'.
Proof.
  intros Hj H.
  destruct (H j (le_n j) (gs (S j)) (gs' (S j)) (gs_V1sym j (S j) ltac:(lia))
             1 true eq_refl Hj) as [m E].
  cbn in E. discriminate.
Qed.
