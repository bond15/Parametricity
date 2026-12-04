(* A finite dialogue ends by running a computation at a particular stack.
   Its internal nodes only inspect public events. This form describes all
   outcomes of a method, including refusal of a tape with the wrong head. *)
From Stdlib Require Import List PeanoNat.
From Revive.FreshParam.codexClean2.Interaction Require Export Machine.
Import ListNotations.

Inductive dialogue :=
| resume (stack : list uv) (body : uc)
| assert_mark (n : nat) (next : dialogue)
| read (next : nat -> dialogue)
| decide (left right : dialogue).

Fixpoint run (d : dialogue) (s : tape) (o : uc) : Prop :=
  match d with
  | resume k m => observes s (plug k m) o
  | assert_mark n k =>
      match s with mark i :: t => n = i /\ run k t o | _ => False end
  | read k =>
      match s with supply i :: t => run (k i) t o | _ => False end
  | decide l r =>
      match s with answer b :: t => run (if b then r else l) t o | _ => False end
  end.

Definition implements k m d := forall s o, observes s (plug k m) o <-> run d s o.

Lemma leaf k m : implements k m (resume k m).
Proof. intros s o; reflexivity. Qed.

Lemma emits k n m d : implements k m d -> implements k (emit n m) (assert_mark n d).
Proof.
  intros H s o; rewrite emit_iff. destruct s as [|[id|id|b] t]; cbn.
  - split; [intros [? [E _]]; discriminate|contradiction].
  - split; [intros [t' [E R]]; injection E as -> ->; split; [reflexivity|apply H, R]|].
    intros [-> R]. exists t; split; [reflexivity|apply H, R].
  - split; [intros [? [E _]]; discriminate|contradiction].
  - split; [intros [? [E _]]; discriminate|contradiction].
Qed.

Lemma supplies k f d : (forall i, implements k (call f (label i)) (d i)) ->
   implements k (supply_label f) (read d).
Proof.
  intros H s o. rewrite supply_iff. destruct s as [|[j|j|b] t]; cbn.
  all: try solve [split; [intros (? & ? & E & _); discriminate|contradiction]].
  split; [intros (i & t' & E & R); injection E as -> ->; apply H, R|].
  intros R; exists j, t; split; [reflexivity|apply H, R].
Qed.

Lemma decides k m n l r : implements k m l -> implements k n r ->
  implements k (branch m n) (decide l r).
Proof.
  intros L R s o. rewrite branch_iff. destruct s as [|[j|j|b] t]; cbn.
  all: try solve [split; [intros (? & ? & E & _); discriminate|contradiction]].
  split; [intros (b' & t' & E & H); injection E as -> ->; destruct b'; [apply R|apply L]; assumption|].
  intros H. exists b, t; split; [reflexivity|]. destruct b; [apply R|apply L]; assumption.
Qed.

Lemma expands k m n d : m ⤳ n -> implements k n d -> implements k m d.
Proof. intros step H s o. rewrite (pure_step _ _ (plug_step k _ _ step)); apply H. Qed.

Lemma calls k f d : implements k (call f (escape k)) d -> implements k (capture f) d.
Proof. intros H s o; rewrite capture_law; apply H. Qed.

Lemma jumps k h m d : implements h m d -> implements k (call (escape h) (UThunk m)) d.
Proof. intros H s o; rewrite escape_law; apply H. Qed.

Lemma refines k m h n d : (forall s o, observes s (plug k m) o <-> observes s (plug h n) o) ->
  implements h n d -> implements k m d.
Proof. intros E H s o; rewrite E; apply H. Qed.
