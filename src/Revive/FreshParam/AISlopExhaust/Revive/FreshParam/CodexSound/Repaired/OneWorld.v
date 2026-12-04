(* Two necessary instances of ordinary single-context identity extension.
   The payload relation is the total relation on Bool. K is entirely free,
   and may vary with the world. The comparison at Obs needs only one
   direction of preservation of Boolean halts. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv OblTests.
Import ListNotations.

Definition key := TCase TBool.
Definition x := var_vty 0.
Definition bit (b : bool) := if b then VTru else VFls.
Definition lookup_key (h : list vty) (i : nat) := nth_error h i = Some TBool.
Definition may_halt h m b := exists last, steps h m last (Halt (bit b)).
Definition preserves_halts h m n := forall b, may_halt h m b -> may_halt h n b.

(* ΛX. λc:Case X. λv:X. open_a (inj_c v) {b.halt b | halt false}. *)
Definition reader a :=
  TLamV (Lam (TCase x) (Lam x
    (RecOSum (VName a) (VInj (var_vl 1) (var_vl 0))
      (Halt (var_vl 0)) (Halt VFls)))).
Definition read_at a i b := App (App (TAppV (reader a) TBool) (VName i)) (bit b).

(* ΛX. λf:U(Case X→Obs). new_X c. (force f)c. *)
Definition client A := TU (TArr (TCase A) TObs).
Definition supplier :=
  TLamV (Lam (client x) (New x (App (Force (var_vl 1)) (var_vl 0)))).
Definition supply f := App (TAppV supplier TBool) f.
Definition always b := VThunk (Lam key (Halt (bit b))).
Definition invoke f i := App (Force f) (VName i).

Lemma reader_type h a : lookup_key h a ->
  FPL ∣ h ∣ [] ⊢c reader a : TAllV (TArr (TCase x) (TArr x TObs)).
Proof.
  intro A. apply T_TLamV, T_Lam; [exact I|]. apply T_Lam; [exact I|].
  eapply T_RecOSum with (A:=TBool).
  - reflexivity.
  - apply T_Name; [reflexivity|]. unfold shiftV. rewrite nth_error_map, A. reflexivity.
  - eapply T_Inj with (A:=x); [reflexivity|apply T_Var|apply T_Var]; reflexivity.
  - apply T_Halt, T_Var; reflexivity.
  - apply T_Halt, T_False.
Qed.

Lemma supplier_type : FPL ∣ [] ∣ [] ⊢c supplier : TAllV (TArr (client x) TObs).
Proof.
  apply T_TLamV, T_Lam; [exact I|]. eapply T_New; [reflexivity|].
  eapply T_App with (A:=TCase x); [apply T_Force, T_Var|apply T_Var]; reflexivity.
Qed.
Lemma always_type b : FPL ∣ [] ∣ [] ⊢v always b : client TBool.
Proof. destruct b; repeat constructor. Qed.

Lemma read_own h i b : may_halt h (read_at i i b) b.
Proof. destruct b; eexists; unfold read_at, reader, bit; cbn; run. Qed.
Lemma supply_constant b : may_halt [] (supply (always b)) b.
Proof. destruct b; eexists; unfold supply, supplier, always, client, key, bit, x; cbn; run. Qed.
Lemma unique_answer h m b c : may_halt h m b -> may_halt h m c -> b = c.
Proof.
  intros [u P] [v Q]; pose proof (steps_halt_det _ _ _ _ P _ _ Q) as E.
  destruct b,c; cbn in E; congruence.
Qed.

Section Instances.
Context {W : Type} (heap : W -> list vty) (K : W -> nat -> nat -> Prop).
Variable observation : W -> cm -> cm -> Prop.
Variable closed_observation : cm -> cm -> Prop.
Hypothesis observation_adequate : forall w m n,
  observation w m n -> preserves_halts (heap w) m n.
Hypothesis closed_adequate : forall m n,
  closed_observation m n -> preserves_halts [] m n.

(* Both occurrences of the free variable a use the same assignment. *)
Definition reader_instance :=
  forall w a i j, lookup_key (heap w) a -> lookup_key (heap w) i ->
    lookup_key (heap w) j -> K w i j -> forall b c,
    observation w (read_at a i b) (read_at a j c).

Definition supplier_instance :=
  forall f g, FPL ∣ [] ∣ [] ⊢v f : client TBool -> FPL ∣ [] ∣ [] ⊢v g : client TBool ->
    (forall w i j, lookup_key (heap w) i -> lookup_key (heap w) j -> K w i j ->
      observation w (invoke f i) (invoke g j)) ->
    closed_observation (supply f) (supply g).

Lemma reader_excludes_every_pair : reader_instance ->
  forall w i j, lookup_key (heap w) i -> lookup_key (heap w) j -> ~K w i j.
Proof.
  intros D w i j I J Pair.
  pose proof (observation_adequate w _ _ (D w i i j I I J Pair true false)
                true (read_own (heap w) i true)) as T.
  pose proof (observation_adequate w _ _ (D w i i j I I J Pair false false)
                false (read_own (heap w) i false)) as F.
  discriminate (unique_answer _ _ _ _ T F).
Qed.

Theorem no_one_world_interpretation : reader_instance -> supplier_instance -> False.
Proof.
  intros D S.
  assert (continuations : forall w i j, lookup_key (heap w) i -> lookup_key (heap w) j ->
    K w i j -> observation w (invoke (always true) i) (invoke (always false) j)).
  { intros w i j I J Pair. contradiction (reader_excludes_every_pair D w i j I J Pair). }
  pose proof (closed_adequate _ _ (S _ _ (always_type true) (always_type false) continuations)
                true (supply_constant true)) as T.
  discriminate (unique_answer _ _ _ _ T (supply_constant false)).
Qed.
End Instances.
Print Assumptions no_one_world_interpretation.
