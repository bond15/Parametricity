(* Measuring the search only on the observed side restores ordinary ground
   equations in the limit. At every positive finite budget the resulting
   symmetric approximation fails transitivity, even on typed programs. *)
From Stdlib Require Import List PeanoNat Lia.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import FiniteDepth.
Import ListNotations.

Definition simulation n L m K p :=forall c o,c<n->at_cost L m c o->reaches K p o.
Definition approximate n L m K p :=simulation n L m K p /\ simulation n K p L m.
Theorem all_budgets L m K p:
 (forall n,approximate n L m K p)<->Testing.observe L K m p.
Proof.
 split.
 - intros A o;split;intros [s E];destruct (measure _ _ _ _ E) as [c C].
   + apply (proj1 (A (S c)) c o ltac:(lia));exists s;exact C.
   + apply (proj2 (A (S c)) c o ltac:(lia));exists s;exact C.
 - intros O n;split;intros c o _ [s C];[apply (proj1 (O o))|apply (proj2 (O o))];
   exists s;apply (forget_cost _ _ c),C.
Qed.

Definition delayed n b:=inspect n (packet n b).
Lemma cost_lower n b s c o :at_cost s (delayed n b) c o -> S n<=c.
Proof.
 revert s c;induction n as [|n IH];intros s c C.
 - apply (cost_after_step _ _ _ _ (S_Match s 0 (bit b) (Halt (var_vl 0)) Err)) in C.
   destruct C as [d [-> _]];cbn;lia.
 - apply (cost_after_step _ _ _ _ (S_Match s 1 (packet n b) (inspect n (var_vl 0)) Err)) in C.
   destruct C as [d [-> H]];unfold vsubst1 in H;rewrite inspect_subst in H.
   specialize (IH s d H);cbn;lia.
Qed.
Lemma slow_pair n s :approximate (S n) s (delayed n true) s (delayed n false).
Proof. split;intros c o N H;apply cost_lower in H;lia. Qed.
Lemma quick_slow_any n k s b :approximate n s (Halt(bit b)) s (delayed k b).
Proof. apply (proj2(all_budgets _ _ _ _) (Testing.obs_sym _ _ _ _ (Staging.observe_prefix _ _ _ _ (inspect_packet k b s))) n). Qed.

Lemma fast_true_against_false n s :~approximate (S n) s (Halt VTru) s (delayed n false).
Proof.
 intros [F _];specialize (F 0 yes ltac:(lia) (ex_intro _ s (path_done _ _))).
 destruct F as [s' F];pose proof (steps_halt_det _ _ _ _ (inspect_packet n false s) _ _ F) as Eq;discriminate.
Qed.

Theorem finite_failure n:
 let s:=[TBool;TOSum] in
 exists x y z,
 FPL ∣ s ∣ [] ⊢c x:TObs /\ FPL ∣ s ∣ [] ⊢c y:TObs /\ FPL ∣ s ∣ [] ⊢c z:TObs /\
 approximate (S n) s x s y /\ approximate (S n) s y s z /\ ~approximate (S n) s x s z.
Proof.
 cbv zeta;exists (Halt VTru),(delayed n true),(delayed n false).
 split;[apply T_Halt,T_True|];split;[apply inspect_typed,packet_typed|];split;[apply inspect_typed,packet_typed|].
 split;[apply (quick_slow_any (S n) n _ true)|];split;[apply slow_pair|apply fast_true_against_false].
Qed.

(* Any transitive finite comparison that validates heap-independent native reduction
   and identifies computations with no affordable observation must equate
   immediately discernible Booleans. *)
Theorem finite_transitive_collapse n (R:cm->cm->Prop) :
 (forall x y z,R x y->R y z->R x z) ->
 (forall x y,FPL ∣ [TBool;TOSum] ∣ [] ⊢c x:TObs -> FPL ∣ [TBool;TOSum] ∣ [] ⊢c y:TObs ->
         (forall h,steps h x h y) -> R x y /\ R y x) ->
 (forall x y,FPL ∣ [TBool;TOSum] ∣ [] ⊢c x:TObs -> FPL ∣ [TBool;TOSum] ∣ [] ⊢c y:TObs ->
     (forall c o,c<S n-> ~at_cost [TBool;TOSum] x c o /\ ~at_cost [TBool;TOSum] y c o)->R x y) ->
 R (Halt VTru)(Halt VFls).
Proof.
 intros Trans Reduces Budget;eapply Trans with (y:=delayed n true).
 - apply (proj2 (Reduces _ _ (inspect_typed n [] _ (packet_typed n true [])) (T_Halt _ _ _ _ (T_True _ _ _)) (inspect_packet n true))).
 - eapply Trans with (y:=delayed n false).
   + apply Budget;try apply inspect_typed,packet_typed;intros c o C;split;intro F;apply cost_lower in F;lia.
   + apply (proj1 (Reduces _ _ (inspect_typed n [] _ (packet_typed n false [])) (T_Halt _ _ _ _ (T_False _ _ _)) (inspect_packet n false))).
Qed.
Print Assumptions finite_failure.
Print Assumptions finite_transitive_collapse.
