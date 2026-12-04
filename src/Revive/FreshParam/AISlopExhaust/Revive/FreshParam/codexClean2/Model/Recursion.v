From Stdlib Require Import List.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastFix.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Families.
From Revive.FreshParam.codexClean2.Model Require Import NativeEffects Orthogonality.
Import ListNotations.

Lemma cost_terminal L m c o :
  (forall K p, ~ step L m K p) ->
  at_cost L m c o <-> c=0 /\ m=observation o.
Proof.
 intros Z;split.
 - intros [K H]. inversion H;subst;[split;reflexivity|exfalso;eapply Z;eassumption].
 - intros [-> ->];exists L;constructor.
Qed.
Lemma halt_agrees k L J b : compare k L (Halt b) J (Halt b).
Proof.
 intros c _ o;rewrite (cost_terminal L (Halt b) c o), (cost_terminal J (Halt b) c o); [reflexivity|intros ? ? E;inversion E|intros ? ? E;inversion E].
Qed.
Lemma error_in_stack L s c o : Forall strict s ->
 at_cost L (execute s Err) c o <-> at_cost L Err c o.
Proof.
 intro S;induction S as [|a s A S IH];[reflexivity|].
 cbn; rewrite <-IH at 1. apply after_silent.
 - apply strict_step;[exact S|]. destruct a;[apply S_ErrApp|apply S_ErrAppV|apply S_ErrAppC|contradiction].
 - rewrite strict_cost by exact S;destruct a;reflexivity.
Qed.

Lemma bottom_no_answer L s B c o : Forall strict s -> ~at_cost L (execute s (loop B)) c o.
Proof.
 intros S [K H]. pose proof (forget_cost _ _ _ _ _ H) as Run.
 pose proof (strict_step _ S _ _ _ _ (S_Fix L B (Force (var_vl 0)))) as Unfold.
 pose proof (strict_step _ S _ _ _ _ (S_Force L (loop B))) as Force.
 destruct (closed_cycle _ _ _ Unfold Force _ _ _ _ Run eq_refl (or_introl eq_refl)) as [Eq|Eq].
 - rewrite <-Eq in Unfold at 1;destruct o;inversion Unfold.
 - rewrite <-Eq in Force at 1;destruct o;inversion Force.
Qed.

Lemma errors_agree k L J s t : Forall strict s -> Forall strict t ->
 compare k L (execute s Err) J (execute t Err).
Proof.
 intros S T c _ o.
 rewrite (error_in_stack _ _ _ _ S),(error_in_stack _ _ _ _ T).
 rewrite (cost_terminal L Err c o), (cost_terminal J Err c o); [reflexivity|intros ? ? E;inversion E|intros ? ? E;inversion E].
Qed.
Lemma errors_related {I J:Set} (R:@family cm I) n (f:J->I) w :
 Orthogonality.closed R -> R n J f w (fun _=>Err).
Proof. intros CR;apply CR;intros K g k u F i j s t S T _;apply errors_agree;assumption. Qed.
Lemma bottom_related {I J:Set} (R:@family cm I) n (f:J->I) w (Bs:J->cty) :
 Orthogonality.closed R -> R n J f w (fun i=>loop (Bs i)).
Proof.
 intros CR;apply CR;intros K g k u F i j s t S T _ c _ o.
 split;intro H;exfalso;[eapply bottom_no_answer;[exact S|exact H]|eapply bottom_no_answer;[exact T|exact H]].
Qed.

Theorem fix_related {I J:Set} (R:@family cm I) n (f:J->I) w (Bs:J->cty) (ms:J->cm) :
 Families.admissible R -> Orthogonality.closed R ->
 (forall xs,R n J f w xs -> R n J f w (fun i=>vsubst1 (ms i)(VThunk (xs i)))) ->
 R n J f w (fun i=>Fix (Bs i) (ms i)).
Proof.
 intros AR CR Body.
 assert (A:forall d,R n J f w (fun i=>approximate d (Bs i) (ms i))).
 { induction d as [|d IH];[exact (bottom_related R n f w Bs CR)|].
   apply (pure_expansion R n f w _ _ AR CR
     (fun L i=>S_Force L (vsubst1 (ms i)(VThunk(approximate d (Bs i)(ms i))))) (fun i=>eq_refl)).
   apply Body,IH. }
 apply CR;intros K g k u F i j s t S T Test c Bound o.
 unfold Runs.compose.
 rewrite (fix_at_cost _ _ _ _ _ _ (strict_compatible _ S)),
   (fix_at_cost _ _ _ _ _ _ (strict_compatible _ T)).
 split;intros [d H];exists d.
 all:pose proof (related_future _ _ _ _ R _ _ _ _ _ _ _ AR (A d) F) as P;
     pose proof (Test k u (access_here _ _) _ P c Bound o) as E;apply E;exact H.
Qed.
Print Assumptions fix_related.
