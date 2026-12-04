(* Executing a head prefix before or after a test which creates private
   keys gives the same observations. The proof exchanges the finite blocks
   of names allocated by the prefix and by the test. *)
From Stdlib Require Import List Lia PeanoNat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import Testing Staging.
From Revive.FreshParam.Codex.Logic.Pull Require Import Machine Traces.
Import ListNotations.

Fixpoint fresh_count k := match k with
| [] => 0 | fresh_instance _ :: l => S (fresh_count l) | _ :: l => fresh_count l end.
Lemma prepare_count k L : length (fst (prepare L k)) = length L + fresh_count k.
Proof.
  induction k as [|e k IH]; [cbn;lia|]. simpl. destruct (prepare L k) as [J t]; simpl in IH.
  destruct e; simpl; rewrite ?length_app; cbn; lia.
Qed.
Lemma prepare_transport k L K f : supported_stack L k -> fixes L f ->
  (forall i, i<fresh_count k -> f (length L+i)=length K+i) ->
  map (rename_frame f) (snd (prepare L k))=snd (prepare K k).
Proof.
  induction k as [|e k IH]; intros E F G; [reflexivity|].
  inversion E as [|? ? He Hk];subst. simpl. pose proof (prepare_count k L) as CL.
  pose proof (prepare_count k K) as CK. destruct (prepare L k) as [J u] eqn:P, (prepare K k) as [J' v] eqn:Q.
  simpl in *. specialize (IH Hk F). destruct e; cbn [fresh_count] in G; simpl in *.
  - f_equal; [f_equal;apply He,F|eauto].
  - f_equal;eauto.
  - f_equal;eauto.
  - f_equal. f_equal; [f_equal;f_equal;rewrite CL,CK;apply G;lia|]. apply IH. intros; apply G;lia.
Qed.

Definition insert_at a d i := if i <? a then i else i+d.
Definition exchange a d b i :=
  if i <? a then i else if i <? a+d then i+b else if i <? a+d+b then i-d else i.
Ltac split_tests :=
 repeat match goal with
 | [ |- context [Nat.ltb ?i ?j] ] =>
    let E:=fresh "cut" in destruct (i <? j) eqn:E;[apply Nat.ltb_lt in E|apply Nat.ltb_ge in E]
 | [ H : context [Nat.ltb ?i ?j] |- _ ] =>
    let E:=fresh "cut" in destruct (i <? j) eqn:E;[apply Nat.ltb_lt in E|apply Nat.ltb_ge in E]
 end.
Lemma insert_ok a d : injective (insert_at a d).
Proof. intros i j H; unfold insert_at in H; split_tests;lia. Qed.
Lemma exchange_ok a d b : injective (exchange a d b).
Proof. intros i j H; unfold exchange in H; split_tests;lia. Qed.

Lemma prefix_grows L m K n : steps L m K n -> length L <= length K.
Proof.
 intro H. induction H;[lia|]. transitivity (length Σ'); [clear IHsteps H0; induction H; rewrite ?length_app;cbn;lia|assumption].
Qed.
Theorem fresh_test_prefix k L m K n : supported_stack L k ->
  supported_c L m -> supported_c K n -> steps L m K n ->
  observe L K (execute k m) (execute k n).
Proof.
 intros Hk Hm Hn P. pose proof (prefix_grows _ _ _ _ P) as G.
 set (a:=length L); set (b:=length K-a); set (d:=fresh_count k).
 set (f:=insert_at a d); set (g:=exchange a d b).
 pose proof (prepare_count k L) as LJ. pose proof (prepare_count k K) as KJ.
 pose proof (prepare_transport k L K g Hk) as Trans.
 destruct (prepare L k) as [J u] eqn:A. destruct (prepare K k) as [J' v] eqn:B.
 simpl in LJ,KJ,Trans. fold a d in LJ,KJ. fold a d in Trans.
 destruct (staging _ _ _ _ A) as (Su & _ & Pre).
 destruct (staging _ _ _ _ B) as (_ & _ & Post).
 assert (fFix:fixes L f).
 { intros i Hi. unfold f,insert_at. fold a in Hi. split_tests;lia. }
 assert (gFix:fixes L g).
 { intros i Hi. unfold g,exchange. fold a in Hi. split_tests;lia. }
 assert (Klen:length K=a+b) by (unfold a,b;lia).
 specialize (Trans gFix ltac:(intros i Hi; unfold g,exchange;split_tests;lia)).
 assert (FI:injective f) by apply insert_ok.
 assert (Fir:Replay.future f L J).
 { intro i. fold a. unfold f,insert_at. split_tests;lia. }
 destruct (replay_steps f _ _ _ _ P FI J Fir) as (J1 & S & Fin).
 assert (last:length J1 = length K + d).
 { pose proof (current_name _ _ _ Fin) as Q. unfold f,insert_at in Q. split_tests;lia. }
 assert (endpoints:atomsC g (atomsC f n)=n).
 { rewrite (proj2 (atoms_compose _ _)). apply Hn. intros i Hi. unfold g,f,exchange,insert_at. split_tests;lia. }
 eapply obs_trans; [exact (observe_prefix _ _ _ _ (Pre m))|].
 rewrite <- (Hm f fFix) at 1. eapply obs_trans; [exact (observe_prefix _ _ _ _ (strict_steps u _ _ _ _ Su S))|].
 eapply obs_trans; [|apply obs_sym,observe_prefix,Post].
 eapply obs_trans; [apply (replay_observations g J1 J'); [apply exchange_ok|]|].
 - intro i. unfold g,exchange. split_tests;lia.
 - rewrite (rename_spine _ _ _ Su),Trans,endpoints. apply obs_refl.
Qed.
Print Assumptions fresh_test_prefix.
