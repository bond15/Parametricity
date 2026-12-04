(* Admissibility for target computations, including the fresh applications
   in the proof translation. A test is an equality of two observations of
   the tuple, each through an independently chosen allocating stack. *)
From Stdlib Require Import List Lia PeanoNat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import Testing Staging SourceOperations.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codexv2.Research.Target Require Import FreshTests.
Import ListNotations.

Definition tuple (I:Type) := I -> cm.
Definition family (I:Type) := list vty -> tuple I -> Prop.
Definition extends (L K:list vty) := length L <= length K.
Definition agreement {I:Type} (i j:I) s t L (x:tuple I) :=
  observe L L (execute s (x i)) (execute t (x j)).
Definition separator {I} (R:family I) L i j s t :=
  forall K, extends L K -> forall x, R K x -> agreement i j s t K x.
Definition complete {I} (R:family I) L x := forall i j s t,
  supported_stack L s -> supported_stack L t -> separator R L i j s t ->
  agreement i j s t L x.
Definition admissible {I} (R:family I) at_world := forall L, extends at_world L ->
  forall x, complete R L x -> R L x.

Lemma complete_intro {I} (R:family I) L x : R L x -> complete R L x.
Proof. unfold complete,separator,extends; eauto. Qed.
Lemma complete_mono {I} (R S:family I) L :
  (forall K,extends L K -> forall x,R K x -> S K x) ->
  forall x,complete R L x -> complete S L x.
Proof. unfold complete,separator; eauto. Qed.
Lemma complete_admissible {I} (R:family I) w : admissible (complete R) w.
Proof.
  intros L wL x E i j s t Hs Ht V. apply E; [exact Hs|exact Ht|].
  intros K LK y H. apply H; try solve [eapply support_stack_grows;eassumption].
  intros J KJ z Rz. apply V;[unfold extends in *;lia|assumption].
Qed.
Lemma adm_respects {I} (R S:family I) w :
  (forall L,extends w L -> forall x,R L x <-> S L x) -> admissible R w -> admissible S w.
Proof.
  intros EQ C L wL x H. apply EQ;[exact wL|]. apply (C L wL).
  eapply complete_mono;[|exact H]. intros J LJ y Sy; apply EQ;[unfold extends in *;lia|exact Sy].
Qed.
Lemma adm_change {I J} (u:J -> I) (R:family J) w :
  admissible R w -> admissible (fun L (x:tuple I) => R L (fun j=>x (u j))) w.
Proof.
  intros C L wL x E. apply (C L wL). intros i j s t Hs Ht V.
  apply (E (u i) (u j));try assumption. intros K H y E'.
  apply (V K H (fun j=>y (u j)) E').
Qed.
Lemma adm_atom {I} (i j:I) k l w : supported_stack w k -> supported_stack w l ->
  admissible (agreement i j k l) w.
Proof.
  intros Hk Hl K wK x E. apply E;[eapply support_stack_grows;eassumption|eapply support_stack_grows;eassumption|].
  intros;unfold separator;auto.
Qed.
Lemma adm_intersection {I A} (P:A -> family I) w : (forall a,admissible (P a) w) ->
  admissible (fun L x=>forall a,P a L x) w.
Proof.
 intros H L wL x E a. apply (H a L wL x). revert E. apply complete_mono; auto.
Qed.
Lemma adm_guard {I} (P:list vty -> Prop) (R:family I) w :
  (forall L K, extends L K -> P L -> P K) -> (forall L, extends w L -> P L -> admissible R L) ->
  admissible (fun L x=> P L -> R L x) w.
Proof.
  intros pers HR L wL x E PL. apply (HR _ wL PL L);[unfold extends;lia|].
  revert E. apply complete_mono. intros K LK y E;apply E,pers with L;auto.
Qed.
Lemma execute_concat s t m : execute t (execute s m) = execute (s++t) m.
Proof. revert m; induction s; simpl;auto. Qed.
Lemma adm_pull {I} (p:I -> stack) (R:family I) w : (forall i,supported_stack w (p i)) ->
  admissible R w -> admissible (fun L x => R L (fun i=>execute (p i) (x i))) w.
Proof.
  intros P C L wL x E. apply (C L wL). intros i j s t Hs Ht V.
  unfold agreement; rewrite !execute_concat. apply E.
  - apply Forall_app;split;[eapply support_stack_grows; eauto|exact Hs].
  - apply Forall_app;split;[eapply support_stack_grows; eauto|exact Ht].
  - intros K LK y H. specialize (V K LK (fun i=>execute (p i) (y i)) H).
    unfold agreement in *; now rewrite !execute_concat in V.
Qed.

(* Reverse execution of actual FPL prefixes can include arbitrary allocations
   and openings. Endpoints live in a common heap; supported terms may have
   different reduction lengths and different allocated terms. *)
Lemma adm_prefix {I} (R:family I) w L K (x y:tuple I) :
  admissible R w -> extends w L -> extends L K ->
  (forall i, supported_c L (x i)) -> (forall i, supported_c K (y i)) ->
  (forall i, steps L (x i) K (y i)) -> R K y -> R L x.
Proof.
 intros A wL LK X Y P H. apply (A L wL). intros i j s t Hs Ht V.
 unfold agreement. apply obs_trans with (K:=K) (N:=execute s (y i)).
 - apply fresh_test_prefix;auto.
 - apply obs_trans with (K:=K) (N:=execute t (y j));[apply V; assumption|].
   apply obs_sym,fresh_test_prefix;auto.
Qed.

Lemma compatible_execute k : compatible (execute k).
Proof.
  induction k as [|e k IH]; [intros b m n H;exact H|].
  intros b m n H. simpl. apply IH. destruct e; cbn; constructor; auto using ap_refl.
  - apply (proj1 (ap_refl _)).
  - constructor; [constructor;apply (proj2 (ap_ren _));exact H|constructor].
Qed.
Definition result_of (o:observed) :=
  match o with yes=>boolean true | no=>boolean false | Replay.error=>Approximants.error end.
Lemma result_iff L m o : reaches L m o <-> reached L m (result_of o).
Proof. destruct o; reflexivity. Qed.
Lemma adm_limits {I} (R:family I) w L (xs:nat -> tuple I) x :
  admissible R w -> extends w L -> (forall i, limit L (fun n=>xs n i) (x i)) ->
  (forall n,R L (xs n)) -> R L x.
Proof.
  intros C wL Lim H. apply (C L wL). intros i j s t Hs Ht V o.
  rewrite !result_iff, (Lim i _ (compatible_execute s) _),(Lim j _ (compatible_execute t) _).
  split;intros [n E];exists n;apply result_iff,(V L ltac:(unfold extends;lia) (xs n) (H n) o),result_iff,E.
Qed.
Lemma bottom_in_test L k B o : ~reaches L (execute k (loop B)) o.
Proof.
  destruct (prepare L k) as [K t] eqn:P. destruct (staging _ _ _ _ P) as [St [_ S]].
  intro H. destruct (proj1 (observe_prefix _ _ _ _ (S (loop B)) o) H) as [J E].
  destruct (CastDepth.measure _ _ _ _ E) as (c&D).
  eapply loop_stuck;[exact St|exists J;exact D].
Qed.
Theorem adm_bottom {I} (R:family I) w L (B:I->cty) :
  admissible R w -> extends w L -> R L (fun i=>loop (B i)).
Proof.
  intros C wL. apply (C L wL). intros i j s t _ _ _ o. split; intros H; exfalso;
  eapply bottom_in_test; exact H.
Qed.
Theorem adm_fix {I} (R:family I) w L (B:I->cty) (M:I->cm) :
  admissible R w -> extends w L ->
  (forall x,R L x -> R L (fun i=>vsubst1 (M i) (VThunk (x i)))) ->
  R L (fun i=>Fix (B i) (M i)).
Proof.
  intros C E step. apply (adm_limits R w L (fun n i=>approximate n (B i) (M i))); auto using finite_fix.
  induction n;[exact (adm_bottom R w L B C E)|].
  pose proof (step _ IHn) as H. apply (C L E). intros i j s t Hs Ht V o.
  cbn [approximate]. rewrite (tested_expand L _ _ (fun J=>St_step _ _ _ _ _ _ (S_Force J _) (St_refl _ _)) s Hs o),
    (tested_expand L _ _ (fun J=>St_step _ _ _ _ _ _ (S_Force J _) (St_refl _ _)) t Ht o).
  exact (V L (Nat.le_refl _) _ H o).
Qed.

Theorem adm_pointed {I} (R:family I) w L : admissible R w -> extends w L -> R L (fun _=>Err).
Proof.
  intros C wL. apply (C L wL). intros i j s t Hs Ht V o. unfold agreement.
  destruct (prepare L s) as [J u] eqn:U, (prepare L t) as [K v] eqn:K'.
  destruct (staging _ _ _ _ U) as [Su [_ Pu]],(staging _ _ _ _ K') as [Sv [_ Pv]].
  rewrite (observe_prefix _ _ _ _ (Pu Err) o),(observe_prefix _ _ _ _ (Pv Err) o).
  rewrite (observe_prefix _ _ _ _ (CastDepth.forget_cost _ _ _ _ _ (err_stack u Su J)) o),(observe_prefix _ _ _ _ (CastDepth.forget_cost _ _ _ _ _ (err_stack v Sv K)) o).
  destruct o; split; intros [X T];try (inversion T;[|inversion H];fail).
  all: try solve [eexists;constructor].
  all: inversion T;subst;match goal with [H:step _ Err _ _ |- _]=>inversion H end.
Qed.

Print Assumptions adm_prefix.
Print Assumptions adm_pull.
Print Assumptions adm_fix.
Print Assumptions adm_pointed.
