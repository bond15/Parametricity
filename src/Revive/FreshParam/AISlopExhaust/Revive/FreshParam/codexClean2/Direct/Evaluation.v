(* Direct preservation and reflection of all native finite observations. *)
From Stdlib Require Import List PeanoNat Lia Arith.Wf_nat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests Erase.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean2.Interaction Require Import Packets.
From Revive.FreshParam.codexClean2.Interaction Require Protocol.
From Revive.FreshParam.codexClean2.Target Require Import Encoding.
From Revive.FreshParam.codexClean2.Direct Require Import Dictionary.
Import ListNotations.

Local Notation val := (Encoding.value Dictionary.actual Dictionary.key).
Local Notation C := (Encoding.computation Dictionary.actual Dictionary.key).

Fixpoint next n m := match m with
  | App m _ | TAppV m _ | TAppC m _ => next n m
  | New _ _ => Some (allocate n)
  | RecOSum (VName j) (VInj (VName i) _) _ _ => Some (test i j)
  | _ => None
  end.
Definition prepend op s := match op with None => s | Some a => word a s end.

Inductive valid : nat -> tape -> Prop :=
  | end_at i : valid i []
  | fresh_at i s : valid (S i) s -> valid i (word (allocate i) s)
  | test_at i p q s : valid i s -> valid i (word (test p q) s).

Lemma alloc_checked i t k b o : valid i t ->
  (observes t (plug k (Encoding.fresh actual b)) o <->
   exists s, t=word (allocate i) s /\ observes s (plug k (usubst1 b (key i))) o).
Proof.
  intro T. inversion T; subst; rewrite (alloc k b _ o); cbn [run word].
  - split; [contradiction|intros (? & E & _);discriminate].
  - split; [intros [_ found];eexists;eauto|intros (? & E & found);injection E as <-;auto].
  - split; [intros [bad _];discriminate|intros (? & E & _);discriminate].
Qed.

Lemma cast_checked i t p q k x yes no o : valid i t ->
  (observes t (plug k (cast p q x yes no)) o <->
   exists s, t=word (test p q) s /\ observes s (plug k (if Nat.eqb p q then usubst1 yes x else no)) o).
Proof.
  intro T. inversion T; subst; rewrite cast_round; cbn [run word].
  - split; [contradiction|intros (? & E & _);discriminate].
  - split; [intros [bad _];discriminate|intros (? & E & _);discriminate].
  - split.
    + intros [_ [-> [-> found]]]. eexists; split; [reflexivity|]. destruct (Nat.eqb p0 q0); exact found.
    + intros (? & E & found). inversion E; subst. repeat split; destruct (Nat.eqb p q); exact found.
Qed.

Lemma forwards L m J n : step L m J n -> forall s, valid (length J) s ->
  valid (length L) (prepend (next (length L) m) s).
Proof.
  induction 1; cbn [next prepend]; auto using valid.
  rewrite length_app; cbn; rewrite Nat.add_1_r; intros; apply fresh_at; assumption.
Qed.

Lemma backwards L m J n : step L m J n -> forall t s,
  t=prepend (next (length L) m) s -> valid (length L) t -> valid (length J) s.
Proof.
  induction 1; cbn [next prepend]; subst; auto;
    intros ? tail -> good; inversion good; subst; auto.
  rewrite length_app; cbn; now rewrite Nat.add_1_r.
Qed.

Lemma congruent L m J n : step L m J n -> next (length L) m=None ->
  C m ⤳ C n \/ (C m = C n /\ ntappC n < ntappC m).
Proof.
  induction 1; cbn [next ntappC Encoding.value Encoding.computation Encoding.indexed_value Encoding.indexed_computation]; intro E;
    try discriminate; try solve [left;constructor].
  - left; rewrite (subst_one _ _ closed_actual closed_keys); constructor.
  - right;split;[symmetry;apply types_erase;auto using closed_actual,closed_keys|].
    unfold tsubstV; rewrite (proj2 ntapp_tsubst); lia.
  - right;split;[symmetry;apply types_erase;auto using closed_actual,closed_keys|].
    unfold tsubstC; rewrite (proj2 ntapp_tsubst); lia.
  - left; rewrite (subst_two _ _ closed_actual closed_keys);constructor.
  - left; rewrite (subst_one _ _ closed_actual closed_keys);constructor.
  - destruct (IHstep E) as [N|[-> N]];[left;apply US_App,N|right;split;auto with arith].
  - destruct (IHstep E) as [N|[-> N]];[left;exact N|right;split;auto with arith].
  - destruct (IHstep E) as [N|[-> N]];[left;exact N|right;split;auto with arith].
  - right;split;auto with arith.
  - right;split;auto with arith.
Qed.

Lemma event_step L m J n : step L m J n -> forall a, next (length L) m=Some a -> forall t k o,
  valid (length L) t -> (observes t (plug k (C m)) o <->
  exists s,t=word a s /\ observes s (plug k (C n)) o).
Proof.
  induction 1; intros a Ev t k o Good; cbn [next] in Ev; try discriminate.
  - injection Ev as <-. cbn [Encoding.computation Encoding.indexed_computation]. rewrite (subst_one _ _ closed_actual closed_keys).
    apply alloc_checked,Good.
  - injection Ev as <-. rewrite (subst_one _ _ closed_actual closed_keys).
    lazymatch goal with |- _ <-> ?r => change (observes t (plug k (cast n n (val V) (C M) (C N))) o <-> r) end.
    rewrite (cast_checked _ _ _ _ _ _ _ _ _ Good),Nat.eqb_refl. reflexivity.
  - injection Ev as <-.
    lazymatch goal with |- _ <-> ?r => change (observes t (plug k (cast m n (val V) (C M) (C N))) o <-> r) end.
    rewrite (cast_checked _ _ _ _ _ _ _ _ _ Good). rewrite (proj2 (Nat.eqb_neq m n)) by congruence.
    reflexivity.
  - exact (IHstep _ Ev t (val V :: k) o Good).
  - exact (IHstep _ Ev t k o Good).
  - exact (IHstep _ Ev t k o Good).
Qed.

Lemma terminal_shape L m : ctyped FPL L [] m TObs -> terminal m ->
  exists a, m=observation a.
Proof.
  intros T F; destruct (terminal_obs _ _ _ T F) as [[b ->] | ->]; [|exists error;reflexivity].
  inversion T;subst. match goal with B:vtyped _ _ [] _ TBool |- _ =>
    destruct (canon_bool _ _ _ B) as [-> | ->]; [exists yes|exists no];reflexivity end.
Qed.
Lemma pure_tail d t p o q : executes d t p o -> p ⤳ q ->
  exists e, d=S e /\ executes e t q o.
Proof.
  intros R E. inversion R; subst.
  - exfalso;eapply uterm_no_step;eassumption.
  - assert (n=q) by (eapply ustep_det;eassumption). subst;eauto.
  - exfalso;eapply external_not_pure;eassumption.
Qed.
Lemma word_added a s : length s < length (word a s).
Proof. destruct a; simpl;lia. Qed.

(* Both implementations use the same operational argument. The encoder may
   consult the current heap. The invariant specifies the programs for which
   silent reduction and requests implement the source step. *)
Section simulation.
Variable emit : list vty -> cm -> uc.
Variable sound : list vty -> cm -> Prop.
Hypothesis preserves_sound : forall L m J n, step L m J n -> sound L m -> sound J n.
Hypothesis silent_transition : forall L m J n, step L m J n -> sound L m ->
  next (length L) m = None ->
  emit L m ⤳ emit J n \/ (emit L m = emit J n /\ ntappC n < ntappC m).
Hypothesis request_transition : forall L m J n, step L m J n -> sound L m ->
  forall op, next (length L) m = Some op -> forall t k o, valid (length L) t ->
  (observes t (plug k (emit L m)) o <->
    exists s, t = word op s /\ observes s (plug k (emit J n)) o).
Hypothesis terminal_encoding : forall L a, emit L (observation a) = erc (observation a).

Lemma simulate_prefix L m J n : step L m J n -> sound L m -> forall s k o,
  valid (length J) s -> observes s (plug k (emit J n)) o ->
  observes (prepend (next (length L) m) s) (plug k (emit L m)) o.
Proof.
  intros step_m ok s k o valid_s found. destruct (next (length L) m) as [op|] eqn:action.
  - apply (request_transition _ _ _ _ step_m ok op action).
    + pose proof (forwards _ _ _ _ step_m s valid_s) as next_valid.
      now rewrite action in next_valid.
    + exists s; auto.
  - destruct (silent_transition _ _ _ _ step_m ok action) as [reduction|[-> _]].
    + apply (pure_step _ _ (plug_step k _ _ reduction)), found.
    + exact found.
Qed.

Lemma simulate_preserve L m J a : steps L m J (observation a) -> sound L m ->
  exists s, valid (length L) s /\ observes s (emit L m) (erc (observation a)).
Proof.
  intros run. remember (observation a) as final in run. induction run; intros ok; subst.
  - exists []; split; [constructor|]. rewrite terminal_encoding. apply terminal_accepts.
    + destruct a; constructor.
    + auto.
  - destruct (IHrun eq_refl (preserves_sound _ _ _ _ H ok)) as (s & valid_s & found).
    exists (prepend (next (length Σ) M) s); split; [eapply forwards; eauto|].
    apply (simulate_prefix _ _ _ _ H ok s [] _ valid_s found).
Qed.

Lemma simulate_reflect L m t a : ctyped FPL L [] m TObs -> sound L m -> valid (length L) t ->
  observes t (emit L m) (erc (observation a)) -> exists J, steps L m J (observation a).
Proof.
  remember (length t) as len; revert L m t Heqlen. induction len as [len shorter] using lt_wf_ind.
  intros L m t length_t typed ok valid_t [d observed]; revert L m typed ok valid_t observed.
  induction d as [d faster] using lt_wf_ind. intros L m typed ok valid_t observed.
  remember (ntappC m) as count; revert m Heqcount typed ok observed.
  induction count as [count fewer] using lt_wf_ind. intros m count_m typed ok observed.
  destruct (progress _ _ _ _ typed) as [final|(J & n & step_m)].
  - destruct (terminal_shape _ _ typed final) as [b ->]. rewrite terminal_encoding in observed.
    assert (term : uterm (erc (observation b))) by (destruct b; constructor).
    destruct (proj1 (terminal_accepts _ _ _ term) (ex_intro _ d observed)) as [_ same].
    destruct a,b;cbn [erc observation] in same;try discriminate;eexists;constructor.
  - pose proof (preservation _ _ _ _ _ step_m _ _ typed) as typed_n.
    pose proof (preserves_sound _ _ _ _ step_m ok) as ok_n.
    assert (found : exists K, steps J n K (observation a)).
    { destruct (next (length L) m) as [op|] eqn:action.
      - destruct (proj1 (request_transition _ _ _ _ step_m ok op action t [] _ valid_t)
           (ex_intro _ d observed)) as (s & -> & rest).
        eapply shorter; [rewrite length_t;apply word_added|reflexivity|exact typed_n|exact ok_n| |exact rest].
        eapply backwards; [exact step_m|rewrite action;reflexivity|exact valid_t].
      - destruct (silent_transition _ _ _ _ step_m ok action) as [reduction|[same small]].
        + destruct (pure_tail _ _ _ _ _ observed reduction) as (fuel & -> & rest).
          eapply (faster fuel); [lia|exact typed_n|exact ok_n| |exact rest].
          eapply backwards; [exact step_m|rewrite action;reflexivity|exact valid_t].
        + assert (same_heap : L=J) by (clear -step_m action;induction step_m;cbn [next] in action;auto;discriminate).
          subst J. eapply (fewer (ntappC n)); [lia|reflexivity|exact typed_n|exact ok_n|].
          rewrite <-same;exact observed. }
    destruct found as [K found]. exists K;eapply St_step;eauto.
Qed.
End simulation.

Local Abbreviation unrestricted := (fun (_:list vty) (_:cm) => True).
Local Abbreviation fixed_encoder := (fun (_:list vty) => C).
Local Abbreviation fixed_silent := (fun L m J n e (_:True) => congruent L m J n e).
Local Abbreviation fixed_request := (fun L m J n e (_:True) => event_step L m J n e).
Local Lemma fixed_answer L a : fixed_encoder L (observation a) = erc (observation a).
Proof. destruct a;reflexivity. Qed.
Lemma encoding_terminal a : uterm (C (observation a)).
Proof. destruct a;constructor. Qed.
Lemma terminal_inj a b : C (observation a)=C (observation b) -> a=b.
Proof. destruct a,b;cbn;congruence. Qed.
Lemma prefix_step L m J n : step L m J n -> forall s k o,
  valid (length J) s -> observes s (plug k (C n)) o ->
  observes (prepend (next (length L) m) s) (plug k (C m)) o.
Proof.
  intro E. exact (simulate_prefix fixed_encoder unrestricted fixed_silent fixed_request L m J n E Logic.I).
Qed.
Lemma preserve_result L m J a : steps L m J (observation a) ->
  exists s, valid (length L) s /\ observes s (C m) (C (observation a)).
Proof.
  intros run. rewrite (fixed_answer [] a).
  exact (simulate_preserve fixed_encoder unrestricted (fun _ _ _ _ _ _=>Logic.I) fixed_silent fixed_request fixed_answer L m J a run Logic.I).
Qed.
Lemma reflect_result L m t a : ctyped FPL L [] m TObs -> valid (length L) t ->
  observes t (C m) (C (observation a)) -> exists J, steps L m J (observation a).
Proof.
  intros typed valid_t. rewrite (fixed_answer [] a).
  exact (simulate_reflect fixed_encoder unrestricted (fun _ _ _ _ _ _=>Logic.I) fixed_silent fixed_request fixed_answer L m t a typed Logic.I valid_t).
Qed.

Theorem direct_ground m a : ctyped FPL [] [] m TObs ->
  ((exists L,steps [] m L (observation a)) <->
   exists s,valid 0 s /\ observes s (C m) (C (observation a))).
Proof.
  intro T; split; [intros [L R];apply (preserve_result _ _ _ _ R)|].
  intros (s & good & obs);eapply reflect_result;eauto.
Qed.

(* The fresh-name service needs one counter. Every input fixes its next
   state, and every reply is determined by that state. *)
Inductive state :=
| idle (next:nat)
| issuing (next:nat)
| sender (next:nat)
| receiver (next src:nat)
| result (next:nat) (same:bool).
Inductive exchange : state -> event -> state -> Prop :=
| alloc_request i : exchange (idle i) (mark 0) (issuing i)
| send_key i : exchange (issuing i) (supply i) (idle (S i))
| cast_request i : exchange (idle i) (mark 1) (sender i)
| from_key i p : exchange (sender i) (mark p) (receiver i p)
| to_key i p q : exchange (receiver i p) (mark q) (result i (Nat.eqb p q))
| reply i b : exchange (result i b) (answer b) (idle i).
Definition service := Protocol.Protocol
  (fun st=>match st with idle _=>True | _=>False end) (fun _ _=>False) exchange.
Definition suffix st t := match st with
 | idle i => valid i t
 | issuing i => exists s, t=supply i::s /\ valid (S i) s
 | sender i => exists p q s, t=mark p::mark q::answer (Nat.eqb p q)::s /\ valid i s
 | receiver i p => exists q s, t=mark q::answer (Nat.eqb p q)::s /\ valid i s
 | result i b => exists s, t=answer b::s /\ valid i s end.

Lemma service_reads st t : Protocol.accepts service st t -> suffix st t.
Proof.
 induction 1 as [st F|st q s E _ IH|st q a s E _ IH].
 - destruct st;try contradiction;constructor.
 - contradiction.
 - destruct E;cbn in IH |- *.
   + destruct IH as (tail & -> & V);apply fresh_at,V.
   + eauto.
   + destruct IH as (p & q & tail & -> & V);apply test_at,V.
   + destruct IH as (q & tail & -> & V);eauto.
   + destruct IH as (tail & -> & V);eauto.
   + eauto.
Qed.
Lemma service_exact i t : Protocol.accepts service (idle i) t <-> valid i t.
Proof.
 split;[apply service_reads|induction 1].
 - constructor;exact I.
 - do 2 (eapply Protocol.message;[constructor|]);exact IHvalid.
 - do 4 (eapply Protocol.message;[constructor|]);exact IHvalid.
Qed.
Theorem direct_observation m o : ctyped FPL [] [] m TObs ->
 (reaches [] m o <-> Protocol.runs service (idle 0) (C m) (C (observation o))).
Proof.
 intro typed;unfold reaches;rewrite (direct_ground _ _ typed),Protocol.transcript.
 setoid_rewrite service_exact;reflexivity.
Qed.
