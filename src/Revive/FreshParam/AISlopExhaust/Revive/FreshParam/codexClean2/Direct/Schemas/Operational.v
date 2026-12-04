(* A physical heap determines the projection carried by each allocated name. *)
From Stdlib Require Import List PeanoNat Lia Arith.Wf_nat.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import OblTests Erase.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean2.Interaction Require Import Packets.
From Revive.FreshParam.codexClean2.Interaction Require Protocol.
From Revive.FreshParam.codexClean2.Target Require Encoding.
From Revive.FreshParam.codexClean2.Direct Require Import Dictionary Evaluation.
From Revive.FreshParam.codexClean2.Direct.Schemas Require Import Sites Codecs Compile.
Import ListNotations.
Section evaluation.
Variable shape:vty->codec.
Local Abbreviation at_heap := (C shape).
Local Abbreviation emit L := (computation shape (heap_name shape L)).
Lemma names_closed L i:Encoding.closedV(heap_name shape L i).
Proof. apply named_closed. Qed.
Lemma heap_grows L m J n:step L m J n->exists t,J=L++t.
Proof. induction 1;try (exists [];apply app_nil_r || now rewrite app_nil_r);eauto. Qed.
Lemma before_step L m J n:step L m J n->forall G B,FPL ∣ L ∣ G ⊢c m:B->at_heap L m=at_heap J m.
Proof.
 intros E G B T;destruct(heap_grows _ _ _ _ E) as [tail ->].
 eapply(proj2(same_names shape _ _));[exact T|]. intros i Small;unfold heap_name;rewrite app_nth1;[reflexivity|exact Small].
Qed.
Lemma silent L m J n : step L m J n ->safeC shape  m->next (length L) m=None->forall h,
 emit h m ⤳ emit h n \/ (emit h m=emit h n /\ ntappC n<ntappC m).
Proof.
 induction 1;intros Safe No h;cbn [next] in No;try discriminate;
 unfold safeV,safeC in *;cbn [sitesC sitesV] in *;repeat rewrite Forall_app in *;
 repeat match goal with H:_ /\ _ |- _=>destruct H end;cbn [value computation Encoding.indexed_value Encoding.indexed_computation ntappC];try solve [left;constructor].
 - left;rewrite (subst_one _ _ (names_closed _) _ _) by assumption;constructor.
 - right;split;[symmetry;apply(types_erase _ _ (names_closed _));assumption|unfold tsubstV;rewrite(proj2 ntapp_tsubst);lia].
 - right;split;[symmetry;apply(types_erase _ _ (names_closed _));assumption|unfold tsubstC;rewrite(proj2 ntapp_tsubst);lia].
 - left;rewrite(subst_two _ _ (names_closed _) _ _ _) by assumption;constructor.
 - left;rewrite(subst_one _ _ (names_closed _) _ _) by assumption;constructor.
 - destruct(IHstep ltac:(assumption) No h) as [E|[-> F]];[left;apply US_App,E|right;auto with arith].
 - destruct(IHstep ltac:(assumption) No h) as [E|[-> F]];[left;exact E|right;auto with arith].
 - destruct(IHstep ltac:(assumption) No h) as [E|[-> F]];[left;exact E|right;auto with arith].
 - right;split;auto with arith.
 - right;split;auto with arith.
Qed.

Lemma legal_alloc c i tape k b o:valid i tape->
 (observes tape(plug k(Encoding.fresh(make c)b))o <->
 exists s,tape=word(allocate i)s /\ observes s(plug k(usubst1 b(named c i)))o).
Proof.
 intro T;rewrite (alloc_codec c k b tape o);inversion T;subst;cbn [word run].
 - split;[contradiction|intros (? & E & _);discriminate].
 - split;[intros [_ R];eexists;eauto|intros (? & E & R);injection E as <-;auto].
 - split;[intros [E _];discriminate|intros (? & E & _);discriminate].
Qed.
Lemma event L m J n :step L m J n->safeC shape  m->forall op,next(length L)m=Some op->forall t k o,valid(length L)t->
 (observes t(plug k(emit J m))o <-> exists s,t=word op s /\ observes s(plug k(emit J n))o).
Proof.
 induction 1;intros Safe op E t k o Good;cbn [next] in E;try discriminate;
 unfold safeC,safeV in *;cbn [sitesC sitesV] in *;repeat rewrite Forall_app in *;
 repeat match goal with H:_ /\ _ |- _=>destruct H end.
 - inversion Safe;subst;injection E as <-;cbn [computation Encoding.indexed_computation].
   rewrite(subst_one _ _ (names_closed _) _ _) by (assumption||constructor).
   cbn [value Encoding.indexed_value];rewrite allocated_name;apply legal_alloc,Good.
 - injection E as <-;cbn [computation value Encoding.indexed_computation Encoding.indexed_value];rewrite(subst_one _ _ (names_closed _) _ _) by assumption.
   set(schemas:=fun i=>shape(nth i Σ TBool)).
   lazymatch goal with |- _ <-> ?rhs=>change(observes t(plug k(colored (schemas n)(schemas n)n n (value shape(heap_name shape Σ)V)(emit Σ M)(emit Σ N)))o <-> rhs) end.
   rewrite (legal_cast schemas _ _ _ _ _ _ _ _ _ Good),Nat.eqb_refl;reflexivity.
 - injection E as <-;cbn [computation value Encoding.indexed_computation Encoding.indexed_value];set(schemas:=fun i=>shape(nth i Σ TBool)).
   lazymatch goal with |- _ <-> ?rhs=>change(observes t(plug k(colored (schemas m)(schemas n)m n (value shape(heap_name shape Σ)V)(emit Σ M)(emit Σ N)))o <-> rhs) end.
   rewrite (legal_cast schemas _ _ _ _ _ _ _ _ _ Good),(proj2(Nat.eqb_neq m n)) by congruence;reflexivity.
 - apply(IHstep ltac:(assumption) _ E t (value shape (heap_name shape Σ') V::k) o Good).
 - apply(IHstep ltac:(assumption) _ E t k o Good).
 - apply(IHstep ltac:(assumption) _ E t k o Good).
Qed.

(* The generic direct simulation accounts for silent steps, the number of
   erased type applications and the requests consumed from the transcript. *)
Definition suitable heap program :=
  ctyped FPL heap [] program TObs /\ safeC shape  program.

Lemma suitable_step heap program heap' program' :
  step heap program heap' program' -> suitable heap program -> suitable heap' program'.
Proof.
  intros step_m [typed safe]. split.
  - exact (preservation _ _ _ _ _ step_m _ _ typed).
  - exact (step_safe shape _ _ _ _ step_m safe).
Qed.

Lemma immediate_step heap program heap' program' :
  step heap program heap' program' -> suitable heap program -> next (length heap) program = None ->
  at_heap heap program ⤳ at_heap heap' program' \/
    (at_heap heap program = at_heap heap' program' /\ ntappC program' < ntappC program).
Proof.
  intros step_m [typed safe] action. rewrite (before_step _ _ _ _ step_m _ _ typed).
  exact (silent _ _ _ _ step_m safe action heap').
Qed.

Lemma request_step heap program heap' program' :
  step heap program heap' program' -> suitable heap program ->
  forall op, next (length heap) program = Some op ->
  forall tape stack result, valid (length heap) tape ->
    (observes tape (plug stack (at_heap heap program)) result <->
      exists rest, tape = word op rest /\ observes rest (plug stack (at_heap heap' program')) result).
Proof.
  intros step_m [typed safe]. rewrite (before_step _ _ _ _ step_m _ _ typed).
  exact (event _ _ _ _ step_m safe).
Qed.

Definition ground_code outcome := erc (observation outcome).
Lemma code_terminal heap outcome : at_heap heap (observation outcome) = ground_code outcome.
Proof. destruct outcome;reflexivity. Qed.

Theorem compiled_observation program outcome :
  ctyped FPL [] [] program TObs -> safeC shape  program ->
  (reaches [] program outcome <->
   Protocol.runs service (idle 0) (at_heap [] program) (ground_code outcome)).
Proof.
  intros typed safe. rewrite Protocol.transcript;setoid_rewrite service_exact.
  split.
  - intros [heap returns].
    exact (simulate_preserve at_heap suitable suitable_step immediate_step request_step code_terminal
      _ _ _ _ returns (conj typed safe)).
  - intros (tape & valid_tape & returns).
    exact (simulate_reflect at_heap suitable suitable_step immediate_step request_step code_terminal
      _ _ _ _ typed (conj typed safe) valid_tape returns).
Qed.
End evaluation.

Corollary constant_codec_observation codec program outcome :
  ctyped FPL [] [] program TObs ->
  (reaches [] program outcome <-> Protocol.runs service (idle 0)
    (C (fun _ => codec) [] program) (ground_code outcome)).
Proof. intro typed. apply compiled_observation; [exact typed|]. apply Forall_forall;intros A member a b;reflexivity. Qed.
Print Assumptions compiled_observation.
