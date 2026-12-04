(* A finite observer can assert a public event, request a fresh label,
   choose a branch, or save and resume its evaluation stack. The ordinary
   PL realizer language embeds unchanged. The five external operations use
   disjoint stuck heads of that language. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export Unwind.
Import ListNotations.

Inductive event := mark (n : nat) | supply (n : nat) | answer (b : bool).
Definition tape := list event.

Fixpoint numeral (n : nat) : uv :=
  match n with O => UFls | S i => UPair UTru (numeral i) end.

Lemma numeral_inj i j : numeral i = numeral j -> i = j.
Proof. revert j. induction i; intros [|j] E; simpl in E; try discriminate; auto. injection E as F; f_equal; auto. Qed.

Lemma numeral_subst n σ : subst_uv σ (numeral n) = numeral n.
Proof. induction n; cbn; congruence. Qed.

Definition request tag payload := UForce (UPair (numeral tag) payload).
Definition emit n m := request 0 (UPair (numeral n) (UThunk m)).
Definition supply_label f := request 1 f.
Definition branch l r := request 2 (UPair (UThunk l) (UThunk r)).
Definition capture f := request 3 f.
Definition abandon m := request 4 (UThunk m).
Definition label n := UThunk (ULam (emit n (UForce (var_uv 0)))).
Definition call f x := UApp (UForce f) x.
Definition escape k :=
  UThunk (ULam (abandon (plug (map (ren_uv shift) k) (UForce (var_uv 0))))).

(* A head operation either keeps the surrounding stack or chooses its
   successor explicitly. External input is consumed only by the first three. *)
Inductive external : tape -> list uv -> uc -> tape -> uc -> Prop :=
| E_mark s k n m : external (mark n :: s) k (emit n m) s (plug k m)
| E_supply s k n f : external (supply n :: s) k (supply_label f) s (plug k (call f (label n)))
| E_answer s k b l r : external (answer b :: s) k (branch l r) s (plug k (if b then r else l))
| E_capture s k f : external s k (capture f) s (plug k (call f (escape k)))
| E_abandon s k m : external s k (abandon m) s m
| E_app s k m x s' n : external s (x :: k) m s' n -> external s k (UApp m x) s' n.

Lemma external_deterministic s k m t n : external s k m t n ->
  forall u p, external s k m u p -> t = u /\ n = p.
Proof.
  induction 1; intros u p other; inversion other; subst; auto.
Qed.

Lemma external_not_pure s k m t q : external s k m t q -> forall p, ~ m ⤳ p.
Proof.
  induction 1; intros p step; inversion step; subst; try solve [eauto].
  all: try match goal with H : external _ _ (ULam _) _ _ |- _ => inversion H end.
  all: try match goal with H : external _ _ UErr _ _ |- _ => inversion H end.
  eapply IHexternal; eassumption.
Qed.

Lemma terminal_not_external m : uterm m -> forall s k t p, ~ external s k m t p.
Proof. intros T s k t p H; inversion T; subst; inversion H. Qed.

Lemma external_plug k : forall h s t m n,
  external s (k ++ h) m t n -> external s h (plug k m) t n.
Proof. induction k; simpl; eauto using E_app. Qed.
Lemma under_stack s t k m n : external s k m t n -> external s [] (plug k m) t n.
Proof. rewrite <- (app_nil_r k) at 1. apply external_plug. Qed.

(* Acceptance consumes the entire tape. Internal moves come from the
   parent CBPV reduction, including its finite fixpoint approximants. *)
Inductive executes : nat -> tape -> uc -> uc -> Prop :=
| ex_stop m : uterm m -> executes 0 [] m m
| ex_pure d s m n o : m ⤳ n -> executes d s n o -> executes (S d) s m o
| ex_external d s t m n o : external s [] m t n -> executes d t n o -> executes (S d) s m o.
Definition observes s m o := exists d, executes d s m o.

Lemma pure_step m n : m ⤳ n -> forall s o, observes s m o <-> observes s n o.
Proof.
  intros P s o; split.
  - intros [d H]. inversion H; subst.
    + exfalso; eapply uterm_no_step; eassumption.
    + match goal with Q : m ⤳ ?p |- _ => replace n with p by (eapply ustep_det; eassumption) end.
      eexists; eassumption.
    + exfalso; eapply external_not_pure; eassumption.
  - intros [d H]. exists (S d); eauto using ex_pure.
Qed.

Lemma external_step s t m n : external s [] m t n ->
  forall o, observes s m o <-> observes t n o.
Proof.
  intros P o; split.
  - intros [d H]. inversion H; subst.
    + exfalso; eapply terminal_not_external; eassumption.
    + exfalso; eapply external_not_pure; eassumption.
    + match goal with Q : external _ _ _ ?u ?p |- _ =>
        destruct (external_deterministic _ _ _ _ _ P u p Q) as [-> ->]
      end. eexists; eassumption.
  - intros [d H]. exists (S d); eauto using ex_external.
Qed.

Lemma diverges_silently s m o : udiv m -> ~ observes s m o.
Proof.
  intros D [d run]. induction run.
  - destruct (D _ (USt_refl _)) as [p P]. eapply uterm_no_step; eassumption.
  - apply IHrun, (udiv_step _ _ H), D.
  - destruct (D _ (USt_refl _)) as [p P]. eapply external_not_pure; eassumption.
Qed.

Lemma terminal_accepts s m o : uterm m -> (observes s m o <-> s = [] /\ m = o).
Proof.
  intros H. split.
  - intros [d R]; inversion R; subst; auto.
    + exfalso; eapply uterm_no_step; eassumption.
    + exfalso; eapply terminal_not_external; eassumption.
  - intros [-> <-]. exists 0; constructor; assumption.
Qed.

Lemma capture_law k s f o :
  observes s (plug k (capture f)) o <-> observes s (plug k (call f (escape k))) o.
Proof. apply external_step, under_stack, E_capture. Qed.

Lemma subst_plug σ k m :
  subst_uc σ (plug k m) = plug (map (subst_uv σ) k) (subst_uc σ m).
Proof. revert m; induction k; cbn; auto. Qed.

Lemma escape_law k h s m o :
  observes s (plug h (call (escape k) (UThunk m))) o <-> observes s (plug k m) o.
Proof.
  unfold call, escape. rewrite (pure_step _ _ (plug_step h _ _ (US_App _ _ _ (US_Force _)))).
  rewrite (pure_step _ _ (plug_step h _ _ (US_Beta _ _))).
  unfold usubst1. cbn [subst_uc subst_uv abandon request]. rewrite subst_plug, map_map.
  replace (map _ k) with k by (rewrite <- (map_id k) at 1; apply map_ext; intro; asimpl; reflexivity).
  rewrite numeral_subst. change (observes s (plug h (abandon (plug k (UForce (UThunk m))))) o <-> observes s (plug k m) o).
  rewrite (external_step _ _ _ _ (under_stack _ _ _ _ _ (E_abandon _ _ _))).
  apply pure_step, plug_step, US_Force.
Qed.

Lemma emit_law k s n m o :
  observes (mark n :: s) (plug k (emit n m)) o <-> observes s (plug k m) o.
Proof. apply external_step, under_stack, E_mark. Qed.

Lemma supply_law k s n f o :
  observes (supply n :: s) (plug k (supply_label f)) o <-> observes s (plug k (call f (label n))) o.
Proof. apply external_step, under_stack, E_supply. Qed.

Lemma branch_law k s b l r o :
  observes (answer b :: s) (plug k (branch l r)) o <-> observes s (plug k (if b then r else l)) o.
Proof. apply external_step, under_stack, E_answer. Qed.

Lemma external_unplug k : forall h s t m p,
  external s h (plug k m) t p -> external s (k ++ h) m t p.
Proof. induction k; cbn; intros; auto. apply IHk in H. inversion H; subst; assumption. Qed.

Definition stuck m := (~ uterm m) /\ forall p, ~ m ⤳ p.

Lemma stuck_app m x : stuck m -> stuck (UApp m x).
Proof.
  intros [T P]. split; [intros H; inversion H|].
  intros p H. inversion H; subst; [apply T; constructor|eapply P; eassumption|apply T; constructor].
Qed.

Lemma stuck_request k tag payload : stuck (plug k (request tag payload)).
Proof.
  assert (H : forall j m, stuck m -> stuck (plug j m)).
  { induction j; simpl; auto using stuck_app. }
  apply H. split; [intros T; inversion T|intros p T; inversion T].
Qed.

Lemma first_event s k tag payload o : observes s (plug k (request tag payload)) o ->
  exists t p, external s k (request tag payload) t p /\ observes t p o.
Proof.
  intros [d R]. destruct (stuck_request k tag payload) as [T P]. inversion R; subst.
  - contradiction.
  - exfalso; eapply P; eassumption.
  - do 2 eexists. split; [rewrite <- (app_nil_r k); apply external_unplug; eassumption|].
    eexists; eassumption.
Qed.

Lemma emit_iff s k n m o : observes s (plug k (emit n m)) o <->
  exists t, s = mark n :: t /\ observes t (plug k m) o.
Proof.
  split.
  - intros H. apply first_event in H as (t & p & E & H).
    inversion E; subst. match goal with H : numeral _ = numeral _ |- _ =>
      apply numeral_inj in H; subst end. eauto.
  - intros [t [-> H]]. apply emit_law, H.
Qed.

Lemma supply_iff s k f o : observes s (plug k (supply_label f)) o <->
  exists n t, s = supply n :: t /\ observes t (plug k (call f (label n))) o.
Proof.
  split.
  - intros H. apply first_event in H as (t & p & E & H). inversion E; subst; eauto.
  - intros (n & t & -> & H). apply supply_law, H.
Qed.

Lemma branch_iff s k l r o : observes s (plug k (branch l r)) o <->
  exists b t, s = answer b :: t /\ observes t (plug k (if b then r else l)) o.
Proof.
  split.
  - intros H. apply first_event in H as (t & p & E & H). inversion E; subst; eauto.
  - intros (b & t & -> & H). apply branch_law, H.
Qed.
