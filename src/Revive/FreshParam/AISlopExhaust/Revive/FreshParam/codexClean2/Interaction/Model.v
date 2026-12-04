(* Operations available to a finite semantic observer. Each one preserves
   arbitrary admissible answer relations. This is the extra generality of
   the PL source model needed for FPL observers. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived.
From Revive.FreshParam.codexClean2.Source Require Export Soundness.
From Revive.FreshParam.codexClean2.Target Require Import Compatibility.
From Revive.FreshParam.codexClean2.Interaction Require Export Unwinding.
Import ListNotations.

Module Finite <: OBSERVATIONS.
  Definition experiments := interactive_observations.
End Finite.
Module NativeClients := Clients Finite.
Module PL := NativeClients.PL.
Import PL.

(* Fixed transcripts suffice to verify an operation locally. The semantic
   clients themselves are interactive protocols. *)
Lemma obsEq_traces m n : obsEq m n <->
  forall s o, obs o -> (observes s m o <-> observes s n o).
Proof.
  split.
  - intros H s o O. rewrite <- !Protocol.exact_runs.
    exact (H (Experiment _ Protocol.exact_protocol s (exist _ o O))).
  - intros H [S P i [o O]]. change (Protocol.runs P i m o <-> Protocol.runs P i n o).
    rewrite !Protocol.transcript. setoid_rewrite (fun s => H s o O);reflexivity.
Qed.

Definition realizes {I : Type} (effect : tape -> I -> tape -> Prop) m (f : I -> uc) :=
  forall k s o, observes s (plug k m) o <->
    exists i tail, effect s i tail /\ observes tail (plug k (f i)) o.

Lemma test_operation {I} (effect : tape -> I -> tape -> Prop) m n f g k h :
  realizes effect m f -> realizes effect n g ->
  (forall i, obsEq (plug k (f i)) (plug h (g i))) ->
  obsEq (plug k m) (plug h n).
Proof.
  intros M N H. apply obsEq_traces. intros s o O. rewrite (M k s o), (N h s o).
  split; intros (i & tail & token & Hrun); exists i, tail; split; auto.
  - apply (proj1 (proj1 (obsEq_traces _ _) (H i) tail o O)), Hrun.
  - apply (proj2 (proj1 (obsEq_traces _ _) (H i) tail o O)), Hrun.
Qed.

Lemma operation_domain {I} (effect : tape -> I -> tape -> Prop) (P : CPER) m f :
  realizes effect m f -> (forall i, P (f i) (f i)) -> P m m.
Proof.
  intros M H. apply cper_closed; intros k h K.
  eapply test_operation; [exact M|exact M|auto].
Qed.

Lemma operation_relation {I} (effect : tape -> I -> tape -> Prop) (P Q : CPER) R m n f g :
  closedR P Q R -> realizes effect m f -> realizes effect n g ->
  (forall i, P (f i) (f i)) -> (forall i, Q (g i) (g i)) ->
  (forall i, R (f i) (g i)) -> R m n.
Proof.
  intros closed L R' P0 Q0 H. apply closed.
  - eapply operation_domain; eassumption.
  - eapply operation_domain; eassumption.
  - intros k h [_ [_ K]]. eapply test_operation; [exact L|exact R'|auto].
Qed.

Definition Q := var_cty 0.
Definition guard := TU (TAllC (TArr (TU Q) Q)).
Definition chooseTy := TU (TAllC (TArr (TU Q) (TArr (TU Q) Q))).
Definition readTy := TU (FTy guard).
Definition escapeTy B := TU (TAllC (TArr (TU (ren_cty id shift B)) Q)).
Definition consumerTy B := TU (TArr (escapeTy B) B).
Definition controlTy := TU (TAllC (TArr (consumerTy Q) Q)).

Definition chooser := ULam (ULam (branch (UForce (var_uv 1)) (UForce (var_uv 0)))).
Definition reader := ULam (supply_label (var_uv 0)).
Definition controller := ULam (capture (var_uv 0)).

Definition marking n (s : tape) (_ : unit) t := s = mark n :: t.
Definition branching (s : tape) b t := s = answer b :: t.
Definition reading (s : tape) n t := s = supply n :: t.

Lemma app_beta k s b x o : observes s (plug k (UApp (ULam b) x)) o <->
  observes s (plug k (usubst1 b x)) o.
Proof. apply pure_step, plug_step, US_Beta. Qed.

Lemma app_force k s b x o : observes s (plug k (call (UThunk b) x)) o <->
  observes s (plug k (UApp b x)) o.
Proof. apply pure_step, plug_step, US_App, US_Force. Qed.

Lemma force_thunk k s m o : observes s (plug k (UForce (UThunk m))) o <->
  observes s (plug k m) o.
Proof. apply pure_step, plug_step, US_Force. Qed.

Lemma emit_sub σ n m : subst_uc σ (emit n m) = emit n (subst_uc σ m).
Proof. unfold emit, request. cbn. rewrite numeral_subst. reflexivity. Qed.

Lemma guard_response n m :
  realizes (marking n) (UApp (ULam (emit n (UForce (var_uv 0)))) (UThunk m)) (fun _ => m).
Proof.
  intros k s o. rewrite app_beta. unfold usubst1; rewrite emit_sub. cbn [subst_uc subst_uv scons].
  rewrite emit_iff. split.
  - intros [t [-> H]]. exists tt, t; split; [reflexivity|apply force_thunk, H].
  - intros ([] & t & -> & H). exists t; split; [reflexivity|apply force_thunk, H].
Qed.

Lemma label_typed η n : vdom (tPV (semV guard) η) (label n).
Proof.
  do 2 eexists. split; [reflexivity|]. split; [reflexivity|].
  intros P Q' R sat closed x y X Y (m & n' & -> & -> & rel).
  destruct X as (l & r & E & F & DL). injection E as <-; injection F as <-.
  destruct Y as (l & r & E & F & DR). injection E as <-; injection F as <-.
  eapply operation_relation; [exact closed|apply guard_response|apply guard_response|..]; auto.
Qed.

Lemma choose_response m n :
  realizes branching (UApp (UApp chooser (UThunk m)) (UThunk n))
                     (fun b => if b then n else m).
Proof.
  intros k s o. unfold chooser. rewrite (pure_step _ _ (plug_step k _ _ (US_App _ _ _ (US_Beta _ _)))).
  cbn [usubst1 subst_uc subst_uv scons branch request]. rewrite app_beta. unfold usubst1; cbn.
  rewrite renSubst_uc. rewrite (idSubst_uc _ (fun _ => eq_refl)).
  change (observes s (plug k (branch (UForce (UThunk m)) (UForce (UThunk n)))) o <-> exists b t, branching s b t /\ observes t (plug k (if b then n else m)) o).
  rewrite branch_iff. unfold branching.
  split; intros (b & t & -> & H); exists b, t; split; [reflexivity| |reflexivity|];
   destruct b; apply force_thunk, H.
Qed.

Lemma choice_typed η : vdom (tPV (semV chooseTy) η) (UThunk chooser).
Proof.
  do 2 eexists. split; [reflexivity|]. split; [reflexivity|].
  intros P Q' R sat closed x y X Y (m & m' & -> & -> & Rm) z w Z W (n & n' & -> & -> & Rn).
  destruct X as (l & r & E & F & DL). injection E as <-; injection F as <-.
  destruct Y as (l & r & E & F & DR). injection E as <-; injection F as <-.
  destruct Z as (l & r & E & F & EL). injection E as <-; injection F as <-.
  destruct W as (l & r & E & F & ER). injection E as <-; injection F as <-.
  eapply operation_relation; [exact closed|apply choose_response|apply choose_response|..];
     intros []; assumption.
Qed.

Lemma read_response m : realizes reading (UApp reader (UThunk m))
                                        (fun n => UApp m (label n)).
Proof.
  intros k s o. unfold reader. rewrite app_beta. cbn [usubst1 subst_uc subst_uv scons supply_label request numeral].
  change (observes s (plug k (supply_label (UThunk m))) o <-> exists n t, reading s n t /\ observes t (plug k (UApp m (label n))) o).
  rewrite supply_iff. unfold reading.
  split; intros (n & t & -> & H); exists n, t; split; [reflexivity| |reflexivity|]; apply app_force, H.
Qed.

Lemma read_typed η : vdom (tPV (semV readTy) η) (UThunk reader).
Proof.
  do 2 eexists. split; [reflexivity|]. split; [reflexivity|].
  intros P Q' R sat closed x y X Y (m & n & -> & -> & rel).
  destruct X as (l & r & E & F & DL). injection E as <-; injection F as <-.
  destruct Y as (l & r & E & F & DR). injection E as <-; injection F as <-.
  eapply operation_relation; [exact closed|apply read_response|apply read_response|..].
  - intro i; eapply DL; apply label_typed.
  - intro i; eapply DR; apply label_typed.
  - intro i; apply rel; apply label_typed.
Qed.

(* A jump discards the current answer stack. To resume at a different
   answer type it suffices for the saved stacks to agree on the thunk. *)
Definition resume k := ULam (abandon (plug (map (ren_uv shift) k) (UForce (var_uv 0)))).

Lemma resume_obs h k m : obsEq (plug h (UApp (resume k) (UThunk m))) (plug k m).
Proof.
  apply obsEq_traces;intros s o O.
  rewrite <- (app_force h s (resume k)). apply escape_law.
Qed.

Lemma resume_dom (P : CPER) k m : P (UApp (resume k) (UThunk m)) (UApp (resume k) (UThunk m)).
Proof.
  apply cper_closed; intros h h' _.
  eapply obsEq_trans; [apply resume_obs|apply obsEq_sym, resume_obs].
Qed.

Lemma resume_rel (P Q' : CPER) R k h m n : closedR P Q' R -> obsEq (plug k m) (plug h n) ->
  R (UApp (resume k) (UThunk m)) (UApp (resume h) (UThunk n)).
Proof.
  intros closed agree. apply closed; [apply resume_dom|apply resume_dom|].
  intros i j _. eapply obsEq_trans; [apply resume_obs|].
  eapply obsEq_trans; [exact agree|apply obsEq_sym, resume_obs].
Qed.

Lemma escape_related ρ (P Q' : CPER) R k h : perp R k h ->
  tRV (semV (escapeTy Q)) (rconsC P Q' R ρ) (escape k) (escape h).
Proof.
  intros K. exists (resume k), (resume h). split; [reflexivity|]. split; [reflexivity|].
  intros A B S sat closed x y X Y (m & n & -> & -> & rel).
  eapply resume_rel; [exact closed|apply K, rel].
Qed.

Lemma escape_dom η (P : CPER) k : perp P k k ->
  vdom (tPV (semV (escapeTy Q)) (pconsC P η)) (escape k).
Proof.
  intros K. exists (resume k), (resume k). split; [reflexivity|]. split; [reflexivity|].
  intros A B S sat closed x y X Y (m & n & -> & -> & rel).
  eapply resume_rel; [exact closed|apply K, rel].
Qed.

Lemma controller_obs k f : obsEq (plug k (UApp controller (UThunk f))) (plug k (UApp f (escape k))).
Proof.
  apply obsEq_traces;intros s o O.
  unfold controller. rewrite app_beta. change (observes s (plug k (capture (UThunk f))) o <-> observes s (plug k (UApp f (escape k))) o).
  rewrite capture_law. apply app_force.
Qed.

Lemma capture_dom η (P : CPER) f :
  vdom (tPV (semV (consumerTy Q)) (pconsC P η)) (UThunk f) ->
  P (UApp controller (UThunk f)) (UApp controller (UThunk f)).
Proof.
  intros (l & r & E & F & H); injection E as <-; injection F as <-.
  apply cper_closed; intros k h K.
  pose proof (perp_diag_l P (cper_sym P) (cper_trans P) k h K) as L.
  assert (D : perp P h h).
  { apply (perp_diag_l P (cper_sym P) (cper_trans P) h k).
    intros m n rel. apply obsEq_sym, K, cper_sym, rel. }
  eapply obsEq_trans; [apply controller_obs|].
  eapply obsEq_trans; [|apply obsEq_sym, controller_obs].
  apply K, H; try (apply escape_dom; assumption).
  exists (resume k), (resume h). split; [reflexivity|]. split; [reflexivity|].
  intros A B S sat closed x y X Y (m & n & -> & -> & rel).
  eapply resume_rel; [exact closed|apply K, rel].
Qed.

Lemma control_typed η : vdom (tPV (semV controlTy) η) (UThunk controller).
Proof.
  exists controller, controller. split; [reflexivity|]. split; [reflexivity|].
  intros P Q' R sat closed x y X Y (m & n & -> & -> & rel).
  apply closed; [exact (capture_dom η _ _ X)|exact (capture_dom η _ _ Y)|].
  intros k h (K & H & KH). eapply obsEq_trans; [apply controller_obs|].
  eapply obsEq_trans; [|apply obsEq_sym, controller_obs].
  apply KH, rel; [apply escape_dom, K|apply escape_dom, H|apply escape_related, KH].
Qed.

Definition capabilities := [controlTy; chooseTy; readTy; guard; guard; guard].
Definition methods : nat -> uv := scons (UThunk controller) (scons (UThunk chooser)
  (scons (UThunk reader) (scons (label 0) (scons (label 1) (scons (label 2) (fun _ => UTru)))))).

Lemma methods_typed η : GrelP η capabilities methods methods.
Proof.
  unfold capabilities, methods. repeat apply GrelP_cons;
    auto using control_typed, choice_typed, read_typed, label_typed.
  intros [|i] A H; discriminate.
  - exact (label_typed η 2).
  - exact (label_typed η 1).
  - exact (label_typed η 0).
  - exact (read_typed η).
  - exact (choice_typed η).
  - exact (control_typed η).
Qed.

Print Assumptions methods_typed.
