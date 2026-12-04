(* A saved allocation or inspection can only refer to labels which have
   already been registered. The registry grows monotonically, including
   when execution returns to an earlier allocating continuation. *)
From Stdlib Require Import List Lia.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Machine Bidirectional.
From Revive.FreshParam.codexClean2.Target Require Export Execution Support.
Import ListNotations.

Fixpoint frame_labels (k:stack) : list nat :=
  match k with
  | [] => []
  | argument x :: rest => labelsV x ++ frame_labels rest
  | _ :: rest => frame_labels rest
  end.

Lemma labels_execute k : Forall strict k -> forall m,
  labelsC (execute k m) = labelsC m ++ frame_labels k.
Proof.
  induction 1 as [|a k S _ IH]; intro m; [symmetry;apply app_nil_r|].
  cbn [execute]; rewrite IH; destruct a; cbn in *; try contradiction; auto using app_assoc.
Qed.

Definition frame_scoped f := match f with argument x => scopedV 0 x | _ => True end.
Lemma scope_execute k : Forall strict k -> forall m,
  scopedC 0 (execute k m) <-> scopedC 0 m /\ Forall frame_scoped k.
Proof.
  induction 1 as [|a k strict_a _ IH]; intro m.
  - cbn. intuition.
  - cbn [execute]; rewrite IH. destruct a; cbn in *; try contradiction.
    all: split.
    all: try (intros [H K];split;[tauto|constructor;cbn;tauto]).
    all: intros [H K];inversion K;subst;cbn in *;tauto.
Qed.

Lemma spine_agrees alloc f g k : agree_on (frame_labels k) f g ->
  spine alloc f k = spine alloc g k.
Proof.
  induction k as [|a k IH]; [reflexivity|]; destruct a; cbn; intros H; auto.
  f_equal; [apply (proj1 (names_ext alloc _ _)),agree_left with (r:=frame_labels k),H|
            apply IH,agree_right with (l:=labelsV v),H].
Qed.

Lemma spine_closed alloc f k : closedV alloc -> (forall i,closedV (f i)) ->
  Forall frame_scoped k -> Forall closedV (spine alloc f k).
Proof.
  intros A F H; induction H as [|a k Ha _ IH]; [constructor|].
  destruct a; cbn [spine]; auto. constructor; [apply closed_value;assumption|exact IH].
Qed.

Record capture (K:list nat) (k:stack) (m:cm) : Prop := Capture {
  stack_strict : Forall strict k;
  stack_support : incl (frame_labels k) K;
  body_support : incl (labelsC m) K;
  stack_scope : Forall frame_scoped k;
  body_scope : scopedC 0 m
}.
Arguments Capture {K k m}.
Lemma capture_here K k m : Forall strict k -> incl (labelsC (execute k m)) K ->
  scopedC 0 (execute k m) -> capture K k m.
Proof.
  intros S. rewrite labels_execute by exact S. rewrite scope_execute by exact S.
  intros Both [M F]. constructor; auto.
  - intros p H;apply Both,in_or_app;auto.
  - intros p H;apply Both,in_or_app;auto.
Qed.
Lemma capture_mono K L k m : incl K L -> capture K k m -> capture L k m.
Proof.
  intros weaken c;destruct c;constructor; eauto using incl_tran.
Qed.

Definition allocation_live K c := capture K (before_new c) (New (payload_type c) (Machine.body c)).
Definition inspection_live K t := capture K (before_cast t)
  (RecOSum (VName (receiver t)) (VInj (VName (sender t)) (payload t)) (success t) (failure t)).
Definition ticket_live K k := match k with idle=>True|waiting t|carrying t=>inspection_live K t end.
Definition cell_live K c := allocation_live K (born c) /\ ticket_live K (armed c).
Definition active st := incl (labelsC (program st)) (keys (registry st)).
Definition understood st := forall p c, In (p,c) (registry st) -> cell_live (keys (registry st)) c.

Lemma weaken_cell K L c : incl K L -> cell_live K c -> cell_live L c.
Proof.
  intros H [B T]; split; [eapply capture_mono;eassumption|].
  unfold ticket_live in *; destruct (armed c); unfold inspection_live in *; eauto using capture_mono.
Qed.

Lemma cast_names K t : inspection_live K t ->
 In (receiver t) K /\ In (sender t) K /\ incl (labelsV (payload t)) K /\
 incl (labelsC (success t)) K /\ incl (labelsC (failure t)) K.
Proof.
  intros [_ _ H _ _]. cbn [labelsC labelsV app] in H.
  repeat split; unfold incl; intros; apply H; cbn; repeat rewrite in_app_iff; tauto.
Qed.

Lemma give_live K c p : allocation_live K c -> In p K -> incl (labelsC (give c p)) K.
Proof.
  intros [S Args B _ _] P. unfold give; rewrite labels_execute by exact S.
  apply incl_app; [|exact Args]. eapply incl_tran; [apply labels_subst_one|].
  apply incl_app; [exact B|intros i [<-|[]];exact P].
Qed.

Lemma resume_live K t x : inspection_live K t -> incl (labelsV x) K -> incl (labelsC (resume t x)) K.
Proof.
  intros T X. destruct (cast_names _ _ T) as (_ & _ & _ & Y & _).
  destruct T as [S Args _ _ _]. unfold resume; rewrite labels_execute by exact S.
  apply incl_app; [|exact Args]. eapply incl_tran; [apply labels_subst_one|].
  apply incl_app; assumption.
Qed.

Lemma register_known d p c : cell_live (keys d) c ->
  (forall i a, In (i,a) d -> cell_live (keys d) a) ->
  forall i a, In (i,a) ((p,c)::d) -> cell_live (keys ((p,c)::d)) a.
Proof.
  intros C D i a [pair|old]; eapply weaken_cell; [apply incl_tl,incl_refl| |apply incl_tl,incl_refl|].
  - injection pair as -> ->;exact C.
  - eapply D,old.
Qed.

Lemma support_move st last : move st last -> scopedC 0 (program st) ->
  active st -> understood st -> active last /\ understood last.
Proof.
  intros (op & guard & edge & valid); destruct edge as
    [d h L m n Ordinary|d c p S|d t S|d t c old p S lookup|d t c old p S lookup|
     d t c u S lookup|d t c u S lookup]; unfold active,understood;
    cbn [program registry]; intros scoped live D.
  - split; [eapply incl_tran;[apply labels_ordinary,Ordinary|exact live]|exact D].
  - assert (B:allocation_live (keys d) c) by (apply capture_here;assumption).
    split; [eapply give_live;[eapply capture_mono;[apply incl_tl,incl_refl|exact B]|now left]|].
    apply register_known; [split;[exact B|exact I]|exact D].
  - assert (T:inspection_live (keys d) t) by (apply capture_here;assumption).
    split; [|exact D]. rewrite labels_execute by exact S; apply incl_app.
    + apply (proj2 (proj2 (proj2 (proj2 (cast_names _ _ T))))).
    + exact (stack_support _ _ _ T).
  - assert (T:inspection_live (keys d) t) by (apply capture_here;assumption).
    destruct (D _ _ lookup) as [B _]. split.
    + eapply give_live;[eapply capture_mono;[apply incl_tl,incl_refl|exact B]|now left].
    + apply register_known;[split;assumption|exact D].
  - assert (T:inspection_live (keys d) t) by (apply capture_here;assumption).
    destruct (D _ _ lookup) as [B _]. split.
    + eapply give_live;[eapply capture_mono;[apply incl_tl,incl_refl|exact B]|now left].
    + apply register_known;[split;assumption|exact D].
  - assert (T:inspection_live (keys d) t) by (apply capture_here;assumption).
    split; [|exact D]. apply resume_live;[exact (proj2 (D _ _ lookup))|].
    apply (proj1 (proj2 (proj2 (cast_names _ _ T)))).
  - assert (T:inspection_live (keys d) t) by (apply capture_here;assumption).
    split; [|exact D]. apply resume_live;[exact T|].
    apply (proj1 (proj2 (proj2 (cast_names _ u (proj2 (D _ _ lookup)))))).
Qed.

Lemma initial_erase m B : [] ∣ [] ⊢FPLc m:B -> erase m=m.
Proof. intro T;apply fixes_labels_c;rewrite (proj2 no_surface_names _ _ _ _ T eq_refl);intros i []. Qed.

Lemma erased_typing m B st : [] ∣ [] ⊢FPLc m:B -> run (start m) st ->
  FPL ∣ heap st ∣ [] ⊢c erase (program st):B.
Proof.
  intros T R. assert (C:coherent (erase m) (start m)) by (split;constructor).
  destruct (run_preserves _ _ _ R C) as [reached _].
  apply (steps_typed _ _ _ _ _ (forget_cost _ _ _ _ _ reached));now rewrite (initial_erase _ _ T).
Qed.

Lemma reached_scope m st : [] ∣ [] ⊢FPLc m : TObs -> run (start m) st -> scopedC 0 (program st).
Proof.
  intros Ty Run. apply (proj1 (proj2 (scope_atoms logical) _ _)).
  exact (proj2 (typed_support FPL) _ _ _ _ (erased_typing _ _ _ Ty Run)).
Qed.
Lemma reached_support m st : [] ∣ [] ⊢FPLc m : TObs -> run (start m) st ->
  active st /\ understood st.
Proof.
  intros Ty R; induction R as [|p q R IH E].
  - split; [unfold active; cbn [program start];rewrite (proj2 no_surface_names _ _ _ _ Ty eq_refl); apply incl_refl
           |intros i a []].
  - apply (support_move _ _ E (reached_scope _ _ Ty R) (proj1 IH) (proj2 IH)).
Qed.

Lemma step_keys st q : move st q -> good_keys (registry st) -> good_keys (registry q).
Proof.
  intros (op & guard & transition & valid) keys;destruct transition;try subst p;
    exact keys || apply good_push,keys.
Qed.
Lemma reached_keys m st : run (start m) st -> good_keys (registry st).
Proof. induction 1; [apply good_empty|eapply step_keys;eassumption]. Qed.
