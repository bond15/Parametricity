(* Installing a compiled key preserves the equations for older labels. The
   resulting computation is the native allocating continuation with the
   newly installed dictionary substituted for its bound key. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Machine Bidirectional.
From Revive.FreshParam.codexClean2.Interaction Require Import Closed.
From Revive.FreshParam.codexClean2.Target Require Export NameTable.
Import ListNotations.

Definition interprets st := let d:=registry st in closed_names (compiled d) /\ recorded d (compiled d).

Lemma install_closed K f p c : closed_names f -> cell_live K c -> closedV (install f p c).
Proof.
  intros F [B T]; destruct B as [S KS BS Kscope Bscope].
  unfold install,owner. apply close_dict.
  - apply spine_closed; [apply close_actual|exact F|exact Kscope].
  - apply closed_client; [apply close_actual|exact F|exact Bscope].
  - destruct (armed c) as [|t|t]; cbn [outbox] in *; try apply close_blank_out.
    destruct T as [_ _ _ Kscope' Sc].
    apply close_take_after; [apply spine_closed; [apply close_actual|exact F|exact Kscope']|].
    apply closed_client;[apply close_actual|exact F|]. cbn [scopedC scopedV] in Sc;tauto.
  - destruct (armed c) as [|t|t]; cbn [inbox] in *; try apply close_blank_in.
    destruct T as [_ _ _ _ Sc]. apply close_represent,closed_value;[apply close_actual|exact F|].
    cbn [scopedC scopedV] in Sc;tauto.
Qed.

Definition grant f p c :=
  plug (frames f (before_new (born c)))
    (usubst1 (code f (Machine.body (born c))) (install f p c)).

Theorem install_and_resume st p c :
  interprets st -> understood st -> cell_live (keys (registry st)) c ->
  ~ In p (keys (registry st)) ->
  let next:=State ((p,c)::registry st) (created (born c))
     (old_heap (born c)++[payload_type (born c)]) (give (born c) p) in
  interprets next /\ grant (compiled(registry st)) p c=encode next.
Proof.
  intros [F R] Prev Valid fresh;cbn zeta.
  set (f:=compiled(registry st)) in *.
  assert (G:closed_names (write f p (install f p c)))
    by (apply closed_write;[exact F|eapply install_closed;eassumption]).
  split.
  - split;[exact G|eapply record_fresh;[reflexivity|exact Prev|exact fresh|exact R|exact Valid]].
  - unfold encode;cbn [registry compiled program];fold f. unfold grant;rewrite <-(write_at f p (install f p c)) at 1.
    apply allocate_body;[apply close_actual|exact G| | |].
    + eapply frames_agree;[apply preserves_names,fresh|]. apply (stack_support _ _ _ (proj1 Valid)).
    + eapply code_agrees;[apply preserves_names,fresh|]. exact (body_support _ _ _ (proj1 Valid)).
    + exact (stack_strict _ _ _ (proj1 Valid)).
Qed.

Lemma lookup_label (d:table) p : In p (keys d) -> exists c, In (p,c) d.
Proof. unfold keys;rewrite in_map_iff;intros ([q c]&<-&in_table);eauto. Qed.

Lemma native_cast_code f t : Forall strict (before_cast t) ->
 code f (cast_redex t) = plug (frames f (before_cast t))
 (Encoding.request (f (Machine.receiver t)) (packet (f (Machine.sender t)) (val f (payload t)))
       (code f (success t)) (code f (failure t))).
Proof. intro S;unfold code,cast_redex;rewrite plug_spine by exact S;reflexivity. Qed.
Lemma native_create_code f c : Forall strict (before_new c) ->
 code f (create_redex c) = plug (frames f (before_new c)) (fresh actual (code f (Machine.body c))).
Proof. intro S;unfold code,create_redex;rewrite plug_spine by exact S;reflexivity. Qed.

Lemma initial_interpretation m : interprets (Bidirectional.start m).
Proof. split; [apply closed_empty|apply recorded_empty]. Qed.
