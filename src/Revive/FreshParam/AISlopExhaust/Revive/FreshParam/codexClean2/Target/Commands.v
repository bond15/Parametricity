(* The public certificate authorizes the requested native transition. The
   method determines which sender and receiver the actual program used.
   Agreement on these labels identifies the transition at a cast. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Machine Bidirectional.
From Revive.FreshParam.codexClean2.Interaction Require Import Packets.
From Revive.FreshParam.codexClean2.Target Require Export Installation.
Import ListNotations.

Definition command p := match p with
  | Label.create q => Packets.create q
  | Label.miss s r => Packets.miss s r
  | Label.pull s r q => Packets.pull s r q
  | Label.push s q => Packets.push s q
  | Label.take s => Packets.take s
  | Label.deliver s r => Packets.deliver s r
  end.
Definition events (op:option Label.packet) tail :=
  match op with None => tail | Some p => Packets.word (command p) tail end.
Definition tape_of xs := Packets.encode (map command xs).

Definition key_for f id c := Packets.Key id
  (frames f (before_new (born c))) (NameTable.code f (Machine.body (born c)))
  id (outbox f (armed c)) (inbox f (armed c)).
Definition cast_at f t s r :=
  plug (frames f (before_cast t))
    (Packets.cast (key_for f (Machine.sender t) s) (key_for f (Machine.receiver t) r)
       (val f (payload t)) (NameTable.code f (success t)) (NameTable.code f (failure t))).

Lemma compiled_cast f t s r :
  Forall strict (before_cast t) ->
  f (Machine.sender t) = install f (Machine.sender t) s ->
  f (Machine.receiver t) = install f (Machine.receiver t) r ->
  NameTable.code f (cast_redex t) = cast_at f t s r.
Proof. intros S X Y; rewrite native_cast_code by exact S. rewrite X,Y;reflexivity. Qed.

Definition matches_cast t op : Prop := match op with
  | Label.create _ => False
  | Label.miss s r | Label.pull s r _ | Label.deliver s r => s=Machine.sender t /\ r=Machine.receiver t
  | Label.push s _ | Label.take s => s=Machine.sender t end.
Lemma observe_cast f t sc dc op s o :
 Forall strict (before_cast t) ->
 f (Machine.sender t) = install f (Machine.sender t) sc ->
 f (Machine.receiver t) = install f (Machine.receiver t) dc ->
 (observes (events (Some op) s) (NameTable.code f (cast_redex t)) o <->
   action (command op) (key_for f (Machine.sender t) sc) (key_for f (Machine.receiver t) dc)
     (frames f (before_cast t)) (val f (payload t)) (NameTable.code f (success t))
     (NameTable.code f (failure t)) s o).
Proof. intros S send recv. rewrite (compiled_cast _ _ _ _ S send recv); apply cast_word. Qed.

Lemma active_cast d h L t : let st:=State d h L (cast_redex t) in
  active st -> scopedC 0 (cast_redex t) -> Forall strict (before_cast t) ->
  inspection_live (keys d) t /\ exists sc dc,
    In (Machine.sender t,sc) d /\ In (Machine.receiver t,dc) d.
Proof.
  cbn zeta;intros A C S.
  assert (T:inspection_live (keys d) t) by (apply capture_here;assumption).
  split;[exact T|]. destruct (cast_names _ _ T) as (recv & send & _).
  destruct (lookup_label _ _ send) as [sc H],(lookup_label _ _ recv) as [dc K].
  exists sc,dc;auto.
Qed.

Lemma cast_accepts_command d h L t op tail o :
 let st:=State d h L (cast_redex t) in
 interprets st -> active st -> scopedC 0 (cast_redex t) -> Forall strict (before_cast t) ->
 observes (events (Some op) tail) (encode st) o -> matches_cast t op.
Proof.
  cbn zeta;intros [_ table] A C S.
  destruct(active_cast _ _ _ _ A C S) as (_ & sc & dc & seen & received).
  rewrite (observe_cast _ _ _ _ _ _ _ S (table _ _ seen) (table _ _ received)).
  destruct op; cbn [action command matches_cast key_for id];tauto.
Qed.

Lemma cast_needs_command d h L t o : let st:=State d h L (cast_redex t) in
 interprets st -> active st -> scopedC 0 (cast_redex t) -> Forall strict (before_cast t) ->
 ~ observes [] (encode st) o.
Proof.
 cbn zeta;intros [_ table] A C S.
 destruct(active_cast _ _ _ _ A C S) as (_ & sc & dc & seen & received).
 unfold encode;cbn [registry program] in *.
 rewrite(compiled_cast _ _ _ _ S (table _ _ seen)(table _ _ received));apply cast_empty.
Qed.

Lemma creation_accepts_command f c op tail o :
  Forall strict (before_new c) ->
  observes (events (Some op) tail) (NameTable.code f (create_redex c)) o ->
  exists p, op = Label.create p.
Proof.
  intro C;rewrite native_create_code by exact C. unfold events;rewrite new_word; destruct op; cbn;tauto || eauto.
Qed.

Lemma issued st op z guard : interaction st op z guard -> guard ->
 interprets st -> active st -> understood st -> scopedC 0 (program st) -> good_keys (registry st) ->
 interprets z /\ forall tail o, observes (events op tail) (encode st) o <-> observes tail (encode z) o.
Proof.
  intro edge;destruct edge as [d h L m n O|d c p S|d t S|d t c ticket p S I|d t c ticket p S I|
    d t c u S I|d t c u S I];intros permission represented live table scope fresh;
    cbn [registry program] in scope,fresh |- *.
  all: try lazymatch type of scope with scopedC 0 (cast_redex ?t) =>
    destruct(active_cast _ _ _ _ live scope S) as (snapshot & sc & dc & sc_in & dc_in);
    pose proof (proj2 represented _ _ sc_in) as source;
    pose proof (proj2 represented _ _ dc_in) as destination end.
  - split;[exact represented|]. intros tail o;apply silent_observes;[apply close_actual|apply represented|exact O].
  - subst p;set (p:=physical (length (old_heap c)) (length d)).
    assert (C:cell_live (keys d) (Cell c idle)) by (split;[apply capture_here;assumption|exact I]).
    destruct (install_and_resume _ p _ represented table C (fresh_serial _ _ fresh)) as [F EQ]; cbn [registry born] in EQ.
    split;[exact F|]. intros tail o;rewrite <-EQ. unfold encode;cbn [registry program].
    rewrite native_create_code by exact S;unfold events;rewrite new_word;reflexivity.
  - split;[exact represented|]. intros tail o;unfold encode;cbn [registry program] in *.
    rewrite (observe_cast _ _ _ _ _ _ _ S source destination).
    cbn [action command key_for id]. unfold NameTable.code;rewrite plug_spine by exact S;tauto.
  - assert (E:dc=Cell c ticket) by (eapply map_unique;[apply fresh|exact dc_in|exact I]);subst dc.
    subst p;set(p:=physical (logical (Machine.receiver t)) (length d)).
    assert(C:cell_live (keys d) (Cell c (waiting t))) by (split;[exact(proj1(table _ _ I))|exact snapshot]).
    destruct (install_and_resume _ p _ represented table C (fresh_serial _ _ fresh)) as [F EQ]; cbn [registry born] in EQ.
    split;[exact F|]. intros tail o;rewrite <-EQ;unfold encode;cbn [registry program] in *.
    rewrite (observe_cast _ _ _ _ _ _ _ S source destination);cbn [action command key_for id];split;[tauto|auto].
  - assert (E:sc=Cell c ticket) by (eapply map_unique;[apply fresh|exact sc_in|exact I]);subst sc.
    subst p;set(p:=physical (logical (Machine.sender t)) (length d)).
    assert(C:cell_live (keys d) (Cell c (carrying t))) by (split;[exact(proj1(table _ _ I))|exact snapshot]).
    destruct (install_and_resume _ p _ represented table C (fresh_serial _ _ fresh)) as [F EQ]; cbn [registry born] in EQ.
    split;[exact F|]. intros tail o;rewrite <-EQ;unfold encode;cbn [registry program] in *.
    rewrite (observe_cast _ _ _ _ _ _ _ S source destination);cbn [action command key_for id];split;[tauto|auto].
  - assert (E:sc=Cell c (waiting u)) by (eapply map_unique;[apply fresh|exact sc_in|exact I]);subst sc.
    split;[exact represented|]. intros tail o;unfold encode;cbn [registry program] in *.
    rewrite (observe_cast _ _ _ _ _ _ _ S source destination).
    cbn [action command key_for id outgoing outbox armed]. rewrite reply_saved,apply_client.
    rewrite (resumed_body _ _ _ close_actual (proj1 represented) (stack_strict _ _ _ (proj2(table _ _ I))));tauto.
  - assert (E:dc=Cell c (carrying u)) by (eapply map_unique;[apply fresh|exact dc_in|exact I]);subst dc.
    split;[exact represented|]. intros tail o;unfold encode;cbn [registry program] in *.
    rewrite (observe_cast _ _ _ _ _ _ _ S source destination).
    cbn [action command key_for id incoming inbox armed]. rewrite payload_saved,apply_client.
    rewrite (resumed_body _ _ _ close_actual (proj1 represented) S);tauto.
Qed.
