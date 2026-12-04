(* Each native entry describes its compiled value by one equation. Reading
   this equation recovers the allocating continuation and, when present,
   the captured payload or receiver. An allocation changes the table at
   exactly one fresh label, so every earlier equation remains valid. *)
From Stdlib Require Import List Lia PeanoNat Arith.Cantor.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Machine Bidirectional.
From Revive.FreshParam.codexClean2.Interaction Require Import Methods.
From Revive.FreshParam.codexClean2.Target Require Export Captures.
Import ListNotations.

Definition names := nat -> uv.
Definition initial_names : names := fun _ => UTru.
Definition write (f:names) p v : names := fun i => if i =? p then v else f i.
Definition code f := Encoding.computation actual f.
Definition val f := Encoding.value actual f.
Definition frames f := spine actual f.
Definition owner f birth c := Methods.frame birth (frames f (before_new c))
  (client (code f (Machine.body c))).
Definition outbox f ticket := match ticket with
  | waiting t => take_after (frames f (before_cast t)) (client (code f (success t)))
  | _ => blank_out end.
Definition inbox f ticket := match ticket with
  | carrying t => represent (val f (payload t))
  | _ => blank_in end.
Definition install f p c :=
  dict (owner f p (born c)) p (outbox f (armed c)) (inbox f (armed c)).
(* An entry refers to older entries only. The value generated at its original
   allocation is definitionally independent of the unused first label slot
   in the allocation's closure. Thus the current identifier suffices here. *)
Fixpoint compiled d := match d with
 | [] => initial_names
 | (p,c)::older => let f:=compiled older in write f p (install f p c)
 end.
Definition encode st := code (compiled (registry st)) (program st).
Definition recorded d (f:names) := forall p c, In (p,c) d -> f p=install f p c.
Definition closed_names (f:names) := forall p, closedV (f p).

Lemma write_at f p v : write f p v p = v.
Proof. unfold write; now rewrite Nat.eqb_refl. Qed.
Lemma write_else f p v i : i <> p -> write f p v i = f i.
Proof. intro E. unfold write;apply Nat.eqb_neq in E;now rewrite E. Qed.
Lemma fresh_serial d (p:nat) : good_keys d -> ~ In (physical p (length d)) (keys (d:table)).
Proof.
  intros D I. pose proof (proj1 (good_push p d (Cell (Creation 0 [] [] TBool Err) idle) D)) as N.
  inversion N; contradiction.
Qed.
Lemma preserves_names f p v d : ~ In p d -> agree_on d f (write f p v).
Proof. intros fresh i old; symmetry;apply write_else;congruence. Qed.
Lemma closed_write f p v : closed_names f -> closedV v -> closed_names (write f p v).
Proof. intros F V i;unfold write;destruct (i=?p);auto. Qed.

Lemma restrict_agreement K L f g : incl K L -> agree_on L f g -> agree_on K f g.
Proof. intros subset agree i x;apply agree,subset,x. Qed.
Lemma val_agrees K f g x : agree_on K f g -> incl (labelsV x) K -> val f x = val g x.
Proof. intros A S; apply (proj1 (names_ext actual _ _)),(restrict_agreement _ _ _ _ S A). Qed.
Lemma code_agrees K f g m : agree_on K f g -> incl (labelsC m) K -> code f m = code g m.
Proof. intros A S; apply (proj2 (names_ext actual _ _)),(restrict_agreement _ _ _ _ S A). Qed.
Lemma frames_agree K f g k : agree_on K f g -> incl (frame_labels k) K -> frames f k = frames g k.
Proof. intros A S; apply spine_agrees,(restrict_agreement _ _ _ _ S A). Qed.

Lemma owner_agrees K f g c birth : agree_on K f g -> allocation_live K c ->
  owner f birth c = owner g birth c.
Proof.
  intros A [_ Args B _ _]; unfold owner.
  rewrite (frames_agree _ _ _ _ A Args),(code_agrees _ _ _ (Machine.body c) A B);reflexivity.
Qed.
Lemma outbox_agrees K f g t : agree_on K f g -> ticket_live K t -> outbox f t = outbox g t.
Proof.
  intros A T; destruct t as [|t|t]; cbn;try reflexivity.
  destruct (cast_names _ _ T) as (_ & _ & _ & Y & _).
  rewrite (frames_agree _ _ _ _ A (stack_support _ _ _ T)),(code_agrees _ _ _ _ A Y);reflexivity.
Qed.
Lemma inbox_agrees K f g t : agree_on K f g -> ticket_live K t -> inbox f t = inbox g t.
Proof.
  intros A T; destruct t as [|t|t]; cbn;try reflexivity.
  destruct (cast_names _ _ T) as (_ & _ & X & _).
  rewrite (val_agrees _ _ _ _ A X);reflexivity.
Qed.
Lemma install_agrees K f g p c : agree_on K f g -> cell_live K c ->
  install f p c = install g p c.
Proof.
  intros A [B T]. unfold install.
  rewrite (owner_agrees _ _ _ _ _ A B),(outbox_agrees _ _ _ _ A T),(inbox_agrees _ _ _ _ A T).
  reflexivity.
Qed.

Lemma record_fresh d st f p c :
  registry st = d -> understood st -> ~ In p (keys d) -> recorded d f -> cell_live (keys d) c ->
  recorded ((p,c)::d) (write f p (install f p c)).
Proof.
  intros <- old fresh table C i a [pair|inside].
  - injection pair as <- <-. rewrite write_at.
    eapply install_agrees;[apply preserves_names,fresh|exact C].
  - pose proof (table _ _ inside) as H.
    rewrite write_else; [rewrite H|].
    + eapply install_agrees;[apply preserves_names,fresh|apply (old i a inside)].
    + intro E;subst i;apply fresh. apply (in_map fst) in inside;exact inside.
Qed.

Lemma allocate_body f g c p : closedV actual -> closed_names g ->
  frames f (before_new c) = frames g (before_new c) ->
  code f (Machine.body c) = code g (Machine.body c) ->
  Forall strict (before_new c) ->
  plug (frames f (before_new c)) (usubst1 (code f (Machine.body c)) (g p)) = code g (give c p).
Proof.
  intros A G -> -> S. unfold code,give; rewrite plug_spine by exact S.
  rewrite (subst_one _ _ A G);reflexivity.
Qed.

Lemma resumed_body f t x : closedV actual -> closed_names f -> Forall strict (before_cast t) ->
  plug (frames f (before_cast t)) (usubst1 (code f (success t)) (val f x)) = code f (Machine.resume t x).
Proof.
  intros A F S. unfold code,Machine.resume; rewrite plug_spine by exact S;now rewrite (subst_one _ _ A F).
Qed.

Lemma recorded_empty : recorded [] initial_names.
Proof. intros p c []. Qed.
Lemma closed_empty : closed_names initial_names.
Proof. intros p σ;reflexivity. Qed.
