(* The observer remembers exactly the public part of each saved method.
   This gives a simulation in both directions, one exchange at a time. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import Erase OblTests.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Addresses Machine Bidirectional.
From Revive.FreshParam.codexClean2.Target Require Import Operational.
From Revive.FreshParam.codexClean2.Interaction Require Import Handler Protocol Certification.
From Revive.FreshParam.codexClean2.Rendezvous Require Import Journal.
From Revive.FreshParam.codexClean.Logic.Pull Require Completeness.
From Revive.FreshParam.codexClean2.Rendezvous Require Export Runtime.
Import ListNotations.

Definition saved_at (entry:nat*cell) := let '(p,c):=entry in
 match armed c with
 | idle=>[] | carrying t=>[Saved value_side p (checked_at t)]
 | waiting t=>[Saved receiver_side p (checked_at t)]
 end.
Definition memory_of st := Memory (view st) (flat_map saved_at (registry st)).

Lemma saved_pending st h p x :
 In (Saved h p x) (available (memory_of st)) <-> pending h p x st.
Proof.
 cbn [memory_of available]. rewrite in_flat_map. split.
 - intros ([q [c [|t|t]]] & entry & which);cbn in which;try contradiction;
   destruct which as [E|[]];injection E as <- <- <-;exists c,t;auto.
 - intros (c & t & entry & <-). exists (p,Cell c (save_at h t)).
   split;[exact entry|destruct h;left;reflexivity].
Qed.

Definition remember_offer op at_point old := match op with
 | Label.push _ p => Saved value_side p at_point :: old
 | Label.pull _ _ p => Saved receiver_side p at_point :: old
 | _=>old end.

Lemma memory_after st op q : performs st op q ->
 memory_of q=Memory (view q) (remember_offer op (position (view st)) (available (memory_of st))).
Proof.
 intros (a & idle & G & step & permitted);unfold memory_of at 1;f_equal. pose proof (empty_unchanged _ _ _ idle eq_refl) as E.
 rewrite (same_view _ _ E). cbn [memory_of available];rewrite (proj1 E).
 inversion step;reflexivity.
Qed.

(* A guessed operation witnesses an answer only if the program emits its marks,
   the handler accepts its identifiers, and a resumed party has the recorded
   inspection number. These are the premises consumed by read_one below. *)
Lemma decode_round st h pre z : good_keys(registry st) -> offer(memory_of st) h -> read h pre=Some(z,[]) ->
 exists op,pre=wire op [] /\ permitted st op /\ forall q,performs st op q -> memory_of q=z.
Proof.
 intros keys choice R;destruct choice as [| |side|[side p old] present clock_ok];
   unfold fresh,failed_cast,save,resume in R;apply update_read in R.
 - destruct R as ([] & E & <-);apply make_spec in E.
   exists(Label.create(next_key(view st)));split;[exact E|split].
   + unfold permitted,next_key;now rewrite view_size.
   + intros q step;rewrite (memory_after _ _ _ step),(proj2(performs_new _ _ _ step));reflexivity.
 - destruct R as ([] & E & <-);apply decline_spec in E as (s&r&neg&->).
   exists(Label.miss s r);split;[reflexivity|split;[exact neg|]].
   intros q step;rewrite (memory_after _ _ _ step),(proj2(performs_miss _ _ _ _ step));reflexivity.
 - destruct R as ([p x] & E & <-). apply enter_spec in E as (s&r&b&B&->&->&->).
   eexists;split;[reflexivity|split].
   + destruct side;cbn [open_side source permitted memory_of current];f_equal;apply view_size.
   + intros q step;rewrite (memory_after _ _ _ step).
     destruct(performs_open side _ _ _ _ _ keys step) as (b'&known&fresh&position&_).
     change(birth_of(source side s r)(births(view st))=Some b) in B;rewrite B in known;injection known as <-.
     rewrite position;destruct side;reflexivity.
 - destruct R as ([] & E & <-);apply return_spec in E as (again&->).
   apply saved_pending in present. eexists;split;[reflexivity|split].
   + destruct side;apply(pending_ready _ _ old st present);symmetry;exact clock_ok.
   + intros q step;rewrite (memory_after _ _ _ step),(proj2(performs_close side _ _ _ _ _ keys present step)).
     destruct side;reflexivity.
Qed.

Lemma close_pending h p s st q : performs st (close_side h p s) q ->
 exists x, pending h p x st /\ tick x=tick (position (view st)).
Proof.
 intros (a & silent & K & act & guard).
 destruct (empty_unchanged _ _ _ silent eq_refl) as [entries [clock_eq _]].
 assert (ready:armed_at h p a).
 { destruct h;inversion act;subst;unfold armed_at;cbn [save_at registry clock];eauto. }
 destruct ready as (c & t & entry & time).
 exists (checked_at t);split;[exists c,t;rewrite entries;auto|].
 change (inspected t=clock st);congruence.
Qed.

(* The six concrete packet forms are allocation, mismatch, and saving or
   resuming either party. Both parties use the same handler specification. *)
Lemma packet_cases (P:Label.packet->Prop) :
 (forall p,P(Label.create p)) -> (forall s r,P(Label.miss s r)) ->
 (forall side s r p,P(open_side side s r p)) ->
 (forall side p s,P(close_side side p s)) -> forall op,P op.
Proof.
 intros create miss open close [p|s r|s r p|s p|s|s r];eauto;
 [exact(open receiver_side s r p)|exact(open value_side s s p)|
  exact(close receiver_side s s)|exact(close value_side r s)].
Qed.

Lemma enable_round st op q : good_keys(registry st)->performs st op q->
 exists h, offer(memory_of st) h /\ read h (wire op [])=Some(memory_of q,[]).
Proof.
 intros keys step. enough (choice:exists h z,offer(memory_of st) h /\ read h (wire op [])=Some(z,[])).
 { destruct choice as (h & z & offered & read_h).
   destruct (decode_round _ _ _ _ keys offered read_h) as (p & word & _ & tracks).
   apply unframe in word as [<- _];exists h;rewrite (tracks _ step);auto. }
 induction op as [p|s r|side s r p|side p again] using packet_cases.
 - destruct(performs_new _ _ _ step) as [-> _]. exists (fresh (memory_of st));eexists;split;[constructor|].
   apply update_read;exists tt;split;[apply make_spec;reflexivity|reflexivity].
 - exists (failed_cast (memory_of st));eexists;split;[constructor|].
   apply update_read;exists tt;split;[|reflexivity].
   apply decline_spec;exists s,r;split;[apply(proj1(performs_miss _ _ _ _ step))|reflexivity].
 - destruct(performs_open side s r p st q keys step) as (b&B&->&_).
   exists (save side (memory_of st));eexists;split;[constructor|].
   apply update_read;eexists (_,_);split;[|reflexivity]. apply enter_spec;exists s,r,b;auto.
 - destruct(close_pending side p again st q step) as (t & waiting & clock_ok).
   exists (resume (Saved side p t) (memory_of st));eexists;split.
   + constructor;[apply saved_pending,waiting|exact clock_ok].
   + apply update_read;exists tt;split;[apply return_spec;exists again;reflexivity|reflexivity].
Qed.

Definition implements := Certificate (fun p=>wire p []) offer memory_of (fun st=>good_keys(registry st))
                              permitted performs decode_round enable_round.

Lemma memory_unchanged st q : unchanged st q -> memory_of st=memory_of q.
Proof. intro E;unfold memory_of;rewrite (same_view _ _ E),(proj1 E);reflexivity. Qed.

Lemma path_conversation st w last : Path.path st w last -> good_keys (registry st) ->
 conversation (fun _=>True) offer (memory_of st) (feed w []).
Proof.
 induction 1 as [st|st op q w last edge path IH];intro keys.
 - constructor;exact I.
 - pose proof (path_good _ _ _ (Path.one _ _ _ edge) keys) as good.
   destruct op as [p|];[|rewrite (memory_unchanged _ _ (ordinary_unchanged _ _ edge));apply IH,good].
   assert (performed:performs st p q) by (exists st;split;[constructor|exact edge]).
   change (conversation (fun _:memory=>True) offer (memory_of st) (wire p (feed w [])));rewrite <-wire_prefix.
   eapply (communicate implements);[exact keys|exact performed|apply IH,good].
Qed.

Lemma conversation_path main (typed:[] ∣ [] ⊢FPLc main:TObs) o mem log :
 conversation (fun _=>True) offer mem log -> forall st,
 mem=memory_of st -> accessible main st ->
 Machine.observes log (NameTable.encode st) (erc (observation o)) ->
 exists w last, log=feed w [] /\ Path.path st w last /\ program last=observation o.
Proof.
 intros accepted st memory_eq reached run.
 eapply (realize implements (reachable:=accessible main)
    (result:=fun q s=>exists w last, s=feed w [] /\ Path.path q w last /\ program last=observation o)
    (seen:=fun q t=>Machine.observes t (NameTable.encode q) (erc(observation o))))
    with (i:=mem)(t:=log)(c:=st);try assumption.
 - exact (reached_keys main).
 - intros q R seen;destruct(final_path _ typed _ _ R seen) as (d & silent & final);exists [],d;auto.
 - intros q p tail R allowed seen;rewrite wire_prefix in seen;exact(read_one _ typed _ _ _ _ R allowed seen).
 - intros q p next s step (w & last & -> & tail & final);exists(p::w),last;split;[apply wire_prefix|].
   split;[eapply path_cons;eassumption|exact final].
Qed.

Theorem runtime_exact m o : [] ∣ [] ⊢FPLc m:TObs ->
 (Runtime.observes (NameTable.code initial_names m) (erc (observation o)) <->
  exists w last, Path.path (Bidirectional.start m) w last /\ program last=observation o).
Proof.
 intro typed;unfold Runtime.observes;rewrite Protocol.transcript;split.
 - intros (log & allowed & seen);apply rounds_exact in allowed.
   destruct (conversation_path _ typed _ _ _ allowed (Bidirectional.start m) eq_refl (Bidirectional.done _) seen) as (w&last&_&path&final);eauto.
 - intros (w & last & path & result);exists (feed w []);split.
   + apply rounds_exact;exact (path_conversation _ _ _ path good_empty).
   + exact (observed_path _ typed _ _ _ path (Bidirectional.done _) _ result).
Qed.

Theorem ordinary_observation m o : [] ∣ [] ⊢FPLc m:TObs ->
 (Replay.reaches [] m o <-> Runtime.observes (NameTable.code initial_names m) (erc (observation o))).
Proof.
 intro typed;rewrite (Completeness.observation_iff_schedule _ _ typed),(runtime_exact _ _ typed).
 setoid_rewrite Path.run_iff_path;firstorder.
Qed.
