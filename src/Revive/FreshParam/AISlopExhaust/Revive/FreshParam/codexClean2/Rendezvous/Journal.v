(* A native invocation leaves one immutable cell in the journal. A nested
   replay may add cells. On return the original cell still identifies the
   saved payload or receiver. Ordinary reductions leave this view unchanged. *)
From Stdlib Require Import List PeanoNat.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Addresses Machine Bidirectional.
From Revive.FreshParam.codexClean2.Rendezvous Require Export Monitor.
Import ListNotations.

Definition birth c := Point (created c) (length (old_heap c)).
Definition checked_at t := Point (inspected t) (length (test_heap t)).
Definition point_of st := Point (clock st) (length (heap st)).
Definition journal d := map (fun '(p,c) => (p,birth (born c))) (d:table).
Definition view st := Frontier (point_of st) (journal (registry st)).
Definition save_at h t := match h with value_side => carrying t | receiver_side => waiting t end.
Definition pending h p moment st := exists c t, In (p,Cell c (save_at h t)) (registry st) /\ checked_at t=moment.
Definition armed_at h p st := exists c t, In (p,Cell c (save_at h t)) (registry st) /\ clock st=inspected t.

Lemma view_size st : length (births (view st))=length (registry st).
Proof. apply length_map. Qed.
Lemma state_birth p d c : good_keys d -> In (p,c) d -> birth_of p (journal d)=Some (birth (born c)).
Proof.
  intros [unique _];revert unique;induction d as [|[q x] d IH];[intros _ []|].
  intros unique entry;cbn [journal map birth_of].
  destruct (Nat.eqb_spec p q) as [<-|diff].
  - pose proof (map_unique ((p,x)::d) p _ _ unique entry (or_introl eq_refl)) as ->;reflexivity.
  - destruct entry as [E|I];[congruence|apply IH;[inversion unique;assumption|exact I]].
Qed.
Lemma pending_grows h p x a b : incl (registry a) (registry b) -> pending h p x a -> pending h p x b.
Proof. intros grows (c&t&I&E);exists c,t;split;[apply grows,I|exact E]. Qed.
Lemma pending_ready h p x st : pending h p x st -> clock st=tick x -> armed_at h p st.
Proof. intros (c&t&I&<-). exists c,t;auto. Qed.

Definition permitted st op := match op with
 | Label.create p => p=physical (length (heap st)) (length (registry st))
 | Label.miss s r => logical r<>logical s
 | Label.push s p => p=physical (logical s) (length (registry st))
 | Label.pull s r p => p=physical (logical r) (length (registry st))
 | Label.take s => armed_at receiver_side s st
 | Label.deliver s r => armed_at value_side r st end.

Definition unchanged st q := registry st=registry q /\ clock st=clock q /\ heap st=heap q.
Lemma same_view st q : unchanged st q -> view st=view q.
Proof. intros [D [T H]];unfold view,point_of;now rewrite D,T,H. Qed.
Lemma ordinary_unchanged st q : Path.edge st None q -> unchanged st q.
Proof. intros [G [E H]];inversion E;subst;repeat split. Qed.

Lemma unchanged_refl st : unchanged st st.
Proof. repeat split. Qed.
Lemma unchanged_trans st q last : unchanged st q -> unchanged q last -> unchanged st last.
Proof. intros [A [B C]] [A' [B' C']];repeat split;congruence. Qed.


Lemma empty_unchanged st w q : Path.path st w q -> w=[] -> unchanged st q.
Proof.
  induction 1 as [|st op mid w q edge path IH];[intros;apply unchanged_refl|].
  destruct op;[discriminate|intro E;eapply unchanged_trans;[apply ordinary_unchanged,edge|apply IH,E]].
Qed.
Lemma grows st op q : Path.edge st op q -> incl (registry st) (registry q).
Proof. intros (G & edge & valid);destruct edge;try apply incl_refl;apply incl_tl,incl_refl. Qed.
Lemma new_shape d i c ticket : let p:=physical i (length d) in
 view (State ((p,Cell c ticket)::d) (created c) (old_heap c++[payload_type c]) (give c p)) =
 install_at (view (State d (created c) (old_heap c) (create_redex c))) i (birth c).
Proof.
  cbn zeta;unfold install_at,allocate_at,view,point_of,birth,fresh_point,journal;
    cbn [registry clock heap map births born Monitor.extent tick];rewrite length_app,length_map;cbn.
  now rewrite Nat.add_1_r.
Qed.
Lemma fresh_effect st p q : Path.edge st (Some (Label.create p)) q ->
 let x:=view st in p=physical (Monitor.extent (position x)) (length (births x)) /\
 view q=install_at x (Monitor.extent (position x)) (position x).
Proof.
  intros [G [edge can]];inversion edge;subst;subst p;cbn zeta;rewrite view_size;split;[reflexivity|apply new_shape].
Qed.
Lemma miss_effect st s r q : Path.edge st (Some (Label.miss s r)) q ->
 logical r<>logical s /\ view q=after (position (view st)) (births (view st)).
Proof. intros [G [edge can]];inversion edge;subst;auto. Qed.
Lemma open_effect h s r p st q : good_keys (registry st) ->
 Path.edge st (Some (open_side h s r p)) q -> let x:=view st in let key:=source h s r in
 exists b, birth_of key (births x)=Some b /\ p=physical (logical key) (length (births x)) /\
   view q=install_at x (logical key) b /\ pending h p (position x) q.
Proof.
  intros keys [G [edge can]];destruct h;cbn [open_side source] in *;cbn zeta;
    inversion edge;subst;subst p;rewrite view_size;cbn zeta in *.
  all: eexists;split;[eapply state_birth;[exact keys|eassumption]|split;[reflexivity|split]].
  all: try apply new_shape.
  all: eexists;eexists;split;[now left|reflexivity].
Qed.
Lemma close_effect h p again st q old : good_keys (registry st) -> pending h p old st ->
 Path.edge st (Some (close_side h p again)) q ->
 tick (position (view st))=tick old /\ view q=after (resumed h old (position (view st))) (births (view st)).
Proof.
  intros keys (birth0 & original & entry & <-) (G & edge & can).
  destruct h;cbn [close_side save_at resumed] in *;inversion edge;subst.
  all: match goal with I:In (_,Cell _ _) ?d, J:In (_,Cell _ _) (registry _) |- _ =>
       pose proof (map_unique d _ _ _ (proj1 keys) I J) as eq;injection eq as _ -> end.
  all: split;[exact can|reflexivity].
Qed.

Definition performs st op q := exists ready, Path.path st [] ready /\ Path.edge ready (Some op) q.
Lemma performs_grows st op q : performs st op q -> incl (registry st) (registry q).
Proof. intros (ready & silent & edge);rewrite (proj1 (empty_unchanged _ _ _ silent eq_refl));exact (grows _ _ _ edge). Qed.
Lemma performs_new st p q : performs st (Label.create p) q -> let x:=view st in
 p=physical (Monitor.extent (position x)) (length (births x)) /\
 view q=install_at x (Monitor.extent (position x)) (position x).
Proof. intros (r & U & E);cbn zeta;rewrite (same_view _ _ (empty_unchanged _ _ _ U eq_refl));apply fresh_effect,E. Qed.
Lemma performs_miss st s r q : performs st (Label.miss s r) q ->
 logical r<>logical s /\ view q=after (position (view st)) (births (view st)).
Proof. intros (a & U & E);rewrite (same_view _ _ (empty_unchanged _ _ _ U eq_refl));apply miss_effect with (s:=s) (r:=r),E. Qed.
Lemma performs_open h s r p st q : good_keys (registry st) -> performs st (open_side h s r p) q ->
 let x:=view st in let key:=source h s r in
 exists b, birth_of key (births x)=Some b /\ p=physical (logical key) (length (births x)) /\
   view q=install_at x (logical key) b /\ pending h p (position x) q.
Proof.
  intros good (ready & U & E);cbn zeta;rewrite (same_view _ _ (empty_unchanged _ _ _ U eq_refl));apply open_effect;
    [rewrite <-(proj1 (empty_unchanged _ _ _ U eq_refl));exact good|exact E].
Qed.
Lemma performs_close h p again st q old : good_keys (registry st) -> pending h p old st ->
 performs st (close_side h p again) q ->
 tick (position (view st))=tick old /\ view q=after (resumed h old (position (view st))) (births (view st)).
Proof.
  intros good saved (ready & U & E);rewrite (same_view _ _ (empty_unchanged _ _ _ U eq_refl));eapply close_effect;
    [rewrite <-(proj1 (empty_unchanged _ _ _ U eq_refl));exact good|eapply pending_grows;[rewrite (proj1 (empty_unchanged _ _ _ U eq_refl));apply incl_refl|exact saved]|exact E].
Qed.


Lemma path_cons st p q w last : performs st p q -> Path.path q w last -> Path.path st (p::w) last.
Proof.
  intros (ready & silent & step) rest. change (p::w) with ([]++p::w). eapply Path.append;[exact silent|].
  eapply (Path.advance _ (Some p));eassumption.
Qed.
Lemma path_uncons st w last : Path.path st w last -> forall p tail, w=p::tail ->
  exists q, performs st p q /\ Path.path q tail last.
Proof.
  induction 1 as [|st op q word last E P IH];intros p tail shape;[discriminate|].
  destruct op as [cmd|];cbn in shape.
  - injection shape as -> ->;exists q;split;[exists st;split;[constructor|exact E]|exact P].
  - destruct (IH _ _ shape) as (b & (ready & silent & step) & rest).
    exists b;split;[exists ready;split;[eapply (Path.advance _ None);eassumption|exact step]|exact rest].
Qed.
Lemma path_split st a b last : Path.path st (a++b) last ->
  exists mid, Path.path st a mid /\ Path.path mid b last.
Proof.
  revert st;induction a as [|p a IH];intros st R.
  - exists st;split;[constructor|exact R].
  - destruct (path_uncons _ _ _ R p (a++b) eq_refl) as (q & E & suffix).
    destruct (IH _ suffix) as (mid & first & rest). exists mid;split;[eapply path_cons;eassumption|exact rest].
Qed.
Lemma path_grows st word q : Path.path st word q -> incl (registry st) (registry q).
Proof. induction 1;[apply incl_refl|eapply incl_tran;[eapply grows;exact H|exact IHpath]]. Qed.
Lemma path_good st w q : Path.path st w q -> good_keys (registry st) -> good_keys (registry q).
Proof.
  induction 1 as [st|st op q w last (G & edge & allowed) rest IH];auto.
  intro keys;apply IH;destruct edge;try subst p;exact keys || apply good_push,keys.
Qed.
Lemma perform_good st p q : performs st p q -> good_keys (registry st) -> good_keys (registry q).
Proof. intro step;apply (path_good st [p] q);eapply path_cons;[exact step|constructor]. Qed.
