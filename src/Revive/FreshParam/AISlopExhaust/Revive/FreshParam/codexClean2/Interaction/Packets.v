(* One public command comprises an exchange with the encoder, followed
   on an ordinary return by an exchange with the decoder. The body and
   the payload stay within the invocation where they have type X. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam.codexClean2.Interaction Require Export Closed.
From Revive.FreshParam.codexClean2.Target Require Encoding.
Import ListNotations.

Inductive command :=
| create (fresh : nat)
| miss (src dst : nat)
| pull (src dst fresh : nat)
| push (src fresh : nat)
| take (src : nat)
| deliver (src dst : nat).

Definition word op (tail : tape) :=
  let send p t := mark 1 :: mark p :: t in
  let recv p r t := send p (answer false :: mark 2 :: mark r :: t) in
  match op with
  | create q => mark 0 :: supply q :: tail
  | miss p r => recv p r (answer false :: tail)
  | pull p r q => recv p r (answer true :: answer true :: supply q :: tail)
  | push p q => send p (answer true :: answer true :: supply q :: tail)
  | take p => send p (answer true :: answer false :: tail)
  | deliver p r => recv p r (answer true :: answer false :: tail)
  end.

Fixpoint encode ops := match ops with [] => [] | op :: rest => word op (encode rest) end.

Record key := Key { birth : nat; home : list uv; body : uc; id : nat; outgoing : uv; incoming : uv }.
Definition closure d := frame (birth d) (home d) (client (body d)).
Definition value d := dict (closure d) (id d) (outgoing d) (incoming d).
Definition rearm d q out saved := usubst1 (body d) (dict (closure d) q out saved).
Definition newborn k b p := usubst1 b (dict (frame p k (client b)) p blank_out blank_in).
Definition cast src dst x yes no := Encoding.request (value dst) (Encoding.packet (value src) x) yes no.

Definition action op src dst k x yes no s o : Prop :=
  match op with
  | create _ => False
  | miss p r => p = id src /\ r = id dst /\ observes s (plug k no) o
  | pull p r q => p = id src /\ r = id dst /\
      observes s (plug (home dst) (rearm dst q (take_after k (client yes)) blank_in)) o
  | push p q => p = id src /\ observes s (plug (home src) (rearm src q blank_out (represent x))) o
  | take p => p = id src /\ observes s (plug k (Machine.call (outgoing src) x)) o
  | deliver p r => p = id src /\ r = id dst /\ observes s (plug k (UApp (UForce (incoming dst)) (client yes))) o
  end.

Definition allocate_action op k b s o : Prop :=
  match op with create p => observes s (plug k (newborn k b p)) o | _ => False end.

Lemma apply_client k b x s o :
  observes s (plug k (Machine.call (client b) x)) o <-> observes s (plug k (usubst1 b x)) o.
Proof. unfold client. now rewrite app_force, app_beta. Qed.

Lemma new_iff k b s o : observes s (plug k (Encoding.fresh actual b)) o <->
  run (assert_mark 0 (read (fun p => resume k (newborn k b p)))) s o.
Proof.
  unfold Encoding.fresh; fold (client b); fold Machine.call.
  rewrite (create_dialogue k (client b) s o). destruct s as [|[n|n|a] s]; cbn [run]; try reflexivity.
  destruct s as [|[i|i|a] s]; cbn [run]; try reflexivity.
  unfold install, newborn; rewrite apply_client; reflexivity.
Qed.

Lemma new_word op k b s o : observes (word op s) (plug k (Encoding.fresh actual b)) o <->
  allocate_action op k b s o.
Proof. rewrite new_iff. destruct op; cbn [word run allocate_action]; intuition discriminate. Qed.

Definition after_send dst yes no := client (Encoding.body (value dst) (client yes) (UThunk no)).

Lemma invoke_sender src dst x yes no k s o :
  observes s (plug k (cast src dst x yes no)) o <->
  observes s (plug k (UApp (Machine.call (sender (closure src) (id src) (outgoing src) (incoming src)) x)
                         (after_send dst yes no))) o.
Proof.
  unfold cast, Encoding.request, Encoding.inspect, Encoding.packet, Encoding.call, value at 1, dict.
  rewrite (pure_step _ _ (plug_step k _ _ (US_App _ _ _ (US_Force _)))).
  rewrite (pure_step _ _ (plug_step k _ _ (US_App _ _ _ (US_RecProd _ _ _)))).
  unfold usubst2, Encoding.up2. cbn [subst_uc subst_uv scons]. rewrite renSubst_uv.
  match goal with |- context [subst_uv ?f x] =>
    replace (subst_uv f x) with x by (symmetry; apply idSubst_uv; reflexivity) end.
  reflexivity.
Qed.

Lemma decode_pair enc dec src yes no k s o :
  observes s (plug k (Machine.call (client (Encoding.body (UPair enc dec) yes no)) src)) o <->
  observes s (plug k (decode dec src yes no)) o.
Proof.
  rewrite apply_client.
  unfold usubst1, Encoding.body, Encoding.call3, Encoding.call2, Encoding.call, Encoding.up3.
  cbn [subst_uc subst_uv ren_uv scons]. rewrite (pure_step _ _ (plug_step k _ _ (US_RecProd _ _ _))).
  unfold usubst2. cbn [subst_uc subst_uv scons]. rewrite !renSubst_uv, !substSubst_uv. asimpl.
  replace (subst_uv _ yes) with yes by (symmetry; apply idSubst_uv; reflexivity).
  replace (subst_uv _ no) with no by (symmetry; apply idSubst_uv; reflexivity). reflexivity.
Qed.

Lemma invoke_receiver src dst yes no k s o :
  observes s (plug k (Machine.call (after_send dst yes no) (label (id src)))) o <->
  observes s (plug k (decode (receiver (closure dst) (id dst) (outgoing dst) (incoming dst))
                        (label (id src)) (client yes) (UThunk no))) o.
Proof. apply decode_pair. Qed.

Definition cast_tree src dst k x yes no :=
  let sent := assert_mark 2 (assert_mark (id dst)
    (decide (resume k no)
       (decide (resume k (UApp (UForce (incoming dst)) (client yes)))
         (read (fun q => resume (home dst) (rearm dst q (take_after k (client yes)) blank_in)))))) in
  assert_mark 1 (assert_mark (id src)
    (decide sent
       (decide (resume k (Machine.call (outgoing src) x))
         (read (fun q => resume (home src) (rearm src q blank_out (represent x))))))).

Lemma after_send_iff src dst k yes no s o :
  observes s (plug k (Machine.call (after_send dst yes no) (label (id src)))) o <->
  run (assert_mark 2 (assert_mark (id dst)
    (decide (resume k no)
       (decide (resume k (UApp (UForce (incoming dst)) (client yes)))
         (read (fun q => resume (home dst) (rearm dst q (take_after k (client yes)) blank_in))))))) s o.
Proof.
  rewrite invoke_receiver.
  rewrite (receive_dialogue (birth dst) (home dst) (client (body dst)) (id dst)
            (outgoing dst) (incoming dst) (id src) (client yes) (UThunk no) k s o).
  unfold receiving. destruct s as [|[n|n|b] s]; cbn [run]; try reflexivity.
  destruct s as [|[n'|n'|b'] s]; cbn [run]; try reflexivity.
  destruct s as [|[v|v|[]] s]; cbn [run]; try reflexivity; [|rewrite force_thunk; reflexivity].
  destruct s as [|[w|w|[]] s]; cbn [run]; try reflexivity.
  destruct s as [|[q|q|[]] s]; cbn [run]; try reflexivity.
  unfold rearm, closure; rewrite apply_client; reflexivity.
Qed.

Theorem cast_iff src dst k x yes no s o : observes s (plug k (cast src dst x yes no)) o <->
  run (cast_tree src dst k x yes no) s o.
Proof.
  rewrite invoke_sender.
  rewrite (send_dialogue (birth src) (home src) (client (body src)) (id src) (outgoing src)
            (incoming src) x (after_send dst yes no) k s o).
  unfold sending, cast_tree. destruct s as [|[n|n|b] s]; cbn [run]; try reflexivity.
  destruct s as [|[n'|n'|b'] s]; cbn [run]; try reflexivity.
  destruct s as [|[v|v|[]] s]; cbn [run]; try reflexivity.
  - destruct s as [|[w|w|[]] s]; cbn [run]; try reflexivity.
    destruct s as [|[q|q|[]] s]; cbn [run]; try reflexivity.
    unfold rearm, closure; rewrite apply_client; reflexivity.
  - rewrite (after_send_iff src dst k yes no s o); reflexivity.
Qed.

Theorem cast_word op src dst k x yes no s o :
  observes (word op s) (plug k (cast src dst x yes no)) o <->
  action op src dst k x yes no s o.
Proof.
  rewrite cast_iff. destruct op; cbn [action word run cast_tree]; intuition congruence.
Qed.

Lemma new_empty k b o : ~ observes [] (plug k (Encoding.fresh actual b)) o.
Proof. rewrite new_iff; exact (fun h => h). Qed.
Lemma cast_empty src dst k x yes no o : ~ observes [] (plug k (cast src dst x yes no)) o.
Proof. rewrite cast_iff; exact (fun h => h). Qed.
