(* Allocation records the chosen type family in a new world cell. Matching
   consults that cell one inspection later. Both rules work at every result
   type, including an abstract computation type. *)
From Stdlib Require Import List Lia.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Endpoint Dynamic Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Export Orthogonality.
Import ListNotations.

Lemma silent_step {J:Set} n (u v:world n J) (xs ys:J->cm) i j s t :
  Forall strict s -> Forall strict t ->
  (forall p, step (heap u p) (xs p) (heap v p) (ys p)) ->
  (forall p, cast_cost (xs p)=0) ->
  accepts n v ys i j s t -> accepts n u xs i j s t.
Proof.
  intros S T Step Cost H c Bound o.
  rewrite (after_silent _ _ _ _ (strict_step _ S _ _ _ _ (Step i))
    (eq_trans (strict_cost _ S _) (Cost i)) c o),
    (after_silent _ _ _ _ (strict_step _ T _ _ _ _ (Step j))
    (eq_trans (strict_cost _ T _) (Cost j)) c o). apply H,Bound.
Qed.

Lemma inspection_step {J:Set} n (w:world (S n) J) (xs ys:J->cm) i j s t :
  Forall strict s -> Forall strict t ->
  (forall p, step (heap w p) (xs p) (heap w p) (ys p)) ->
  (forall p,cast_cost (xs p)=1) ->
  accepts n (lower n w) ys i j s t -> accepts (S n) w xs i j s t.
Proof.
  unfold accepts. rewrite !heap_lower. intros S T Step Cost H.
  eapply CastDepth.guard; [apply strict_step;[exact S|apply Step]|
    apply strict_step;[exact T|apply Step]|rewrite strict_cost by exact S;apply Cost|
    rewrite strict_cost by exact T;apply Cost|exact H].
Qed.

Lemma pure_expansion {I J:Set} (R:@family cm I) n (f:J->I) w (xs ys:J->cm) :
  admissible R -> closed R ->
  (forall h p,step h (xs p) h (ys p)) -> (forall p,cast_cost (xs p)=0) ->
  R n J f w ys -> R n J f w xs.
Proof.
  intros AR CR Step Cost H. apply CR. intros K g k u F i j s t S T Test.
  eapply (silent_step _ u u (compose xs g) (compose ys g));[exact S|exact T|intro p;apply Step|intro p;apply Cost|].
  apply (Test k u (access_here _ _) _). exact (related_future _ _ _ _ R _ _ _ _ _ _ _ AR H F).
Qed.

Lemma heap_allocated n (I:Set) (w:world n I) A R i :
  heap (allocate n I w A R) i=heap w i ++ [A i].
Proof. reflexivity. Qed.
Lemma access_allocated n (I:Set) (w:world n I) A R :
  access n w n (allocate n I w A R).
Proof. apply access_extend,access_here. Qed.

Theorem new_related {I J:Set} (P:@family vl I) (R:@family cm I) n (f:J->I) w
  (As:J->vty) (ms:J->cm) :
  closed R ->
  (forall (K:Set) (g:K->J) k u, access n (pull n g w) k u ->
    forall ks, key P k K (compose f g) u ks ->
    R k K (compose f g) u (fun p=>vsubst1 (ms(g p))(ks p))) ->
  R n J f w (fun i=>New (As i) (ms i)).
Proof.
 intros CR Body. apply CR. intros K g k u F i j s t S T Test.
 set (v:=allocate k K u (compose As g) (along (compose f g) P)).
 set (ks:=fun p=>VName(length(heap u p))).
 assert (F':access k u k v) by apply access_allocated.
 assert (Keys:key P k K (compose f g) v ks) by exact (allocated_keys k K u (compose As g) (along (compose f g) P)).
 specialize (Body K g k v (access_trans _ _ _ _ _ _ _ F F') ks Keys).
 eapply (silent_step k u v _ (fun p=>vsubst1(ms(g p))(ks p)) i j s t);
   [exact S|exact T|intro p;apply S_New|reflexivity|].
 apply (Test k v F' _ Body).
Qed.

Theorem match_related {I J:Set} (P:@family vl I) (R:@family cm I) n (f:J->I) w
  (keys packets:J->vl) (yes no:J->cm) :
  closed R -> key P n J f w keys -> dynamic I n J f w packets ->
  (forall (K:Set) (g:K->J) k u, access n (pull n g w) k u ->
    forall xs, P k K (compose f g) u xs ->
    R k K (compose f g) u (fun p=>vsubst1 (yes (g p)) (xs p))) ->
  admissible R -> R n J f w no ->
  R n J f w (fun i=>RecOSum (keys i) (packets i) (yes i) (no i)).
Proof.
 intros CR Keys Packets Yes AR No. apply CR. intros K g [|k] u F i j s t S T Test;[apply zero|].
 pose proof (related_future _ _ _ _ (key P) _ _ _ _ _ _ _
   (proj1 (key_span _ _)) Keys F) as Keys'.
 pose proof (related_future _ _ _ _ (dynamic I) _ _ _ _ _ _ _
   (dynamic_admissible I) Packets F) as Packets'.
 set (v:=lower k u). assert (F':access (Datatypes.S k) u k v) by apply access_lower,access_here.
 destruct (dynamic_cast k I P K (compose f g) u _ _ Keys' Packets')
    as (a & b & xs & Values & [[Hit Payload]|Miss]).
 - specialize (Yes K g k v (access_trans _ _ _ _ _ _ _ F F') xs Payload).
   eapply (inspection_step k u _ (fun p=>vsubst1(yes(g p))(xs p)) i j s t);
     [exact S|exact T| |reflexivity|exact (Test _ _ F' _ Yes)].
   intro p;destruct (Values p) as [Key Packet];unfold compose in *;rewrite Key,Packet,Hit;constructor.
 - eapply (inspection_step k u _ (compose no g) i j s t);
     [exact S|exact T| |reflexivity|].
   + intro p;destruct (Values p) as [Key Packet];unfold compose in *;rewrite Key,Packet;apply S_NoMatch,Miss.
   + apply (Test _ _ F' _). eapply along_access;[exact AR| |exact F'].
     exact (related_future _ _ _ _ R _ _ _ _ _ _ _ AR No F).
Qed.

Print Assumptions new_related.
Print Assumptions match_related.
