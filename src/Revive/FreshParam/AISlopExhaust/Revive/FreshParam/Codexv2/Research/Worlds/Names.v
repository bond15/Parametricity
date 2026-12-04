(* The same registered allocation supplies a name at every selected
   coordinate. A cast succeeds in all coordinates or fails in all of them.
   A successful cast discloses exactly the saved relation one inspection
   later, including after duplication of just one endpoint. *)
From Stdlib Require Import List PeanoNat Lia.
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs.
Import ListNotations.

Definition active {I:Set} (m:I->option vty) := forall i,exists A,m i=Some A.
Inductive member {n I} : world n I -> (I->nat) -> label n I -> Prop :=
| latest w m d a : active m -> (forall i,a i=length(heap w i)) -> member (extend w m d) a d
| prior w m d a e : member w a e -> member (extend w m d) a e.

Lemma member_live n I (w:world n I) a d : member w a d -> forall i,a i<length (heap w i).
Proof.
 induction 1;intros i;cbn.
 - destruct (H i) as [A E];rewrite H0,E,length_app;cbn;lia.
 - destruct (m i);[rewrite length_app;cbn;specialize (IHmember i);lia|apply IHmember].
Qed.
Lemma member_natural n (I J:Set) (f:J->I) w a d :
 member w a d -> member (pull n f w) (compose a f) (pull_label n f d).
Proof.
 induction 1.
 - rewrite pull_new;apply latest.
   + intro j;exact (H (f j)).
   + intro j;rewrite heap_pull;apply H0.
 - rewrite pull_new;apply prior,IHmember.
Qed.
Lemma member_lower n I (w:world (S n) I) a d :
 member w a d -> member (lower n w) a (fst d).
Proof.
 intros H;induction H.
 - apply latest;[assumption|];intro i;rewrite heap_lower;apply H0.
 - apply prior,IHmember.
Qed.
Lemma member_future n I (w v:world n I) a d :
 future w v -> member w a d -> member v a d.
Proof. intros (extra & ->) H;induction extra as [|[m r] e IH];[exact H|apply prior,IH]. Qed.
Lemma member_apart n I (w:world n I) a b d e : member w a d -> member w b e ->
 (d=e /\ forall i,a i=b i) \/ (forall i,a i<>b i).
Proof.
 intros H;revert b e;induction H;intros b other HB;inversion HB;subst.
 - left;split;[reflexivity|];intro i;congruence.
 - right;intro i;rewrite H0;match goal with E:member _ b other |- _=>specialize (member_live _ _ _ _ _ E i);lia end.
 - right;intro i;match goal with E:forall i, b i=length _ |- _=>rewrite E end;specialize (member_live _ _ _ _ _ H i);lia.
 - apply IHmember;assumption.
Qed.

Fixpoint describes n {I} : label n I -> @family vl I -> Prop :=
 match n return label n I->family I->Prop with
 | 0=>fun _ _=>True
 | S k=>fun d R=>describes k (fst d) R /\
       forall (J:Set)(f:J->I) w p,(snd d J f w p <->R k J f w p)
 end.
Lemma save_describes n I (R:@family vl I) : describes n (save n R) R.
Proof. induction n;[exact Logic.I|split;[exact IHn|reflexivity]]. Qed.
Lemma describes_natural n (I J:Set) (f:J->I) d R : describes n d R ->
 describes n (pull_label n f d) (along f R).
Proof.
 induction n as [|n IH];intros D;[exact Logic.I|];destruct D as [L K].
 split;[apply IH,L|]. intros T u w x;exact (K T (compose f u) w x).
Qed.
Definition key {I}(R:@family vl I) : family I := fun n J f w ks=>
 exists a d,member w a d /\ (forall i,ks i=VName(a i)) /\ describes n d (along f R).
Lemma key_natural I (R:@family vl I) : natural (key R).
Proof.
 intros n J f w ks (a & d & H & D & T) K g.
 exists (compose a g),(pull_label n g d);split;[apply member_natural,H|].
 split;[intro i;apply D|apply (describes_natural _ _ _ _ _ _ T)].
Qed.
Lemma key_persistent I (R:@family vl I) : persistent (key R).
Proof. intros n J f w u ks F (a & d & H & D & T);exists a,d;repeat split;auto;eapply member_future;eassumption. Qed.
Lemma key_down I (R:@family vl I) : downward (key R).
Proof. intros n J f w ks (a & d & H & D & [T _]);exists a,(fst d);repeat split;auto using member_lower. Qed.
Theorem allocated_keys n I (w:world n I) A (R:@family vl I) :
 key R n I identifier (allocate n I w A R) (fun i=>VName(length(heap w i))).
Proof. exists (fun i=>length(heap w i)),(save n R);split;[apply latest;[intro i;eexists;reflexivity|reflexivity]|].
 split;[reflexivity|apply save_describes]. Qed.

Definition inspects n {I} (R:@family vl I) : world n I->(I->vl)->Prop :=
 match n return world n I->(I->vl)->Prop with
 | 0=>fun _ _=>True
 | S k=>fun w p=>R k I identifier (lower k w) p
 end.
Definition sums (I:Set) : @family vl I := fun n J f w xs=>
 exists (R:@family vl J) ks p,natural R /\ persistent R /\ downward R /\ key R n J identifier w ks /\
   (forall i,xs i=VInj(ks i)(p i)) /\ inspects n R w p.
Lemma inject I (R:@family vl I) : natural R -> persistent R -> downward R ->
 forall n J f w ks p,key R n J f w ks -> R n J f w p ->
 sums I n J f w (fun i=>VInj(ks i)(p i)).
Proof.
 intros N P D n J f w ks p K X. exists (along f R),ks,p.
 split;[apply along_natural,N|]. split;[exact (fun i S g=>P i S (compose f g))|].
 split;[exact (fun i S g=>D i S (compose f g))|]. split;[exact K|]. split;[reflexivity|].
 destruct n;[exact Logic.I|apply D,X].
Qed.

Theorem cast n I (R:@family vl I) J f w ks xs : key R (S n) J f w ks -> sums I (S n) J f w xs ->
 exists a b p, (forall i,ks i=VName(a i) /\ xs i=VInj(VName(b i))(p i)) /\
   (((forall i,a i=b i) /\ R n J f (lower n w) p) \/ (forall i,a i<>b i)).
Proof.
 intros (a & d & A & K & [_ DR]) (Q & ls & p & _ & _ & _ & (b & e & B & L & [_ DQ]) & X & H).
 exists a,b,p;split;[intro i;rewrite K,X,L;auto|].
 destruct (member_apart _ _ _ _ _ _ _ A B) as [[-> S]|N];[left|right;exact N].
 split;[exact S|];apply (DR J identifier),(DQ J identifier),H.
Qed.
Print Assumptions cast.

Lemma sums_natural I : natural (sums I).
Proof.
 intros n J f w x (R & k & p & N & P & D & K & X & H) T g.
 exists (along g R),(compose k g),(compose p g).
 split;[apply along_natural,N|]. split;[exact (fun i S l=>P i S (compose g l))|].
 split;[exact (fun i S l=>D i S (compose g l))|]. split;[exact (key_natural J R n J identifier _ _ K T g)|].
 split;[intro t;apply X|].
 destruct n as [|n];[exact Logic.I|]. cbn [inspects] in *. rewrite pull_lower.
 exact (N n J identifier _ _ H T g).
Qed.
Lemma lower_future n I (w u:world (S n) I) : future w u -> future (lower n w) (lower n u).
Proof. intros (a & ->);exists (lower n a);apply map_app. Qed.
Lemma sums_persistent I : persistent (sums I).
Proof.
 intros n J f w u x F (R & k & p & N & P & D & K & X & H).
 exists R,k,p;split;[exact N|];split;[exact P|];split;[exact D|];split;[eapply key_persistent;eassumption|].
 split;[exact X|];destruct n as [|n];[exact Logic.I|];eapply P;[apply lower_future,F|exact H].
Qed.
Lemma sums_down I : downward (sums I).
Proof.
 intros n J f w x (R & k & p & N & P & D & K & X & H).
 exists R,k,p;split;[exact N|];split;[exact P|];split;[exact D|];split;[apply key_down,K|].
 split;[exact X|];destruct n as [|n];[exact Logic.I|];apply D,H.
Qed.
