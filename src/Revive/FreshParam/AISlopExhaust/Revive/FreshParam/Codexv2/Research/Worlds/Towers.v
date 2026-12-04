(* At a compatible infinite world the one-inspection delay disappears. For
   a typed key and a tagged sum, the operational test in every execution is
   the same hit/miss, and a hit returns payloads related at every depth. *)
From Stdlib Require Import List PeanoNat.
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Dynamic.
Import ListNotations.

Record tower (I:Set) := Tower {
 level : forall n,world n I;
 compatible : forall n,lower n (level (S n))=level n
}.
Arguments level {_}.
Arguments compatible {_}.
Definition limit {X I}(R:@family X I)(J:Set)(f:J->I)(w:tower J) xs :=
 forall n,R n J f (level w n) xs.
Definition project {I J:Set}(f:J->I)(w:tower I):tower J.
Proof.
 refine (Tower J (fun n=>pull n f (level w n)) _).
 intro n;rewrite pull_lower,compatible;reflexivity.
Defined.
Definition empty (I:Set):tower I:=Tower I (fun _=>[]) (fun _=>eq_refl).
Definition extend_tower {I:Set}(w:tower I) (A:I->vty)(R:@family vl I):tower I.
Proof.
 refine (Tower I (fun n=>allocate n I (level w n) A R) _).
 intro n;change (extend (lower n (level w (S n))) (fun i=>Some(A i)) (save n R)=extend (level w n) (fun i=>Some(A i)) (save n R));now rewrite compatible.
Defined.
Lemma project_extend (I J:Set)(f:J->I)(w:tower I) A R n :
 level (project f (extend_tower w A R)) n=
 level (extend_tower (project f w) (compose A f) (along f R)) n.
Proof. apply allocate_natural. Qed.
Lemma limit_natural X I (R:@family X I):natural R->forall J f w xs,limit R J f w xs->
 forall (K:Set)(g:K->J),limit R K (compose f g) (project g w) (compose xs g).
Proof. intros N J f w x V K g n;apply (N n J f (level w n) x (V n) K g). Qed.
Lemma tower_heap I (w:tower I) i n : heap (level w n) i=heap (level w 0) i.
Proof. induction n as [|n IH];[reflexivity|];rewrite <-(heap_lower n _ (level w(S n)) i),compatible,IH;reflexivity. Qed.
Lemma fresh_key I (w:tower I) A (R:@family vl I) :
 limit (key R) I identifier (extend_tower w A R) (fun i=>VName(length(heap(level w 0)i))).
Proof.
 intro n;apply (key_pointwise _ _ n I identifier _ (fun i=>VName(length(heap(level w n)i)))).
 - intro i;rewrite tower_heap;reflexivity.
 - apply allocated_keys.
Qed.
Lemma inject_limit I (R:@family vl I):span R->forall J f w ks ps,limit (key R) J f w ks->limit R J f w ps->
 limit (dynamic I) J f w (fun i=>VInj(ks i)(ps i)).
Proof. intros SR J f w ks ps K P n;apply (dynamic_intro I R SR);[apply K|apply P]. Qed.

Definition number v:=match v with VName i=>i|_=>0 end.
Lemma shape n I (R:@family vl I) J f w ks xs:
 key R (S n) J f w ks -> dynamic I (S n) J f w xs ->
 forall i,ks i=VName(number(ks i)) /\ xs i=VInj(VName(number(tag(xs i))))(payload(xs i)).
Proof.
 intros K X i;destruct (dynamic_cast n I R J f w ks xs K X) as (a & b & p & F & _).
 destruct (F i) as [L Z];now rewrite L,Z.
Qed.

Theorem native_cast I (R:@family vl I): pointwise R->forall (J:Set)(chosen:J) f w ks xs,
 limit (key R) J f w ks -> limit (dynamic I) J f w xs ->
 ((forall i,number(ks i)=number(tag(xs i))) /\ limit R J f w (fun i=>payload(xs i))) \/
 (forall i,number(ks i)<>number(tag(xs i))).
Proof.
 intros P J j f w ks xs K X.
 destruct (Nat.eq_dec (number(ks j))(number(tag(xs j)))) as [Hit|Miss].
 - left;split.
   + destruct (dynamic_cast 0 I R J f _ _ _ (K 1)(X 1)) as (a & b & p & F & [[H _]|N]).
     * intro i;destruct (F i) as [L D];rewrite L,D;apply H.
     * destruct (F j) as [L D];rewrite L,D in Hit;contradiction (N j Hit).
   + intro n;destruct (dynamic_cast n I R J f _ _ _ (K (S n))(X (S n))) as (a & b & p & F & [[_ H]|N]).
     * rewrite compatible in H;eapply P;[|exact H];intro i;destruct (F i) as [_ D];now rewrite D.
     * destruct (F j) as [L D];rewrite L,D in Hit;contradiction (N j Hit).
 - right;destruct (dynamic_cast 0 I R J f _ _ _ (K 1)(X 1)) as (a & b & p & F & [[H _]|N]).
   + destruct (F j) as [L D];rewrite L,D in Miss;contradiction (Miss (H j)).
   + intro i;destruct (F i) as [L D];rewrite L,D;apply N.
Qed.
Print Assumptions native_cast.
