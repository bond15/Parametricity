(* Different coordinates may have allocated different physical indices.
   Upon duplicating one execution the two copies of its index are equal.
   This property provides the endpoint equality of a native Case type. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint.
Import ListNotations.

Definition parallel {I:Set}{D:Type}(w:layout I D)(i j:I) :=
 Forall (fun c=>fst c i=fst c j) w.
Lemma parallel_heap I D (w:layout I D) i j : parallel w i j->heap w i=heap w j.
Proof. induction w as [|[m l] w IH];intros H;[reflexivity|]. inversion H as [|?? E F];subst.
 cbn in E;cbn [heap];rewrite E,(IH F);reflexivity. Qed.
Lemma member_parallel n I (w:world n I) a d i j :
 member w a d -> parallel w i j -> a i=a j.
Proof. induction 1;intros P;inversion P as [|?? C F];subst.
 - rewrite !H0,(parallel_heap _ _ _ _ _ F);reflexivity.
 - apply IHmember,F.
Qed.
Lemma copies_parallel n J (w:world n J) j : parallel (pull n (@constant bool J j) w) false true.
Proof. induction w as [|[m d] w IH];constructor;[reflexivity|exact IH]. Qed.
Lemma index_key_eq I (R:@family vl I) n J f w j x y :
 at_index (key R) n J f w j x y->x=y.
Proof.
 intros (a & d & A & X & D). pose proof (member_parallel _ _ _ _ _ false true A (copies_parallel _ _ _ j)) as E.
 specialize (X false) as L;specialize (X true) as K;cbn [pair] in L,K;now rewrite L,K,E.
Qed.
Lemma key_pointwise I (R:@family vl I) : pointwise (key R).
Proof. intros n J f w x y E (a & d & A & X & D);exists a,d;split;[exact A|];split;[intro i;rewrite <-E;apply X|exact D]. Qed.
Theorem key_span I (R:@family vl I):span(key R).
Proof.
 split;[split;[apply key_natural|split;[apply key_persistent|apply key_down]]|].
 split;[apply key_pointwise|]. intros n J f w x y K E;eapply key_pointwise;[|exact K].
 intro j;apply (index_key_eq _ _ _ _ _ _ _ _ _ (E j)).
Qed.

Definition dynamic (I:Set) : @family vl I :=fun n J f w xs=>
 exists (R:@family vl J) ks p,span R /\ key R n J identifier w ks /\
  (forall i,xs i=VInj(ks i)(p i)) /\ inspects n R w p.
Definition tag x := match x with VInj k _=>k|_=>VFls end.
Definition payload x := match x with VInj _ v=>v|_=>VFls end.
Lemma dynamic_pointwise I : pointwise(dynamic I).
Proof. intros n J f w x y E (R & ks & p & S & K & X & T);exists R,ks,p;split;[exact S|];split;[exact K|];split;[intro i;rewrite <-E;apply X|exact T]. Qed.
Lemma dynamic_admissible I : admissible(dynamic I).
Proof.
 split.
 - intros n J f w x (R & ks & p & S & K & X & T) L g;exists (along g R),(compose ks g),(compose p g).
   split;[apply span_along,S|]. split;[exact (key_natural _ _ _ _ _ _ _ K L g)|].
   split;[intro i;apply X|];destruct n as [|n];[exact Logic.I|cbn [inspects] in *;rewrite pull_lower].
   apply (proj1(proj1 S) n J identifier _ _ T L g).
 - split.
   + intros n J f w u x F (R & ks & p & S & K & X & T);exists R,ks,p;split;[exact S|].
     split;[eapply key_persistent;eassumption|];split;[exact X|].
     destruct n as [|n];[exact Logic.I|];eapply (proj1(proj2(proj1 S)));[apply lower_future,F|exact T].
   + intros n J f w x (R & ks & p & S & K & X & T);exists R,ks,p;split;[exact S|].
     split;[apply key_down,K|];split;[exact X|].
     destruct n as [|n];[exact Logic.I|apply (proj2(proj2(proj1 S))),T].
Qed.
Lemma dynamic_intro I (R:@family vl I) : span R -> forall n J f w ks p,
 key R n J f w ks -> R n J f w p -> dynamic I n J f w (fun i=>VInj(ks i)(p i)).
Proof.
 intros S n J f w ks p K T;exists (along f R),ks,p;split;[apply span_along,S|].
 split;[exact K|];split;[reflexivity|];destruct n as [|n];[exact Logic.I|apply (proj2(proj2 (proj1 S))),T].
Qed.

Lemma dynamic_cast n I (R:@family vl I) J f w ks xs : key R (S n) J f w ks -> dynamic I (S n) J f w xs ->
 exists a b p,(forall i,ks i=VName(a i) /\ xs i=VInj(VName(b i))(p i)) /\
  (((forall i,a i=b i) /\ R n J f (lower n w) p) \/ (forall i,a i<>b i)).
Proof.
 intros K (Q & ks' & p & [[N [M D]] _] & K' & X & T);eapply cast;[exact K|].
 exists Q,ks',p;repeat split;assumption.
Qed.

Lemma local_packet n J (w:world n J) i (a:J->nat) (d:label n J) (p:vl) y (I:Set)(f:bool->I):
 member w a d ->
 dynamic I n bool f (pull n (constant i) w) (pair (VInj(VName(a i))p) y) ->
 exists (Q:@family vl bool) q,
   y=VInj(VName(a i))q /\ describes n (pull_label n (constant i) d) Q /\
   inspects n Q (pull n (constant i) w) (pair p q).
Proof.
 intros A (Q & ks & ps & S & (b & e & B & K & D) & X & H).
 pose proof (X false) as Left;pose proof (X true) as Right;cbn [pair] in Left,Right.
 rewrite (K false) in Left;injection Left as E P. rewrite (K true) in Right.
 pose proof (member_natural _ _ _ (@constant bool J i) _ _ _ A) as A'.
 destruct (member_apart _ _ _ _ _ _ _ A' B) as [[Eq AB]|N];[|exfalso;apply (N false),E].
 exists Q,(ps true);split;[rewrite Right, <-(AB true);reflexivity|].
 split;[rewrite Eq;exact D|]. destruct n as [|n];[exact Logic.I|].
 apply (proj1(proj2 S) n bool identifier _ ps);[intros [];cbn [pair];congruence|exact H].
Qed.

Theorem dynamic_span I :span(dynamic I).
Proof.
 split;[apply dynamic_admissible|]. split;[apply dynamic_pointwise|].
 intros n J f w x y (R & ks & p & S & (a & d & A & K & D) & X & H) E.
 assert (L:forall i, exists (Q:@family vl bool) q,
    y i=VInj(VName(a i))q /\ describes n (pull_label n (constant i) d) Q /\
    inspects n Q (pull n (constant i) w) (pair (p i) q)).
 { intro i;apply (local_packet n J w i a d (p i) (y i) I (constant(f i)) A).
   specialize (E i);unfold at_index in E;rewrite (X i),(K i) in E;exact E. }
 exists R,ks,(fun i=>payload(y i));split;[exact S|]. split;[exists a,d;auto|].
 split;[intro i;destruct (L i) as (Q & q & Y & _);rewrite Y,K;reflexivity|].
 destruct n as [|n];[exact Logic.I|]. apply (proj2(proj2 S) n J identifier _ p);[exact H|].
 intro i;destruct (L i) as (Q & q & Y & [_ T] & U);rewrite Y;cbn [payload]. unfold at_index;rewrite <-pull_lower.
 apply (proj2 D bool (constant i) _ _). apply (T bool identifier),U.
Qed.
Print Assumptions dynamic_span.
