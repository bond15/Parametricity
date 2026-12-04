(* A Kripke predicate D on two typed tuples has a concrete span over
   two copies of its parameter set. On a table containing both markers,
   it supplies whole typed tuples x and y, and selects x on the left
   and y on the right. One-sided tables retain their complete domain.
   This construction also works when D relates no values. *)
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Families Reindex Edges Endpoint.
From Revive.FreshParam.codexClean2.Model Require Import EndpointLaws RelatedFixpoints.

Definition predicate (X:Type)(I:Set) := forall n (J:Set), (J->I)->world n J->(J->X)->(J->X)->Prop.
Record stable {X I}(P Q:@family X I)(D:predicate X I) := {
 pred_pull: forall n J f w x y,D n J f w x y->forall (K:Set)(g:K->J),
   D n K (compose f g)(pull n g w)(compose x g)(compose y g);
 pred_access: forall n J f w x y,D n J f w x y->forall k u,access n w k u->D k J f u x y;
 pred_respects: forall n J f w x y x' y',P n J f w x -> Q n J f w y ->
   (forall j,at_index P n J f w j (x j)(x' j))->(forall j,at_index Q n J f w j (y j)(y' j))->
   D n J f w x y->D n J f w x' y'
}.
Arguments pred_pull {_ _ _ _ _} _.
Arguments pred_access {_ _ _ _ _} _.
Arguments pred_respects {_ _ _ _ _} _.
Definition equality {X:Type}{I:Set}(P:@family X I):predicate X I := fun n J f=>equal P n f.
Definition select {X I J}(f:J->bool*I)(x y:J->X) j := if fst(f j) then y j else x j.
Definition witnesses {X:Type}{I J:Set}(P Q:@family X I)(D:predicate X I) n (f:J->bool*I) w z :=
  exists x y,P n J (compose snd f) w x /\ Q n J (compose snd f) w y /\
     D n J (compose snd f) w x y /\ forall j,z j=select f x y j.
Definition pasted {X:Type}{I:Set}(P Q:@family X I)(D:predicate X I): @family X (bool*I)%type :=
 fun n J f w z=>(P n J (compose snd f) w z /\ forall j,fst(f j)=false) \/
   (Q n J (compose snd f) w z /\ forall j,fst(f j)=true) \/ witnesses P Q D n f w z.
Lemma pasted_natural {X I}(P Q:@family X I)(D:predicate X I):
 natural P -> natural Q -> stable P Q D -> natural(pasted P Q D).
Proof.
 intros NP NQ SD n J f w z [[H A]|[[H A]|(x & y & U & V & T & E)]] K g.
 - left;split;[exact (NP n J _ _ z H K g)|intro k;apply A].
 - right;left;split;[exact (NQ n J _ _ z H K g)|intro k;apply A].
 - right;right;exists (compose x g),(compose y g);split;[apply (NP _ _ _ _ _ U _ g)|];split;[apply (NQ _ _ _ _ _ V _ g)|].
   split;[apply (pred_pull SD _ _ _ _ _ _ T _ g)|intro h;apply E].
Qed.
Lemma pasted_future {X I}(P Q:@family X I)(D:predicate X I):
 admissible P -> admissible Q -> stable P Q D ->
 forall n J f w z,pasted P Q D n J f w z -> forall k u,access n w k u->pasted P Q D k J f u z.
Proof.
 intros AP AQ SD n J f w z [[H A]|[[H A]|(x & y & U & V & T & E)]] k u F.
 - left;split;[eapply along_access;eassumption|exact A].
 - right;left;split;[eapply along_access;eassumption|exact A].
 - right;right;exists x,y;split;[eapply along_access;eassumption|];split;[eapply along_access;eassumption|].
   split;[eapply pred_access;eassumption|exact E].
Qed.
Lemma pasted_admissible {X I}(P Q:@family X I)(D:predicate X I):
 admissible P -> admissible Q -> stable P Q D -> admissible(pasted P Q D).
Proof.
 intros AP AQ SD;split;[apply pasted_natural;[apply AP|apply AQ|exact SD]|]. split.
 - intros n J f w u z F H;eapply pasted_future;[exact AP|exact AQ|exact SD|exact H|apply future_access,F].
 - intros n J f w z H;eapply pasted_future;[exact AP|exact AQ|exact SD|exact H|apply access_lower,access_here].
Qed.
Lemma pasted_ext {X I}(P Q:@family X I)(D:predicate X I):
 pointwise P->pointwise Q->pointwise(pasted P Q D).
Proof.
 intros PP PQ n J f w z z' Eq [[H A]|[[H A]|(x & y & U & V & T & E)]].
 - left;split;[eapply PP;eassumption|exact A].
 - right;left;split;[eapply PQ;eassumption|exact A].
 - right;right;exists x,y;repeat split;try assumption;intro j;rewrite <-Eq;apply E.
Qed.

Lemma pasted_side {X I}(P Q:@family X I)(D:predicate X I) n (J:Set)(f:J->bool*I) w x (j:J) b :
 pointwise P ->pointwise Q ->(forall i,fst(f i)=b)->pasted P Q D n J f w x ->
 (if b then Q else P) n J (compose snd f) w x.
Proof.
 intros PP PQ Mono [[U L]|[[V R]|(l & r & U & V & T & E)]];destruct b.
 - pose proof (Mono j);specialize (L j);congruence.
 - exact U.
 - exact V.
 - pose proof (Mono j);specialize (R j);congruence.
 - eapply PQ;[|exact V];intro i;rewrite E;unfold select;rewrite Mono;reflexivity.
 - eapply PP;[|exact U];intro i;rewrite E;unfold select;rewrite Mono;reflexivity.
Qed.
Lemma pasted_coordinate {X I}(P Q:@family X I)(D:predicate X I) n (J:Set)(f:J->bool*I) w j x y:
 pointwise P->pointwise Q->at_index(pasted P Q D) n J f w j x y ->
 at_index (if fst(f j) then Q else P) n J (compose snd f) w j x y.
Proof.
 intros PP PQ H;exact (pasted_side P Q D _ _ _ _ _ false (fst(f j)) PP PQ (fun _=>eq_refl) H).
Qed.
Lemma pasted_span {X I}(P Q:@family X I)(D:predicate X I):
 span P -> span Q -> stable P Q D -> span(pasted P Q D).
Proof.
 intros [AP [PP SatP]][AQ [PQ SatQ]] SD;split;[apply pasted_admissible;assumption|].
 split;[apply pasted_ext;assumption|]. intros n J f w z z' H E.
 assert (At:forall i,at_index (if fst(f i) then Q else P) n J (compose snd f) w i (z i)(z' i))
   by (intro i;exact (pasted_coordinate P Q D _ _ _ _ _ _ _ PP PQ (E i))).
 destruct H as [[U A]|[[V B]|(x & y & U & V & T & Found)]].
 - left;split;[|exact A];eapply SatP;[exact U|]. intro i;specialize (At i);rewrite A in At;exact At.
 - right;left;split;[|exact B];eapply SatQ;[exact V|]. intro i;specialize (At i);rewrite B in At;exact At.
 - right;right.
   set (x':=fun k=>if fst(f k) then x k else z' k).
   set (y':=fun k=>if fst(f k) then z' k else y k).
   assert (EX:forall k,at_index P n J (compose snd f) w k (x k)(x' k)).
   { intro k;unfold x';specialize (At k);pose proof (Found k) as F;unfold select in F;destruct (fst(f k)).
     - exact (index_domain _ _ P (proj1 AP) PP _ _ _ _ _ k U).
     - rewrite <-F;exact At. }
   assert (EY:forall k,at_index Q n J (compose snd f) w k (y k)(y' k)).
   { intro k;unfold y';specialize (At k);pose proof (Found k) as F;unfold select in F;destruct (fst(f k)).
     - rewrite <-F;exact At.
     - exact (index_domain _ _ Q (proj1 AQ) PQ _ _ _ _ _ k V). }
   exists x',y';split;[eapply SatP;eassumption|]. split;[eapply SatQ;eassumption|].
   split;[eapply pred_respects;eassumption|intro k;unfold select,x',y';destruct (fst(f k));reflexivity].
Qed.
Lemma duplicate_witnesses {X I}(P Q:@family X I)(D:predicate X I) n (J:Set)(f:J->I) w x y:
 span P ->span Q ->stable P Q D ->
 witnesses P Q D n (mark f) (pull n duplicates w) (choose x y) ->
 P n J f w x /\ Q n J f w y /\ D n J f w x y.
Proof.
 intros SP SQ SD (xs & ys & U & V & T & E).
 pose proof (pred_pull SD _ _ _ _ _ _ T J (fun j=>(false,j))) as S.
 pose proof (proj1 (proj1 SP) _ _ _ _ _ U J (fun j=>(false,j))) as UL.
 pose proof (proj1 (proj1 SQ) _ _ _ _ _ V J (fun j=>(false,j))) as VL.
 pose proof (proj1 (proj1 SQ) _ _ _ _ _ V J (fun j=>(true,j))) as VR.
 rewrite duplicates_left in S,UL,VL;rewrite pull_compose,pull_identity in VR.
 assert (L:forall j,x j=xs(false,j)) by (intro j;exact (E(false,j))).
 assert (R:forall j,y j=ys(true,j)) by (intro j;exact (E(true,j))).
 split;[eapply(proj1(proj2 SP));[intro j;symmetry;apply L|exact UL]|].
 split;[eapply(proj1(proj2 SQ));[intro j;symmetry;apply R|exact VR]|].
 eapply (pred_respects SD n J f w (fun j=>xs(false,j))(fun j=>ys(false,j)) x y UL VL);[| |exact S].
 - intro j;rewrite L;exact (index_domain _ _ P (proj1(proj1 SP)) (proj1(proj2 SP)) _ _ _ _ _ j UL).
 - intro j;rewrite R;set (g:=fun b:bool=>(b,j)).
   pose proof (proj1(proj1 SQ) _ _ _ _ _ V bool g) as G;rewrite pull_compose in G.
   eapply(proj1(proj2 SQ));[|exact G];intros [];reflexivity.
Qed.
Lemma paste_pair {X I}(P Q:@family X I)(D:predicate X I) n (J:Set)(f:J->I) w x y :
 span P->span Q->stable P Q D->P n J f w x -> Q n J f w y-> D n J f w x y ->
 mixed (pasted P Q D) n f w x y.
Proof.
 intros SP SQ SD U V T;right;right;exists (compose x duplicates),(compose y duplicates).
 split;[exact(proj1(proj1 SP) _ _ _ _ _ U _ duplicates)|]. split;[exact(proj1(proj1 SQ) _ _ _ _ _ V _ duplicates)|].
 split;[exact(pred_pull SD _ _ _ _ _ _ T _ duplicates)|intros [[] j];reflexivity].
Qed.
Lemma pasted_exact {X I}(P Q:@family X I)(D:predicate X I) n (J:Set)(f:J->I) w x y (j:J):
 span P -> span Q -> stable P Q D ->
 (mixed (pasted P Q D) n f w x y <-> P n J f w x /\ Q n J f w y /\ D n J f w x y).
Proof.
 intros SP SQ SD;split.
 - intros [[_ L]|[[_ R]|T]];[discriminate (L(true,j))|discriminate (R(false,j))|apply duplicate_witnesses;assumption].
 - intros (U & V & T);apply paste_pair;assumption.
Qed.
Theorem pasted_identity {X I}(P:@family X I): span P -> equivalent (pasted P P (equality P)) (along (@snd bool I) P).
Proof.
 intros SP n J f w z;split.
 - intros [[H _]|[[H _]|(x & y & U & V & Eq & E)]];[exact H|exact H|].
   eapply (proj1(proj2 SP));[intro j;symmetry;apply E|].
   apply (choose_components P n (compose snd f) w x y (fun j=>fst(f j)) SP Eq).
 - intro H;right;right;exists z,z;split;[exact H|]. split;[exact H|].
   split;[apply equal_domain;assumption|intro j;unfold select;destruct (fst(f j));reflexivity].
Qed.
Print Assumptions pasted_span.
Print Assumptions pasted_exact.
