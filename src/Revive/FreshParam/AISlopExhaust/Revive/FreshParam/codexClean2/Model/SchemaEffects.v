(* A registry associates each physical type code with a value domain and a
   binary payload predicate. Keys and packets carry the code of their own
   allocation. Distinct payload types may coexist in one heap. *)
From Stdlib Require Import List Lia PeanoNat.
From Revive.FreshParam Require Import Syntax OpSem.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Dynamic Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality NativeEffects EndpointLaws PredicateSpans AdmissiblePredicates RelativePredicates RelativeUniversals RelativeEffects.
Import ListNotations.

Definition values_at {I J:Set}(P Q:@family vl I)(D:predicate vl I) n (f:J->I) w x y :=
 P n J f w x /\ Q n J f w y /\ D n J f w x y.
Record registry (I:Set) := Registry {
 representation:vty->@family vl I; payload_pred:vty->predicate vl I;
 representation_span:forall A,span(representation A);
 payload_stable:forall A,stable (representation A)(representation A)(payload_pred A) }.
Arguments representation {_}.
Arguments payload_pred {_}.
Arguments representation_span {_}.
Arguments payload_stable {_}.
Definition payloads {I J:Set}(s:registry I) A n (f:J->I) w x y := values_at (representation s A)(representation s A)(payload_pred s A) n f w x y.
Definition signature_key {I J:Set}(s:registry I) code n (f:J->I) w (name:J->nat)(d:label n J) :=
 member w name d /\ describes n d (along f (representation s code)) /\
 forall i,nth_error(heap w i)(name i)=Some code.
Lemma accessible_budget {J:Set} n (w:world n J) k u:access n w k u->k<=n.
Proof. induction 1;lia. Qed.
Definition key_agrees {I J:Set}(s:registry I) code (P Q:@family vl I)(D:predicate vl I) n (f:J->I) w :=
 forall (K:Set)(g:K->J) k u,access n (pull n g w) k u->k<n->forall x y,
 values_at P Q D k (compose f g) u x y <->payloads s code k (compose f g) u x y.
Definition shared_key {I:Set}(s:registry I)(P Q:@family vl I)(D:predicate vl I):predicate vl I :=
 fun n J f w x y=>exists code name d,signature_key s code n f w name d /\
 (forall i,x i=VName(name i) /\ y i=VName(name i)) /\ key_agrees s code P Q D n f w.
Definition saved {I J:Set}(s:registry I) code n (f:J->I):world n J->(J->vl)->(J->vl)->Prop :=
 match n as h return world h J->(J->vl)->(J->vl)->Prop with
 | 0=>fun _ _ _=>True | S k=>fun w x y=>payloads s code k f (lower k w) x y end.
Definition packet {I:Set}(s:registry I):predicate vl I := fun n J f w l r=>
 exists code name d x y,signature_key s code n f w name d /\
  (forall i,l i=VInj(VName(name i))(x i) /\ r i=VInj(VName(name i))(y i)) /\ saved s code n f w x y.

Lemma heap_prefix {J:Set} n (w:world n J) k u:access n w k u->forall i,exists tail,heap u i=heap w i++tail.
Proof.
 intro F;induction F;intro i.
 - exists [];rewrite app_nil_r;reflexivity.
 - destruct(IHF i) as [tail H];cbn;destruct(m i) as [A|].
   + exists(tail++[A]);rewrite H,app_assoc;reflexivity.
   + exists tail;exact H.
 - rewrite heap_lower;apply IHF.
Qed.
Lemma stored_future {J:Set}(P:@family vl J) n (w:world n J) k u a:access n w k u->
 forall d,member w a d->describes n d P->exists t,member u a t /\ describes k t P.
Proof.
 intro F;induction F;intros t M T;[exists t;auto| |].
 - destruct(IHF t M T) as [d' [M' T']];exists d';split;[apply prior,M'|exact T'].
 - destruct(IHF t M T) as [d' [M' [T' _]]];exists(fst d');split;[apply member_lower,M'|exact T'].
Qed.
Lemma key_future {I J K:Set}(s:registry I) A n (f:J->I) w a d (g:K->J) k u:
 signature_key s A n f w a d->access n (pull n g w) k u->exists d',signature_key s A k (compose f g) u (compose a g) d'.
Proof.
 intros [M [Desc HW]] F;pose proof(member_natural _ _ _ g _ _ _ M) as M';pose proof(describes_natural _ _ _ g _ _ Desc) as Desc'.
 assert(Reg:forall i,nth_error(heap (pull n g w) i)(compose a g i)=Some A) by (intro i;rewrite heap_pull;apply HW).
 assert(Live:exists d',member u (compose a g) d' /\ describes k d' (along (compose f g) (representation s A))).
 { eapply stored_future;[exact F|exact M'|exact Desc']. }
 destruct Live as [d' [A' B']];exists d';split;[exact A'|];split;[exact B'|].
 intro i;destruct(heap_prefix _ _ _ _ F i) as [t H];rewrite H,nth_error_app1;[apply Reg|apply nth_error_Some;rewrite Reg;discriminate].
Qed.
Lemma shared_key_future {I J K:Set}(s:registry I)(P Q:@family vl I)(D:predicate vl I) n (f:J->I) w x y
 (g:K->J) k u:shared_key s P Q D n J f w x y ->access n (pull n g w) k u->shared_key s P Q D k K (compose f g) u (compose x g)(compose y g).
Proof.
 intros (A & a & d & L & Eq & T) F;destruct(key_future s A n f w a d g k u L F) as [d' L'];exists A,(compose a g),d';split;[exact L'|].
 split;[intro i;apply Eq|]. intros L2 h l v G Lower;apply(T L2 (compose g h) l v);[eapply access_compose;eassumption|pose proof(accessible_budget _ _ _ _ F);lia].
Qed.
Lemma saved_access {I J:Set}(s:registry I) code n (f:J->I) w x y k u:access n w k u->
 saved s code n f w x y->saved s code k f u x y.
Proof.
 intro F;induction F;intro H;[exact H| |].
 - destruct k as [|k];[exact Logic.I|];destruct (IHF H) as [X [Y T]];split;[|split];unfold lower;cbn [map];
   [eapply along_access;[apply(representation_span s code)|exact X|apply access_extend,access_here]|
    eapply along_access;[apply(representation_span s code)|exact Y|apply access_extend,access_here]|
    eapply pred_access;[apply(payload_stable s code)|exact T|apply access_extend,access_here]].
 - destruct k as [|k];[exact Logic.I|];destruct (IHF H) as [X [Y T]];split;[exact(proj2(proj2(proj1(representation_span s code))) _ _ _ _ _ X)|].
   split;[exact(proj2(proj2(proj1(representation_span s code))) _ _ _ _ _ Y)|eapply pred_access;[apply(payload_stable s code)|exact T|apply access_lower,access_here]].
Qed.
Lemma saved_future {I J K:Set}(s:registry I) code n (f:J->I) w x y(g:K->J) k u:saved s code n f w x y->
 access n (pull n g w) k u->saved s code k (compose f g) u (compose x g)(compose y g).
Proof.
 intro E;assert(H:saved s code n (compose f g)(pull n g w)(compose x g)(compose y g)).
 { destruct n as [|n];[exact Logic.I|];unfold saved;rewrite pull_lower;destruct E as [X [Y D]];split;[apply(proj1(proj1(representation_span s code)) _ _ _ _ _ X _ g)|].
   split;[apply(proj1(proj1(representation_span s code)) _ _ _ _ _ Y _ g)|apply(pred_pull (payload_stable s code) _ _ _ _ _ _ D _ g)]. }
 intro F;exact(saved_access s code n (compose f g)(pull n g w)(compose x g)(compose y g) k u F H).
Qed.
Lemma packet_future {I J K:Set}(s:registry I) n (f:J->I) w x y(g:K->J) k u:packet s n J f w x y->
 access n (pull n g w) k u ->packet s k K (compose f g) u (compose x g)(compose y g).
Proof.
 intros (code & a & d & X & Y & L & E & T) F;destruct(key_future s code n f w a d g k u L F) as [d' L'];exists code,(compose a g),d',(compose X g),(compose Y g).
 split;[exact L'|];split;[intro i;apply E|exact(saved_future s code n f w X Y g k u T F)].
Qed.

Lemma shared_key_stable {I:Set}(s:registry I)(P Q:@family vl I)(D:predicate vl I):stable(key P)(key Q)(shared_key s P Q D).
Proof.
 constructor.
 - intros n J f w x y H K g;apply(shared_key_future s P Q D n f w x y g n _ H),access_here.
 - intros n J f w x y H k u F;apply(shared_key_future s P Q D n f w x y identifier k u H);now rewrite pull_identity.
 - intros n J f w x y x' y' X Y L R (code & a & d & Live & Form & Eq);exists code,a,d;split;[exact Live|].
   split;[intro i;rewrite <-(index_key_eq _ _ _ _ _ _ _ _ _ (L i)),<-(index_key_eq _ _ _ _ _ _ _ _ _ (R i));apply Form|exact Eq].
Qed.
Lemma payload_substitution {I J:Set}(s:registry I) code n (f:J->I) w name d (x:J->vl) z i:
 signature_key s code n f w name d->at_index(dynamic I) n J f w i (VInj(VName(name i))(x i)) z->
 z=VInj(VName(name i))(payload z) /\
 match n as k return world k J->Prop with
 | 0=>fun _=>True | S k=>fun w=>at_index(representation s code) k J f (lower k w) i (x i)(payload z) end w.
Proof.
 intros [M [Desc HW]] E;destruct(local_packet n J w i name d (x i) z I (constant(f i)) M E) as (Q & v & Form & Eq & H).
 split;[now rewrite Form|]. destruct n as [|k];[exact Logic.I|];rewrite Form;cbn [payload];unfold at_index;rewrite <-pull_lower.
 apply(proj2 Desc bool (constant i));apply(proj2 Eq bool identifier),H.
Qed.
Lemma packet_stable {I:Set}(s:registry I):stable(dynamic I)(dynamic I)(packet s).
Proof.
 constructor.
 - intros n J f w x y H K g;apply(packet_future s n f w x y g n _ H),access_here.
 - intros n J f w x y H k u F;apply(packet_future s n f w x y identifier k u H);now rewrite pull_identity.
 - intros n J f w l r l' r' DomL DomR L R (code & a & d & x & y & Live & Form & Saved).
   assert(X:forall i,at_index(dynamic I)n J f w i (VInj(VName(a i))(x i))(l' i)) by (intro i;rewrite <-(proj1(Form i));apply L).
   assert(Y:forall i,at_index(dynamic I)n J f w i (VInj(VName(a i))(y i))(r' i)) by (intro i;rewrite <-(proj2(Form i));apply R).
   set(Sx:=fun i=>payload_substitution s code n f w a d x (l' i) i Live (X i)).
   set(Sy:=fun i=>payload_substitution s code n f w a d y (r' i) i Live (Y i)).
   exists code,a,d,(fun i=>payload(l' i)),(fun i=>payload(r' i));split;[exact Live|];split;[intro i;split;[apply(Sx i)|apply(Sy i)]|].
   destruct n as [|k];[exact Logic.I|];destruct Saved as [X' [Y' D']];split;[apply(proj2(proj2(representation_span s code)) _ _ _ _ x _ X' (fun i=>proj2(Sx i)))|].
   split;[apply(proj2(proj2(representation_span s code)) _ _ _ _ y _ Y' (fun i=>proj2(Sy i)))|].
   exact(pred_respects (payload_stable s code) _ _ _ _ x y _ _ X' Y' (fun i=>proj2(Sx i))(fun i=>proj2(Sy i)) D').
Qed.

Theorem register {I J:Set}(s:registry I) code (P Q:@family cm I)(D:predicate cm I) n (f:J->I) w (left right:J->vty)(m p:J->cm):
 computation P->computation Q->relative_relation P Q D->(forall i,left i=code /\ right i=code)->
 (forall(K:Set)(g:K->J) k u,access n (pull n g w) k u->forall a,
   key(representation s code) k K (compose f g) u a->
   shared_key s (representation s code)(representation s code)(payload_pred s code) k K (compose f g) u a a->
   related_outputs P Q D k (compose f g) u (fun i=>vsubst1(m(g i))(a i))(fun i=>vsubst1(p(g i))(a i)))->
 D n J f w (fun i=>New (left i) (m i))(fun i=>New(right i)(p i)).
Proof.
 intros HP HQ HD Types Body;apply(relative_birth (representation s code) P Q D n f w left right m p HP HQ HD).
 intros K g k u F hardware Choice;set(a:=fun i=>length(heap u i));set(d:=save k (along (compose f g)(representation s code))).
 apply(Body K g k _ (access_trans _ _ _ _ _ _ _ F (access_allocated _ _ _ _ _)) (first_name u)).
 - apply allocated_keys.
 - exists code,a,d;split.
   + split;[apply latest;[intro i;eexists;reflexivity|reflexivity]|];split;[apply save_describes|].
     intro i;unfold a;rewrite heap_allocated,nth_error_app2,Nat.sub_diag;[cbn;destruct(Choice i) as [E|E];rewrite E;[rewrite(proj1(Types(g i)))|rewrite(proj2(Types(g i)))];reflexivity|lia].
   + split;[intro i;split;reflexivity|intros L h l v G Lower x y;reflexivity].
Qed.
Theorem pack {I J:Set}(s:registry I)(A B:@family vl I)(V:predicate vl I) n (f:J->I) w l r x y:
 span A->span B->stable A B V->shared_key s A B V n J f w l r->values_at A B V n f w x y->packet s n J f w
 (fun i=>VInj(l i)(x i))(fun i=>VInj(r i)(y i)).
Proof.
 intros SA SB SV (code & a & d & Live & Form & Eq) [X [Y R]];exists code,a,d,x,y;split;[exact Live|].
 split;[intro i;rewrite(proj1(Form i)),(proj2(Form i));auto|]. destruct n as [|k];[exact Logic.I|].
 apply (proj1 (Eq J identifier k (lower k w) ltac:(rewrite pull_identity;apply access_lower,access_here) ltac:(lia) x y)).
 split;[exact(proj2(proj2(proj1 SA)) _ _ _ _ _ X)|].
 split;[exact(proj2(proj2(proj1 SB)) _ _ _ _ _ Y)|eapply pred_access;[exact SV|exact R|apply access_lower,access_here]].
Qed.
Theorem inspect {I J:Set}(s:registry I)(A B:@family vl I)(V:predicate vl I)(P Q:@family cm I)(D:predicate cm I)
 n (f:J->I) w (keysL keysR xs ys:J->vl)(hitL hitR missL missR:J->cm):
 computation P->computation Q->relative_relation P Q D->
 shared_key s A B V n J f w keysL keysR->packet s n J f w xs ys->
 (forall(K:Set)(g:K->J) k u,access n (pull n g w) k u->forall x y,
   values_at A B V k (compose f g) u x y->related_outputs P Q D k (compose f g) u (fun i=>vsubst1(hitL(g i))(x i))(fun i=>vsubst1(hitR(g i))(y i)))->
 related_outputs P Q D n f w missL missR -> D n J f w
  (fun i=>RecOSum(keysL i)(xs i)(hitL i)(missL i))(fun i=>RecOSum(keysR i)(ys i)(hitR i)(missR i)).
Proof.
 intros HP HQ HD Keys Packet Hit [ML [MR Miss]];apply(relative_inspection P Q D n f w _ _ HP HQ HD);intros K g k u F first.
 destruct(shared_key_future s A B V n f w keysL keysR g (S k) u Keys F) as (code & a & d & [Ka [Da Ta]] & KL & Typed).
 destruct(packet_future s n f w xs ys g (S k) u Packet F) as (code' & b & d' & x & y & [Kb [Db Tb]] & VL & Saved).
 assert(Down:access n (pull n g w) k (lower k u)) by (apply access_lower,F).
 destruct(member_apart _ _ _ _ _ _ _ Ka Kb) as [[Same Names]|Apart].
 - assert(E:code=code') by (pose proof(Ta first) as H;rewrite (Names first),(Tb first) in H;congruence);subst code'.
   assert(Arg:values_at A B V k (compose f g)(lower k u) x y) by (apply(Typed K identifier k (lower k u));[rewrite pull_identity;apply access_lower,access_here|lia|exact Saved]).
   exists(fun i=>vsubst1(hitL(g i))(x i)),(fun i=>vsubst1(hitR(g i))(y i));split;[exact(Hit K g k _ Down x y Arg)|].
   split;intro i;split;try reflexivity;unfold compose in KL,VL;[rewrite(proj1(KL i)),(proj1(VL i)),(Names i)|rewrite(proj2(KL i)),(proj2(VL i)),(Names i)];constructor.
 - exists(compose missL g),(compose missR g);split.
   + split;[exact(related_future _ _ _ _ _ _ _ _ _ _ _ _ (proj1(proj1 HP)) ML Down)|].
     split;[exact(related_future _ _ _ _ _ _ _ _ _ _ _ _ (proj1(proj1 HQ)) MR Down)|exact(pred_future P Q D n f w _ _ g k _ (proj1 HD) Miss Down)].
   + split;intro i;split;try reflexivity;unfold compose in KL,VL;[rewrite(proj1(KL i)),(proj1(VL i))|rewrite(proj2(KL i)),(proj2(VL i))];apply S_NoMatch,Apart.
Qed.
Print Assumptions register.
Print Assumptions inspect.

Definition registry_along {I J:Set}(g:J->I)(s:registry I):registry J :=
 Registry J (fun A=>along g (representation s A))(fun A=>pred_along g (payload_pred s A))
 (fun A=>span_along I J g vl _ (representation_span s A))(fun A=>stable_along g _ _ _ (payload_stable s A)).
Lemma key_transport {I J:Set}(s:registry I)(g:J->I)(P Q:@family vl I)(D:predicate vl I)(P' Q':@family vl J)(D':predicate vl J):
 equivalent P' (along g P)->equivalent Q' (along g Q)->pred_equivalent D' (pred_along g D)->
 pred_equivalent(shared_key (registry_along g s) P' Q' D')(pred_along g (shared_key s P Q D)).
Proof.
 intros L R V n K f w x y;split;intros (code & name & d & Tag & Shape & Agrees);exists code,name,d;split;[exact Tag| |exact Tag|];split;[exact Shape| |exact Shape|].
 all:intros H h l v F Lower a b;specialize(Agrees H h l v F Lower a b);unfold values_at,payloads in *;split;intros [X [Y T]].
 - apply Agrees;split;[apply(L l H (compose f h)),X|split;[apply(R l H (compose f h)),Y|apply(V l H (compose f h)),T]].
 - destruct(proj2 Agrees (conj X (conj Y T))) as [X' [Y' T']];split;[apply(L l H (compose f h)),X'|split;[apply(R l H (compose f h)),Y'|apply(V l H (compose f h)),T']].
 - apply Agrees;split;[apply(L l H (compose f h)),X|split;[apply(R l H (compose f h)),Y|apply(V l H (compose f h)),T]].
 - destruct(proj2 Agrees (conj X (conj Y T))) as [X' [Y' T']];split;[apply(L l H (compose f h)),X'|split;[apply(R l H (compose f h)),Y'|apply(V l H (compose f h)),T']].
Qed.
Lemma packet_transport {I J:Set}(s:registry I)(g:J->I):pred_equivalent(packet(registry_along g s))(pred_along g (packet s)).
Proof.
 intros n K f w l r;split;intros (code & a & d & x & y & T & V & H);exists code,a,d,x,y;split;[exact T| |exact T|];split;[exact V|destruct n;exact H|exact V|destruct n;exact H].
Qed.
