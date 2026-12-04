(* The least native computation type containing a family. A test ranges
   over types on the chosen future table; its inclusion premise is needed
   only above that world. Thus completion commutes with arbitrary reindexing. *)
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality EndpointLaws RelatedFixpoints PredicateSpans AdmissiblePredicates RelativePredicates.

Definition covers {I J:Set}(R:@family cm I) n (f:J->I) (w:world n J)(T:@family cm J) :=
 forall (K:Set)(g:K->J) k u,access n (pull n g w) k u->forall z,R k K (compose f g) u z->T k K g u z.
Definition test_type {I:Set}(R:@family cm I):@family cm I :=
 fun n J f w z=>forall (T:@family cm J),computation T->covers R n f w T->T n J identifier w z.
Definition completion {I:Set}(R:@family cm I) := throughout(test_type R).
Lemma covers_future {I J K:Set}(R:@family cm I)(T:@family cm J) n (f:J->I) w (g:K->J) k u:
 covers R n f w T -> access n (pull n g w) k u -> covers R k (compose f g) u (along g T).
Proof. intros H F L h l v G;apply(H L (compose g h) l v);eapply access_compose;eassumption. Qed.
Lemma completion_intro {I:Set}(R:@family cm I):admissible R->forall n J f w x,R n J f w x->completion R n J f w x.
Proof.
 intros A n J f w x X K g k u F T C Cover;apply(Cover K identifier k u);[rewrite pull_identity;constructor|exact(related_future _ _ _ _ _ _ _ _ _ _ _ _ A X F)].
Qed.
Lemma completion_pointwise {I:Set}(R:@family cm I):pointwise(completion R).
Proof.
 intros n J f w x y E H K g k u F T [ST CT] Cover;eapply(proj1(proj2 ST));[intro i;apply E|exact(H K g k u F T (conj ST CT) Cover)].
Qed.
Lemma native_along {I J:Set}(f:J->I)(T:@family cm I):computation T->computation(along f T).
Proof. intros [S C];split;[apply span_along,S|apply closed_along,C]. Qed.
Lemma completion_closed {I:Set}(R:@family cm I):closed(completion R).
Proof.
 intros n J f w x H K g k u F T [ST CT] Cover;apply CT;intros L h l v G i j s t A B Test.
 apply(H L (compose g h) l v (access_compose _ _ _ _ _ _ _ _ _ _ _ F G) i j s t A B).
 intros a z U ys Y;apply(Test a z U ys);apply now in Y;apply(Y (along h T) (native_along h T (conj ST CT))).
 apply(covers_future R T k (compose f g) u h a z Cover);eapply access_trans;eassumption.
Qed.
Lemma completion_span {I:Set}(R:@family cm I):span(completion R).
Proof.
 split;[apply throughout_good|];split;[apply completion_pointwise|].
 intros n J f w m p M Eq K g k u F T [ST CT] Cover.
 apply(proj2(proj2 ST) _ _ _ _ (compose m g));[exact(M K g k u F T (conj ST CT) Cover)|].
 intro i;pose proof(future_coordinate I _ (completion R) (throughout_good _ _ _) n J f w m p Eq K g k u F i) as E.
 unfold at_index in E;apply now in E;set (q:=@constant bool K i).
 apply(E (along q T) (native_along q T (conj ST CT)));apply(covers_future R T k (compose f g) u q k (pull k q u) Cover);constructor.
Qed.
Theorem native_completion {I:Set}(R:@family cm I):computation(completion R).
Proof. split;[apply completion_span|apply completion_closed]. Qed.
Lemma completion_least {I:Set}(R T:@family cm I):computation T->
 (forall n J f w x,R n J f w x -> T n J f w x)->forall n J f w x,completion R n J f w x->T n J f w x.
Proof. intros CT Map n J f w x H;apply now in H;apply(H (along f T) (native_along f T CT));intros K g k u F x' X;apply Map,X. Qed.
Lemma completion_idempotent {I:Set}(R:@family cm I):equivalent(completion(completion R))(completion R).
Proof.
 intros n J f w x;split;[apply(completion_least (completion R)(completion R) (native_completion R));auto|apply completion_intro,throughout_good].
Qed.

Definition preimage {I:Set}(a:I->frame)(T:@family cm I):@family cm I :=
 fun n J f w x=>T n J f w (fun i=>perform(a(f i))(x i)).
Lemma preimage_span {I:Set}(a:I->frame)(T:@family cm I):span T->span(preimage a T).
Proof.
 intros [AT [Pt Sat]];split.
 - split;[intros n J f w x H K g;exact(proj1 AT _ _ _ _ _ H K g)|].
   split;[intros n J f w u x F H;apply(proj1(proj2 AT) n J f w u _ F H)|intros n J f w x H;apply(proj2(proj2 AT) n J f w _ H)].
 - split.
   + intros n J f w x y E H;apply(Pt n J f w (fun i=>perform(a(f i))(x i))) ;[intro i;rewrite E;reflexivity|exact H].
   + intros n J f w x y H E;apply(Sat _ _ _ _ _ _ H);intro j;specialize(E j);eapply Pt;[|exact E];intros [];reflexivity.
Qed.
Lemma preimage_native {I:Set}(a:I->frame)(T:@family cm I): (forall i,strict(a i))->computation T->computation(preimage a T).
Proof.
 intros Strict [ST CT];split;[apply preimage_span,ST|].
 intros n J f w x H;apply CT;eapply(hull_frame (preimage a T) T n f f w x (compose a f));[intro j;apply Strict| |exact H].
 intros K g k u F z Z;exact Z.
Qed.
Lemma completion_frame {I L J:Set}(R:@family cm I)(S:@family cm L) n (f:J->I)(q:J->L) w (z:J->cm)(a:J->frame):
 (forall j,strict(a j))->
 (forall (K:Set)(g:K->J) k u,access n (pull n g w) k u->forall xs,
   R k K (compose f g) u xs->S k K (compose q g) u (fun i=>perform(a(g i))(xs i))) ->
 completion R n J f w z -> completion S n J q w (fun j=>perform(a j)(z j)).
Proof.
 intros Strict Act H K g k u F T CT Cover;apply(H K g k u F (preimage (compose a g) T));[apply preimage_native;[intro i;apply Strict|exact CT]|].
 intros L' h l v G x X;apply(Cover L' h l v G);apply(Act L' (compose g h) l v);[eapply access_compose;eassumption|exact X].
Qed.
Print Assumptions native_completion.
Print Assumptions completion_frame.

Definition native_observation : observation_closure := Build_observation_closure (@completion)
 (fun I R=>throughout_good _ _ _) (@completion_pointwise) (fun I J g R n K f w x=>iff_refl _) (@completion_frame).
Definition native_relation {I:Set}(P Q:@family cm I)(D:predicate cm I) := relation_for native_observation P Q D.
Definition included {I:Set}(R S:@family cm I):=forall n J f w x,R n J f w x->S n J f w x.
Lemma hull_bound {I:Set}(R S:@family cm I):included R S->closed S->included(hull R) S.
Proof.
 intros Incl Closed n J f w x H;apply Closed;intros K g k u F i j a b A B Test.
 apply(H K g k u F i j a b A B);intros l v G y Y;apply(Test l v G y),Incl,Y.
Qed.
Theorem native_implies_relative {I:Set}(P Q:@family cm I)(D:predicate cm I):
 computation P->computation Q->native_relation P Q D->relative_relation P Q D.
Proof.
 intros [SP CP][SQ CQ][SD [Rep Loc]];split;[exact SD|];split;[|exact Loc].
 intros n J f w x y X Y H;apply(Rep n J f w x y X Y);apply(hull_bound (pasted P Q D)(completion(pasted P Q D)));[|apply completion_closed|exact H].
 exact(completion_intro (pasted P Q D)(pasted_admissible P Q D (proj1 SP)(proj1 SQ) SD)).
Qed.
Lemma comp_at_empty {I:Set}(P:@family cm I):computation P->forall n (J:Set) f w x,(J->P n J f w x)->P n J f w x.
Proof.
 intros [SP CP] n J f w x H;apply CP;intros K g k u F i j a b A B Test;apply(closure_intro P (proj1 SP) n J f w x (H(g i)) K g k u F i j a b A B Test).
Qed.
Theorem completion_endpoint {I:Set}(P Q:@family cm I)(D:predicate cm I)(b:bool):computation P->computation Q->stable P Q D->
 equivalent (along (fun i=>(b,i))(completion(pasted P Q D)))(if b then Q else P).
Proof.
 intros HP HQ SD n J f w x;split.
 - intro H;apply now in H;set(T:=if b then Q else P);assert(CT:computation T) by (unfold T;destruct b;assumption).
   apply(H (along f T)(native_along f T CT));intros K g k u F z Z;apply(comp_at_empty T CT);intro i.
   exact(pasted_side P Q D k K (fun j=>(b,f(g j))) u z i b (proj1(proj2(proj1 HP)))(proj1(proj2(proj1 HQ))) (fun _=>eq_refl) Z).
 - intro X;apply completion_intro;[apply pasted_admissible;[apply HP|apply HQ|exact SD]|].
   destruct b;[right;left|left];split;[exact X|reflexivity|exact X|reflexivity].
Qed.
Theorem native_iff_witness {I:Set}(P Q:@family cm I)(D:predicate cm I):computation P ->computation Q->stable P Q D->localized D->
 (native_relation P Q D <-> exists S:@family cm (bool*I)%type,computation S /\ included(pasted P Q D) S /\
   equivalent(left_type S) P /\ equivalent(right_type S) Q /\
   forall n (J:Set) f w x y,P n J f w x->Q n J f w y->(D n J f w x y <-> mixed S n f w x y)).
Proof.
 intros HP HQ SD Loc;split.
 - intros [_ [Rep _]];exists(completion(pasted P Q D));split;[apply native_completion|].
   assert(Inc:included(pasted P Q D)(completion(pasted P Q D))) by (exact(completion_intro (pasted P Q D)(pasted_admissible P Q D (proj1(proj1 HP))(proj1(proj1 HQ)) SD))).
   split;[exact Inc|];split;[apply(completion_endpoint P Q D false HP HQ SD)|];split;[apply(completion_endpoint P Q D true HP HQ SD)|].
   intros n J f w x y X Y;split;[intro E;apply Inc,paste_pair;[apply HP|apply HQ|exact SD|exact X|exact Y|exact E]|apply Rep;assumption].
 - intros (S & CS & Inc & L & R & Exact);split;[exact SD|];split;[|exact Loc].
   intros n J f w x y X Y H;apply(Exact n J f w x y X Y);apply(completion_least _ _ CS Inc),H.
Qed.
Theorem equality_native {I:Set}(P:@family cm I):computation P->native_relation P P (equality P).
Proof.
 intros HP;destruct(equality_admissible P HP) as [SD [CP Loc]];split;[exact SD|];split;[|exact Loc].
 intros n J f w x y X Y H;change (mixed(along (@snd bool I) P) n f w x y);unfold mixed;apply(completion_least (pasted P P (equality P))(along (@snd bool I) P));[apply native_along,HP|intros l L g v z Z;apply(pasted_identity P (proj1 HP)),Z|exact H].
Qed.
Print Assumptions native_iff_witness.
