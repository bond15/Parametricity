(* Allocation and inspection in a binary logical predicate. The ambient
   table may contain only one side of a particular run, so allocate its
   actual physical annotation at that row and supply the fresh key to both
   logical continuations. The two physical annotations may differ. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import Syntax OpSem.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Dynamic Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality NativeEffects EndpointLaws RelatedFixpoints PredicateSpans AdmissiblePredicates RelativePredicates.
Definition related_outputs {I J:Set}(P Q:@family cm I)(D:predicate cm I) n (f:J->I) w m p :=
 P n J f w m /\ Q n J f w p /\ D n J f w m p.

Definition first_name {k K}(u:world k K) (i:K):=VName(length(heap u i)).
Lemma fresh_domain {I J:Set}(R:@family vl I)(P:@family cm I) n (f:J->I) w (A:J->vty)(m:J->cm):closed P->
 (forall (K:Set)(g:K->J) k u,access n (pull n g w) k u->
  P k K (compose f g)(allocate k K u (compose A g)(along (compose f g) R)) (fun i=>vsubst1(m(g i))(first_name u i)))->
 P n J f w (fun i=>New(A i)(m i)).
Proof.
 intros CP Body;apply CP;intros K g k u F i j s t S T Test;
 set(v:=allocate k K u (compose A g)(along(compose f g)R));set(x:=fun l=>vsubst1(m(g l))(first_name u l)).
 eapply(silent_step k u v _ x);[exact S|exact T|intro l;apply S_New|reflexivity|apply(Test k v (access_allocated _ _ _ _ _) x),Body,F].
Qed.

Theorem relative_birth {I J:Set}(R:@family vl I)(P Q:@family cm I)(D:predicate cm I) n (f:J->I) w
 (A B:J->vty)(m p:J->cm):computation P->computation Q->relative_relation P Q D->
 (forall (K:Set)(g:K->J) k u,access n (pull n g w) k u->forall (hardware:K->vty),
  (forall i,hardware i=A(g i) \/ hardware i=B(g i))->
  related_outputs P Q D k (compose f g)(allocate k K u hardware (along (compose f g) R))
   (fun i=>vsubst1(m(g i))(first_name u i))(fun i=>vsubst1(p(g i))(first_name u i)))->
 D n J f w (fun i=>New(A i)(m i))(fun i=>New(B i)(p i)).
Proof.
 intros [SP CP][SQ CQ][SD [Rep Loc]] Body;apply Rep.
 - apply(fresh_domain R P);[exact CP|intros K g k u F;apply(Body K g k u F (compose A g)(fun _=>or_introl eq_refl))].
 - apply(fresh_domain R Q);[exact CQ|intros K g k u F;apply(Body K g k u F (compose B g)(fun _=>or_intror eq_refl))].
 - intros K g k u F i j s t S T Test;set(h:=compose duplicates g).
   assert(F':access n (pull n h w) k u) by (unfold h;rewrite <-pull_compose;exact F).
   set(hardware:=compose(choose A B) g);set(v:=allocate k K u hardware (along (compose f h) R));set(ks:=first_name u).
   assert(VF:access k u k v) by apply access_allocated.
   assert(Choice:forall l,hardware l=A(h l) \/ hardware l=B(h l)) by (intro l;unfold hardware,choose,h,duplicates,compose;destruct(g l) as [[] j'];auto).
   destruct(Body K h k u F' hardware Choice) as [X [Y E]].
   set(next:=fun l=>vsubst1(choose m p (g l))(ks l)).
   eapply (silent_step k u v _ next);[exact S|exact T| | |apply(Test k v VF next)].
   + intro l;unfold next,ks,v,compose;rewrite heap_allocated;unfold hardware,compose,choose;destruct(g l) as [[] a];apply S_New.
   + intro l;unfold compose,choose;destruct(g l) as [[] a];reflexivity.
   + right;right;exists (fun l=>vsubst1(m(h l))(ks l)),(fun l=>vsubst1(p(h l))(ks l));split;[exact X|];split;[exact Y|].
     split;[exact E|intro l;unfold next,select,choose,h,duplicates,mark,compose;destruct(g l) as [[] a];reflexivity].
Qed.
Theorem relative_new {I J:Set}(R:@family vl I)(P Q:@family cm I)(D:predicate cm I) n (f:J->I) w
 (A B:J->vty)(m p:J->cm):computation P->computation Q->relative_relation P Q D->
 (forall (K:Set)(g:K->J) k u,access n (pull n g w) k u->forall a,key R k K (compose f g) u a->
  related_outputs P Q D k (compose f g) u (fun i=>vsubst1(m(g i))(a i))(fun i=>vsubst1(p(g i))(a i)))->
 D n J f w (fun i=>New(A i)(m i))(fun i=>New(B i)(p i)).
Proof.
 intros HP HQ HD Body;apply(relative_birth R P Q D n f w A B m p HP HQ HD);intros K g k u F hardware Choice.
 apply(Body K g k (allocate k K u hardware (along(compose f g) R)));[eapply access_trans;[exact F|apply access_allocated]|apply allocated_keys].
Qed.
Definition inspection(u:list vty)(m m':cm) := step u m u m' /\ cast_cost m=1.
Lemma inspected_domain {I J:Set}(P:@family cm I) n (f:J->I) w (m:J->cm):closed P->
 (forall (K:Set)(g:K->J) k u,access n (pull n g w) (S k) u->K->exists x,
    P k K (compose f g)(lower k u) x /\ forall i,inspection (heap u i)(m(g i))(x i))->P n J f w m.
Proof.
 intros CP Step;apply CP;intros K g [|k] u F i j s t S T Test;[apply zero|].
 destruct(Step K g k u F i) as [x [X E]].
 eapply(inspection_step k u (compose m g) x);[exact S|exact T|intro q;apply(E q)|intro q;apply(E q)|].
 exact(Test k (lower k u)(access_lower _ _ _ _ (access_here _ _)) x X).
Qed.
Theorem relative_inspection {I J:Set}(P Q:@family cm I)(D:predicate cm I) n (f:J->I) w (m p:J->cm):
 computation P->computation Q->relative_relation P Q D->
 (forall (K:Set)(g:K->J) k u,access n (pull n g w) (S k) u->K->exists x y,
  related_outputs P Q D k (compose f g)(lower k u) x y /\
  (forall i,inspection (heap u i)(m(g i))(x i)) /\ (forall i,inspection (heap u i)(p(g i))(y i)))->D n J f w m p.
Proof.
 intros [SP CP][SQ CQ][SD [Rep Loc]] Step;apply Rep.
 - apply(inspected_domain P n f w m CP);intros K g k u F i;destruct(Step K g k u F i) as (x & y & [X Y] & L & R);exists x;auto.
 - apply(inspected_domain Q n f w p CQ);intros K g k u F i;destruct(Step K g k u F i) as (x & y & [X [Y E]] & L & R);exists y;auto.
 - intros K g [|k] u F i j s t S T Test;[apply zero|];set(h:=compose duplicates g).
   assert(F':access n (pull n h w) (Datatypes.S k) u) by (unfold h;rewrite <-pull_compose;exact F).
   destruct(Step K h k u F' i) as (x & y & [X [Y E]] & L & R).
   set(next:=select (compose (mark f) g) x y).
   assert (Acts:forall i,inspection (heap u i)(compose(choose m p) g i)(next i)).
   { intro a;specialize(L a);specialize(R a);unfold next,select,choose,mark,h,duplicates,compose in *;destruct(g a) as [[] q];[exact R|exact L]. }
   eapply(inspection_step k u _ next);[exact S|exact T|intro a;apply(Acts a)|intro a;apply(Acts a)|].
   apply(Test k (lower k u)(access_lower _ _ _ _ (access_here _ _)) next);right;right;exists x,y;repeat split;try assumption;reflexivity.
Qed.
Print Assumptions relative_new.
Print Assumptions relative_inspection.
