(* A world of runs has a coordinate for each execution under comparison.
   Each allocation records which executions allocated, and the corresponding
   payload types. Reindexing duplicates or forgets entire executions.
   A saved predicate has a component for every reindexing of its coordinates.
   It can use a strictly smaller inspection index to consult stored labels. *)
From Stdlib Require Import List PeanoNat Lia.
From Revive.FreshParam Require Import Syntax.
Import ListNotations.

Definition compose {I:Type} {J K:Set} (f:J->I) (g:K->J) := fun k=>f(g k).
Definition identifier {I:Set} := fun i:I=>i.
Definition layout (I:Set) (D:Type) := list ((I->option vty)*D)%type.
Fixpoint label (n:nat) (I:Set) : Type :=
 match n with
 | 0=>unit
 | S k=>(label k I * (forall J:Set,(J->I)->layout J (label k J)->(J->vl)->Prop))%type
 end.
Definition world n I := layout I (label n I).
Fixpoint pull_label n {I J:Set} (f:J->I) : label n I->label n J :=
 match n return label n I->label n J with
 | 0=>fun _=>tt
 | S k=>fun l=>(pull_label k f (fst l),fun (K:Set)(g:K->J) w xs=>snd l K (compose f g) w xs)
 end.
Definition pull n {I J:Set} (f:J->I) (w:world n I) : world n J :=
 map (fun cell=>(compose (fst cell) f,pull_label n f (snd cell))) w.
Lemma labels_identity n I (l:label n I) : pull_label n identifier l=l.
Proof. induction n as [|n IH];destruct l;[reflexivity|];cbn;rewrite IH;reflexivity. Qed.
Lemma labels_compose n (I J K:Set) (f:J->I) (g:K->J) (l:label n I) :
 pull_label n g (pull_label n f l)=pull_label n (compose f g) l.
Proof. induction n as [|n IH];[reflexivity|];destruct l;cbn;rewrite IH;reflexivity. Qed.
Lemma pull_identity n I (w:world n I) : pull n identifier w=w.
Proof. induction w as [|[l d] w IH];[reflexivity|];cbn;rewrite labels_identity;f_equal;exact IH. Qed.
Lemma pull_compose n (I J K:Set) (f:J->I) (g:K->J) w :
 pull n g (pull n f w)=pull n (compose f g) w.
Proof. induction w as [|[l d] w IH];[reflexivity|];cbn;rewrite labels_compose;f_equal;exact IH. Qed.

Definition extend {n I} (w:world n I) m d:world n I := (m,d)::w.
Definition lower n {I} (w:world (S n) I) : world n I :=
 map (fun c=>(fst c,fst(snd c))) w.
Lemma pull_lower n (I J:Set) (f:J->I) w : lower n (pull (S n) f w)=pull n f (lower n w).
Proof. induction w as [|[l [d p]] w IH];[reflexivity|];cbn;f_equal;exact IH. Qed.
Definition future {n I} (w u:world n I) := exists extra,u=extra++w.
Lemma future_id n I (w:world n I) : future w w.
Proof. exists [];reflexivity. Qed.
Lemma future_comp n I (a b c:world n I) : future a b -> future b c -> future a c.
Proof. intros (u & ->) (v & ->);exists (v++u);now rewrite app_assoc. Qed.
Lemma pull_future n (I J:Set) (f:J->I) w u : future w u -> future (pull n f w) (pull n f u).
Proof. intros (a & ->);exists (pull n f a);apply map_app. Qed.
Lemma pull_new n (I J:Set) (f:J->I) w m d :
 pull n f (extend w m d)=extend (pull n f w) (compose m f) (pull_label n f d).
Proof. reflexivity. Qed.

Fixpoint heap {I:Set} {D:Type} (w:layout I D) (i:I):list vty :=
 match w with
 | []=>[]
 | (m,_)::w'=>match m i with None=>heap w' i|Some A=>heap w' i++[A] end
 end.
Lemma heap_pull n (I J:Set) (f:J->I) w j : heap (pull n f w) j=heap w (f j).
Proof. induction w as [|[m d] w IH];[reflexivity|];cbn;unfold compose;destruct (m (f j));[f_equal|];exact IH. Qed.
Lemma heap_lower n I (w:world (S n) I) i : heap (lower n w) i=heap w i.
Proof. induction w as [|[m [d p]] w IH];cbn;[reflexivity|];destruct (m i);[f_equal|];exact IH. Qed.

Definition family {X:Type} (I:Set) := forall n (J:Set),(J->I)->world n J->(J->X)->Prop.
Definition along {X:Type} {I J:Set} (f:J->I) (R:@family X I) : family J :=
 fun n K g=>R n K (compose f g).
Definition natural {X I} (R:@family X I) := forall n (J:Set) (f:J->I) w x, R n J f w x ->
 forall (K:Set) (g:K->J),R n K (compose f g) (pull n g w) (compose x g).
Definition persistent {X I} (R:@family X I) := forall n J f w u x,future w u -> R n J f w x -> R n J f u x.
Definition downward {X I} (R:@family X I) := forall n J f w x,R (S n) J f w x -> R n J f (lower n w) x.
Lemma along_natural (X:Type) (I J:Set) (f:J->I) (R:@family X I) : natural R -> natural (along f R).
Proof. intros H n K g w x E L k;exact (H n K (compose f g) w x E L k). Qed.

Fixpoint save n {I} (R:@family vl I) : label n I :=
 match n return label n I with
 | 0=>tt
 | S k=>(save k R, R k)
 end.
Lemma save_natural n (I J:Set) f (R:@family vl I) : pull_label n f (save n R)=save n (@along _ I J f R).
Proof. induction n as [|n IH];cbn;[reflexivity|];rewrite IH;reflexivity. Qed.

Definition allocate n I (w:world n I) (A:I->vty) (R:@family vl I) :=
 extend w (fun i=>Some(A i)) (save n R).
Theorem allocate_natural n (I J:Set) (f:J->I) w A R :
 pull n f (allocate n I w A R)=allocate n J (pull n f w) (compose A f) (along f R).
Proof. unfold allocate;rewrite pull_new,save_natural;reflexivity. Qed.
Print Assumptions allocate_natural.
