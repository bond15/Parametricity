(* A heterogeneous assertion on two tuples can be represented by a span
   over the two copies of its type environment. The two computations can
   have different result types. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Families Endpoint.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality Recursion EndpointLaws.

Definition mark {I J:Set} (f:J->I) (p:bool*J) := (fst p,f(snd p)).
Definition mixed {X:Type}{I J:Set} (R:@family X (bool*I)%type) n (f:J->I) w x y :=
 R n (bool*J)%type (mark f) (pull n duplicates w) (choose x y).

Definition left_type {X:Type}{I:Set} (R:@family X (bool*I)%type) := along (fun i=>(false,i)) R.
Definition right_type {X:Type}{I:Set} (R:@family X (bool*I)%type) := along (fun i=>(true,i)) R.

Lemma mixed_domains {X:Type}{I J:Set} (R:@family X (bool*I)%type) n (f:J->I) w x y :
 natural R -> mixed R n f w x y -> left_type R n J f w x /\ right_type R n J f w y.
Proof.
 intros N M;split.
 - specialize (N _ _ _ _ _ M J (fun j=>(false,j))).
   now rewrite duplicates_left in N.
 - specialize (N _ _ _ _ _ M J (fun j=>(true,j))).
   assert (E:pull n (fun j:J=>(true,j)) (pull n duplicates w)=w) by (rewrite pull_compose;apply pull_identity).
   now rewrite E in N.
Qed.
Lemma mixed_refl {X:Type}{I J:Set} (P:@family X I) n (f:J->I) w x y :
 mixed (along (@snd bool I) P) n f w x y <-> equal P n f w x y.
Proof. reflexivity. Qed.

Theorem mixed_pointed {I J:Set} (R:@family cm (bool*I)%type) n (f:J->I) w :
 pointwise R -> closed R -> mixed R n f w (fun _=>Err)(fun _=>Err).
Proof.
 intros Ext CR;unfold mixed. apply (Ext _ _ _ _ (fun _=>Err));[intros [[] j];reflexivity|].
 apply errors_related,CR.
Qed.

Theorem mixed_fixpoint {I J:Set} (R:@family cm (bool*I)%type) n (f:J->I) w
  (B D:J->cty) (m p:J->cm) :
 span R -> closed R ->
 (forall x y,left_type R n J f w x -> right_type R n J f w y -> mixed R n f w x y ->
   mixed R n f w (fun j=>vsubst1 (m j)(VThunk(x j)))(fun j=>vsubst1(p j)(VThunk(y j)))) ->
 mixed R n f w (fun j=>Fix (B j)(m j))(fun j=>Fix(D j)(p j)).
Proof.
 intros [AR [Ext Sat]] CR Step. unfold mixed.
 apply (Ext n _ (mark f) _ (fun j=>Fix (choose B D j)(choose m p j)));[intros [[] j];reflexivity|].
 apply fix_related;[exact AR|exact CR|]. intros xs H.
 set (x:=fun j=>xs(false,j)). set (y:=fun j=>xs(true,j)).
 assert (H':mixed R n f w x y) by (apply (Ext n _ _ _ xs);[intros [[] j];reflexivity|exact H]).
 destruct (mixed_domains R n f w x y (proj1 AR) H') as [L P].
 specialize (Step x y L P H'). eapply Ext;[|exact Step].
 intros [[] j];reflexivity.
Qed.
Print Assumptions mixed_fixpoint.
