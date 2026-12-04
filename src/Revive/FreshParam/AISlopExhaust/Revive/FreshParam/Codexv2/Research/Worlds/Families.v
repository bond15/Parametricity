(* Reindexing acts on value and computation type variables, on function
   spaces, and on both polymorphic binders. Every negative test may copy
   coordinates before extending its heap. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names.
Import ListNotations.

Inductive access {I:Set} : forall n,world n I->forall k,world k I->Prop :=
| access_here n w : access n w n w
| access_extend n w k u m d : access n w k u -> access n w k (extend u m d)
| access_lower n w k u : access n w (S k) u -> access n w k (lower k u).
Lemma access_trans I n (w:world n I) k u l v : access n w k u -> access k u l v -> access n w l v.
Proof. intros X Y;induction Y;eauto using access. Qed.
Lemma access_pull (I J:Set) (f:J->I) n (w:world n I) k u :
 access n w k u->access n (pull n f w) k (pull k f u).
Proof.
 induction 1.
 - constructor.
 - rewrite pull_new;apply access_extend,IHaccess.
 - rewrite <-pull_lower;apply access_lower,IHaccess.
Qed.
Lemma future_access I n (w u:world n I):future w u->access n w n u.
Proof. intros (e & ->);induction e as [|[m d] e IH];[apply access_here|apply access_extend,IH]. Qed.

Definition admissible {X I} (R:@family X I) := natural R /\ persistent R /\ downward R.
Lemma admissible_along (X:Type) (I J:Set) f (R:@family X I) : admissible R -> admissible (@along _ I J f R).
Proof. intros [N [P D]];split;[apply along_natural,N|];split;[exact (fun n K g=>P n K (compose f g))|exact (fun n K g=>D n K (compose f g))]. Qed.
Lemma along_access X I (R:@family X I) : admissible R ->
 forall n J f w x,R n J f w x -> forall k u,access n w k u -> R k J f u x.
Proof.
 intros [N [P D]] n J f w x V k u A;induction A;[exact V| |apply D,IHA,V].
 eapply P;[exists [(m,d)];reflexivity|exact (IHA V)].
Qed.

Definition throughout {X I} (R:@family X I) : family I :=
 fun n J f w x=>forall (K:Set) (g:K->J) k u,access n (pull n g w) k u->
 R k K (compose f g) u (compose x g).
Lemma throughout_good (X:Type) I (R:@family X I) : admissible (throughout R).
Proof.
 split.
 - intros n J f w x V K g L h k u F;apply (V L (compose g h) k u);now rewrite <-pull_compose.
 - split.
   + intros n J f w u x F V K g k v E;apply (V K g k v);eapply access_trans;[apply future_access,pull_future,F|exact E].
   + intros n J f w x V T g k u E;apply (V T g k u);eapply access_trans;[apply access_lower,access_here|];rewrite pull_lower;exact E.
Qed.

Record env (I:Set) := Env { valvar:nat->@family vl I; compvar:nat->@family cm I }.
Arguments Env {_}.
Arguments valvar {_}.
Arguments compvar {_}.
Definition project {I J:Set} (f:J->I) (e:env I) : env J :=
 Env (fun i=>along f (valvar e i)) (fun i=>along f (compvar e i)).
Definition addV {I} (r:@family vl I) (e:env I) : env I := Env (scons r (valvar e)) (compvar e).
Definition addC {I} (r:@family cm I) (e:env I) : env I := Env (valvar e) (scons r (compvar e)).
Definition lawful {I} (e:env I) := (forall i,admissible (valvar e i)) /\ (forall i,admissible (compvar e i)).

Section types.
(* The observation and admissible computation spans must be supplied before
   this interpretation becomes a model of a programming logic. *)
Context (ground:forall I:Set,@family cm I) (packets:forall I:Set,@family vl I).
Context (value_sort:forall I:Set,@family vl I->Prop) (answer:forall I:Set,@family cm I->Prop).
Fixpoint valueT (A:vty) {I:Set} (e:env I) {struct A} : @family vl I :=
 match A with
 | var_vty x=>valvar e x
 | TBool=>fun n J f w xs=>exists b,forall i,xs i=(if b:bool then VTru else VFls)
 | TProd A B=>fun n J f w xs=>exists ys zs,(forall i,xs i=VPair(ys i)(zs i)) /\ valueT A e n J f w ys /\ valueT B e n J f w zs
 | TU B=>fun n J f w xs=>exists ms,(forall i,xs i=VThunk(ms i)) /\ compT B e n J f w ms
 | TCase A=>key (valueT A e)
 | TOSum=>packets I
 end
with compT (B:cty) {I:Set} (e:env I) {struct B} : @family cm I :=
 match B with
 | var_cty x=>compvar e x
 | TObs=>ground I
 | TArr A B=>throughout (fun n J f w ms=>forall xs, valueT A e n J f w xs->
      compT B e n J f w (fun i=>App(ms i)(xs i)))
 | TAllV B=>throughout (fun n J f w ms=>forall (As:J->vty)(r:@family vl J),admissible r->value_sort J r->
     compT B (addV r (project f e)) n J identifier w (fun i=>TAppV(ms i)(As i)))
 | TAllC B=>throughout (fun n J f w ms=>forall (Bs:J->cty)(r:@family cm J),admissible r->answer J r->
     compT B (addC r (project f e)) n J identifier w (fun i=>TAppC(ms i)(Bs i)))
 end.

Lemma value_bool {I} (e:env I) : admissible (valueT TBool e).
Proof. split;[intros n J f w x (b & B) K g;exists b;intro i;apply B|split;[intros n J f w u xs F E;exact E|intros n J f w xs E;exact E]]. Qed.
Lemma value_prod I (e:env I) A B : admissible (valueT A e) -> admissible (valueT B e) ->
 admissible (valueT (TProd A B) e).
Proof.
 intros [Na [Pa Da]] [Nb [Pb Db]];split.
 - intros n J f w xs (ys & zs & X & Y & Z) K g. exists (compose ys g),(compose zs g).
   split;[intro i;apply X|];split;[apply Na,Y|apply Nb,Z].
 - split.
   + intros n J f w u xs F (ys & zs & X & Y & Z);exists ys,zs;split;[exact X|];split;[eapply Pa|eapply Pb];eassumption.
   + intros n J f w xs (ys & zs & X & Y & Z);exists ys,zs;split;[exact X|];split;[apply Da,Y|apply Db,Z].
Qed.
Lemma value_thunk I (e:env I) B : admissible (compT B e) -> admissible (valueT (TU B) e).
Proof.
 intros [Nm [Pm Dm]];split.
 - intros n J f w xs (ms & X & M) K g;exists (compose ms g);split;[intro i;apply X|apply Nm,M].
 - split.
   + intros n J f w u xs F (ms & X & M);exists ms;split;[exact X|eapply Pm;eassumption].
   + intros n J f w xs (ms & X & M);exists ms;split;[exact X|apply Dm,M].
Qed.
Theorem types_natural (G:forall I,admissible (ground I)) (D:forall I,admissible (packets I)) :
 (forall A I (e:env I),lawful e->admissible (valueT A e)) /\
 (forall B I (e:env I),lawful e->admissible (compT B e)).
Proof.
 apply vty_cty_ind;intros.
 - apply H.
 - apply value_bool.
 - apply value_prod;auto.
 - apply value_thunk;auto.
 - split;[apply key_natural|split;[apply key_persistent|apply key_down]].
 - apply D.
 - apply H.
 - apply G.
 - apply throughout_good.
 - apply throughout_good.
 - apply throughout_good.
Qed.
End types.
Print Assumptions types_natural.
