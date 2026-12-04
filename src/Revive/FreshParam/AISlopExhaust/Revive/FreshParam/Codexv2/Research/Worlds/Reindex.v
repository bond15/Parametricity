(* Interpreting a type over selected executions commutes with interpreting
   it first and selecting after. This includes OSum below both universal
   quantifiers and in any argument type. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families.

Definition equivalent {X I} (R S:@family X I) := forall n J f w x,R n J f w x <-> S n J f w x.
Lemma describes_ext n I (R S:@family vl I) d : equivalent R S -> describes n d R <-> describes n d S.
Proof.
 intro E;induction n as [|n IH];[reflexivity|].
 destruct d as [d F];cbn;rewrite (IH d);apply and_iff_compat_l.
 split;intros T J f w xs;[rewrite <-(E n J f w xs)|rewrite (E n J f w xs)];apply T.
Qed.
Definition tracks {I J:Set} (f:J->I) (d:env J) (e:env I) :=
 (forall i,equivalent (valvar d i) (along f (valvar e i))) /\
 (forall i,equivalent (compvar d i) (along f (compvar e i))).
Lemma tracks_project (I J K:Set) (f:J->I) d e (g:K->J): tracks f d e ->
 tracks identifier (project g d) (project (compose f g) e).
Proof. intros [V C];split;intros i n T h w x;[apply (V i n T (compose g h))|apply (C i n T (compose g h))]. Qed.
Lemma tracks_v I (d e:env I) r : tracks identifier d e -> tracks identifier (addV r d) (addV r e).
Proof. intros [V C];split;[intros [|i];[intros n T h w x;reflexivity|apply V]|apply C]. Qed.
Lemma tracks_c I (d e:env I) r : tracks identifier d e -> tracks identifier (addC r d) (addC r e).
Proof. intros [V C];split;[apply V|intros [|i];[intros n T h w x;reflexivity|apply C]]. Qed.

Section commute.
Context (ground:forall I:Set,@family cm I) (packets:forall I:Set,@family vl I) (value_sort:forall I:Set,@family vl I->Prop) (answer:forall I:Set,@family cm I->Prop).
Context (G:forall (I J:Set)(f:J->I),equivalent (ground J) (along f (ground I))).
Context (Packet:forall (I J:Set)(f:J->I),equivalent (packets J) (along f (packets I))).
Local Notation V:= (valueT ground packets value_sort answer).
Local Notation C:= (compT ground packets value_sort answer).
Theorem types_project :
 (forall A (I J:Set)(f:J->I)(d:env J)(e:env I),tracks f d e -> equivalent (V A d) (along f (V A e))) /\
 (forall B (I J:Set)(f:J->I)(d:env J)(e:env I),tracks f d e -> equivalent (C B d) (along f (C B e))).
Proof.
 apply vty_cty_ind.
 - intros i I J f d e [M _];apply M.
 - intros I J f d e T n K g w xs;reflexivity.
 - intros A HA B HB I J f d e T n K g w xs;cbn.
   split;intros (ys & zs & E & L & R);exists ys,zs;split;[exact E|split|exact E|split].
   + apply (HA _ _ _ _ _ T),L.
   + apply (HB _ _ _ _ _ T),R.
   + apply (HA _ _ _ _ _ T),L.
   + apply (HB _ _ _ _ _ T),R.
 - intros B HB I J f d e T n K g w xs;cbn.
   split;intros (ms & E & H);exists ms;split;try exact E;apply (HB _ _ _ _ _ T),H.
 - intros A HA I J f d e T n K g w xs;unfold along;cbn [valueT].
   assert (D:equivalent (along g (V A d)) (along (compose f g) (V A e))) by
    (intros i L h u z;apply (HA _ _ _ _ _ T i L (compose g h))).
   split;intros (a & l & H & X & S);exists a,l;split;[exact H|split|exact H|split];try exact X.
   + apply (describes_ext _ _ _ _ _ D),S.
   + apply (describes_ext _ _ _ _ _ D),S.
 - intros I J f d e T;apply Packet.
 - intros i I J f d e [_ M];apply M.
 - intros I J f d e T;apply G.
 - intros A HA B HB I J f d e T n K g w xs;split;intros H L h k u F ys Y.
   + apply (HB _ _ _ _ _ T k L (compose g h));apply (H L h k u F ys);apply (HA _ _ _ _ _ T k L (compose g h)),Y.
   + apply (HB _ _ _ _ _ T k L (compose g h));apply (H L h k u F ys);apply (HA _ _ _ _ _ T k L (compose g h)),Y.
 - intros B HB I J f d e T n K g w xs;split;intros H L h k u F As r R S.
   all: pose proof (tracks_v _ _ _ r (tracks_project _ _ _ _ _ _ (compose g h) T)) as E;
    apply (HB _ _ _ _ _ E k L identifier);apply (H L h k u F As r R S).
 - intros B HB I J f d e T n K g w xs;split;intros H L h k u F Bs r R S.
   all: pose proof (tracks_c _ _ _ r (tracks_project _ _ _ _ _ _ (compose g h) T)) as E;
    apply (HB _ _ _ _ _ E k L identifier);apply (H L h k u F Bs r R S).
Qed.
End commute.
Print Assumptions types_project.
