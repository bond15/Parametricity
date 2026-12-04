(* Type universals in an indexed higher-order interpretation. The two
   index sets are concrete Rocq types of FPL type expressions. Introduction
   uses a fresh index; elimination interprets the actual PL syntactic
   type expression in the current two-sorted substitution. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Translate.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import PublicPredicates KeylessHOL.
Import ListNotations.

Inductive kind := positive | negative.
Definition ty k := match k with positive=>vty | negative=>cty end.
Record assignment := Assign {pos:nat->vty;neg:nat->cty}.
Definition add k : assignment -> ty k -> assignment := match k as k return assignment->ty k->assignment with
 | positive=>fun a T=>Assign (scons T (pos a)) (neg a)
 | negative=>fun a T=>Assign (pos a) (scons T (neg a)) end.
Definition tail k a := match k with
 | positive=>Assign (fun i=>pos a (S i)) (neg a)
 | negative=>Assign (pos a) (fun i=>neg a (S i)) end.
Lemma tail_add k a t : tail k (add k a t)=a.
Proof. destruct k,a;reflexivity. Defined.
Definition eval_type k a : ty k->ty k := match k with
| positive=>subst_vty (pos a) (neg a) | negative=>subst_cty (pos a) (neg a) end.
Definition source k : ty k->Prop := match k with positive=>fun A=>plV A=true | negative=>fun B=>plC B=true end.
Record collection := Collection {
 member:forall k,ty k->Prop;
 realizes:forall a,(forall i,member positive (pos a i)) -> (forall i,member negative (neg a i)) ->
 forall k t,source k t -> member k (eval_type k a t)
}.
Definition admits U a := (forall i,member U positive (pos a i)) /\ (forall i,member U negative (neg a i)).
Definition native := Collection (fun _ _=>True) (fun _ _ _ _ _ _=>I).
Definition pure : collection.
Proof. refine (Collection source _);intros a V C [|] T P;[apply (proj1 pl_subst)|apply (proj2 pl_subst)];[split| |split|];assumption. Defined.
Lemma accepts U k a t : admits U a -> member U k t -> admits U (add k a t).
Proof.
 intros [V C] X;destruct k;split;intros [|i];cbn;auto.
Qed.

Definition ground a p := subst_ltm (pos a) (neg a) var_vl var_ltm p.
Definition instance k : ltm->ty k->ltm := match k with positive=>instP_vty | negative=>instP_cty end.
Definition lift k := match k with positive=>lift_vty | negative=>lift_cty end.
Theorem ground_instance k a p t : ground a (instance k p t)=ground (add k a (eval_type k a t)) p.
Proof.
 destruct k;cbn;unfold ground,instP_vty,instP_cty;rewrite substSubst_ltm;apply ext_ltm;intros [|i];reflexivity.
Qed.
Theorem ground_weaken k a p : ground a (lift k p)=ground (tail k a) p.
Proof. destruct k;unfold ground,lift,lift_vty,lift_cty;rewrite renSubst_ltm;apply ext_ltm;reflexivity. Qed.

(* The environment and denotations may depend on all prior type choices. *)
Definition context := assignment->presentation.
Definition statement (G:context) := forall a,square (G a) (identical truth).
Definition under k (G:context) a := G (tail k a).
Definition shifted {G} k (p:statement G) : statement (under k G) := fun a=>p (tail k a).
Definition at_type {G:context} k (p:statement (under k G)) a (T:ty k) : square (G a) (identical truth).
Proof.
 pose (q:=p (add k a T));unfold under in q;rewrite tail_add in q;exact q.
Defined.
Lemma at_type_on_shift {G} k (p:statement G) a T : at_type k (shifted k p) a T=p a.
Proof. destruct k,a;reflexivity. Defined.

Definition universal_map {S:space} {X:Type} (good:X->Prop) (F:X->map S truth) : map S truth.
Proof.
 refine (Map S truth (fun g=>forall x,good x->run (F x) g) _).
 intros g h E;split;intros H x Tx;apply (respects (F x) E),H,Tx.
Defined.
Definition universal {G:context} (U:collection) k (p:statement (under k G)) : statement G.
Proof.
 intro a;refine (Square (G a) (identical truth)
  (universal_map (member U k) (fun T=>private_denotation (at_type k p a T)))
  (universal_map (member U k) (fun T=>public_denotation (at_type k p a T))) _).
 intros z x E;split;intros H T MT;apply (natural (at_type k p a T) E),H,MT.
Defined.
Definition instantiate {G:context} k (p:statement (under k G)) (A:ty k) : statement G :=
 fun a=>at_type k p a (eval_type k a A).
Definition public_truth {G} (p:statement G) a z := run (public_denotation (p a)) z.
Definition private_truth {G} (p:statement G) a x := run (private_denotation (p a)) x.
Theorem comparison {G:context} U k (p:statement (under k G)) a z x : agrees (G a) z x ->
 (public_truth (universal U k p) a z <-> private_truth (universal U k p) a x).
Proof. exact (natural (universal U k p a)). Qed.
Definition entails {G} U (H:list (statement G)) (p:statement G) :=
 forall a,admits U a -> forall z,(forall h,In h H -> public_truth h a z) -> public_truth p a z.
Lemma introduce {G:context} U k H (p:statement (under k G)) :
 entails U (List.map (shifted k) H) p -> entails U H (universal U k p).
Proof.
 intros D a A z Hs T Mt.
 destruct k,a;cbn [public_truth universal universal_map at_type];unfold at_type;cbn.
 - apply (D (add positive (Assign pos0 neg0) T) (accepts U positive _ _ A Mt) z);intros h I;apply in_map_iff in I as [w [<- I]];apply Hs,I.
 - apply (D (add negative (Assign pos0 neg0) T) (accepts U negative _ _ A Mt) z);intros h I;apply in_map_iff in I as [w [<- I]];apply Hs,I.
Qed.
Lemma eliminate {G:context} U k H (p:statement (under k G)) t : source k t ->
 entails U H (universal U k p) -> entails U H (instantiate k p t).
Proof.
 intros St All a [V C] z Hs.
 exact (All a (conj V C) z Hs (eval_type k a t) (realizes U a V C k t St)).
Qed.
Print Assumptions ground_instance.
Print Assumptions comparison.
Print Assumptions introduce.
Print Assumptions eliminate.
