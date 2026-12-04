(* Adm as a logical operation, with an arbitrary free higher-order
   environment and independently interpreted binary relation operands.
   Equality of denotations is pointwise logical equivalence. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLRules Translate.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import
 PublicPredicates KeylessHOL ProgramPredicates.
From Revive.FreshParam.Codexv2.Research.Fibres Require Import Admissibility RelationFormers.
Import ListNotations.

Lemma extensional G B D T (R S:programs G B->programs D T->Prop) :
 (forall m n,R m n <-> S m n) -> (adm R <-> adm S).
Proof.
 intros E;split;intros [Bottom Closed];split.
 - apply E,Bottom.
 - intros xs ys x y X Y S0;apply E;eapply Closed;[exact X|exact Y|intro i;apply E,S0].
 - apply E,Bottom.
 - intros xs ys x y X Y S0;apply E;eapply Closed;[exact X|exact Y|intro i;apply E,S0].
Qed.

Lemma conjunction_iff (p q p' q':Prop) : (p <-> p') -> (q <-> q') -> (p /\ q <-> p' /\ q').
Proof. tauto. Qed.

Section predicate.
Context (G D:list vty) (B T:cty)
 (PG:Forall (fun A=>plV A=true) G) (PD:Forall (fun A=>plV A=true) D)
 (PB:plC B=true) (PT:plC T=true).
Local Notation L := (interface G B PG PB).
Local Notation R := (interface D T PD PT).
Definition relations := arrows L (arrows R (identical truth)).
Definition at_private (r:carrier (ordinary relations)) m n := PublicPredicates.run (PublicPredicates.run r m) n.
Definition at_public (r:carrier (public relations)) m n := PublicPredicates.run (PublicPredicates.run r m) n.
Lemma binary_square (r:carrier (public relations)) (s:carrier (ordinary relations)) :
 agrees relations r s -> forall z w x y,agrees L z x -> agrees R w y ->
 (at_public r z w <-> at_private s x y).
Proof.
 intros H z w x y ZX WY.
 pose proof (proj1 (agrees_at_functions _ _ _ _) H _ _ ZX) as F.
 exact (proj1 (agrees_at_functions _ _ _ _) F _ _ WY).
Qed.

Definition ordinary_Adm : map (ordinary relations) truth.
Proof.
 refine (Map _ truth (fun r=>adm (at_private r)) _).
 intros f g H;apply extensional;exact H.
Defined.
Definition public_Adm : map (public relations) truth.
Proof.
 refine (Map _ truth (fun r=>adm (at_public r)) _).
 intros f g H;apply extensional;exact H.
Defined.
Definition Adm : square relations (identical truth).
Proof.
 refine (Square relations (identical truth) ordinary_Adm public_Adm _).
 intros g h E;apply (transfer G D B T PG PD PB PT),binary_square,E.
Defined.

Lemma error_agrees A H PA PH :
 agrees (interface H A PH PA) (err (List.map trV H) (trC A)) (err H A).
Proof.
 exact (hat_represents H A PH PA Err (T_Err PL [] H A PA)).
Qed.
Definition ordinary_Pointed : map (ordinary relations) truth.
Proof. refine (Map _ truth (fun r=>at_private r (err G B) (err D T)) _);intros f g H;apply H. Defined.
Definition public_Pointed : map (public relations) truth.
Proof. refine (Map _ truth (fun r=>at_public r (err _ _) (err _ _)) _);intros f g H;apply H. Defined.
Definition Pointed : square relations (identical truth).
Proof.
 refine (Square relations (identical truth) ordinary_Pointed public_Pointed _).
 intros g h E;exact (binary_square _ _ E _ _ _ _ (error_agrees _ _ _ _) (error_agrees _ _ _ _)).
Defined.
Definition conjunction_map {X} (a b:map X truth) : map X truth.
Proof.
 refine (Map X truth (fun x=>PublicPredicates.run a x /\ PublicPredicates.run b x) _).
 intros x y E;apply conjunction_iff;[exact (respects a E)|exact (respects b E)].
Defined.
Definition computation : square relations (identical truth).
Proof.
 refine (Square relations (identical truth) (conjunction_map ordinary_Pointed ordinary_Adm)
  (conjunction_map public_Pointed public_Adm) _).
 intros x y E;apply conjunction_iff;[exact (natural Pointed E)|exact (natural Adm E)].
Defined.

(* This is the interpretation of PAdm B T r, over any previous logical
   variables and predicates, with the argument interpreted compositionally. *)
Definition admits_relation {X} (r:square X relations) : square X (identical truth) := substitution Adm r.
Definition is_computation_relation {X} (r:square X relations) : square X (identical truth) := substitution computation r.
Theorem comparison X (r:square X relations) z x : agrees X z x ->
 (PublicPredicates.run (public_denotation (is_computation_relation r)) z <->
  PublicPredicates.run (private_denotation (is_computation_relation r)) x).
Proof. exact (natural (is_computation_relation r)). Qed.
End predicate.
Print Assumptions Adm.
Print Assumptions comparison.
