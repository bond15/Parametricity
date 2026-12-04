(* An ordinary higher-order natural-deduction calculus. The source and
   public theories differ only in the evidence for ground equations. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLRules Translate CtxEquiv.
From Revive.FreshParam.Codex.Abstraction.Conservativity Require Transfer.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import
 PublicPredicates KeylessHOL ProgramPredicates KeylessPaper.
Import ListNotations.
Local Notation truth_sort := (identical truth).
Definition formula G := term G truth_sort.
Definition instance {G A} (p:formula (product G A)) (x:term G A) : formula G := TApp (TLam p) x.
Definition axioms := forall G,formula G->Prop.

Inductive proves (Ax:axioms) : forall G,list (formula G)->formula G->Prop :=
| hypothesis G H p : In p H -> proves Ax G H p
| nonlogical G H p : Ax G p -> proves Ax G H p
| imp_intro G H p q : proves Ax G (p::H) q -> proves Ax G H (TImp p q)
| imp_elim G H p q : proves Ax G H (TImp p q) -> proves Ax G H p -> proves Ax G H q
| all_intro G H A p : proves Ax (product G A) (List.map TWeak H) p -> proves Ax G H (TAll p)
| all_elim G H A p (x:term G A) : proves Ax G H (TAll p) -> proves Ax G H (instance p x)
| eq_refl G H A (x:term G A) : proves Ax G H (TEq x x)
| leibniz G H A (x y:term G A) p : proves Ax G H (TEq x y) -> proves Ax G H (instance p x) ->
    proves Ax G H (instance p y).

Theorem map_proof Ax Bx (primitive:forall G H p,Ax G p -> proves Bx G H p) G H p :
 proves Ax G H p -> proves Bx G H p.
Proof. induction 1;eauto using proves. Qed.

Theorem public_sound Ax (atoms:forall G p,Ax G p -> public_consequence [] p) G H p :
 proves Ax G H p -> public_consequence H p.
Proof.
 induction 1 as [G H p I|G H p A|G H p q P IH|G H p q P IH Q J|G H A p P IH|G H A p x P IH|G H A x|G H A x y p P IH Q J];intros g F.
 - apply F,I.
 - apply atoms;[exact A|intros h []].
 - intros U;apply IH;intros h [<-|I];[exact U|apply F,I].
 - exact (IH g F (J g F)).
 - intro a;apply (IH (g,a));intros h I;apply in_map_iff in I as [q [<- I]];apply F,I.
 - exact (IH g F (run (public_denotation (interpret x)) g)).
 - apply reflex.
 - pose proof (IH g F) as E.
   pose proof (respects (public_denotation (interpret p))
     (x:=(g,run (public_denotation (interpret x)) g))
     (y:=(g,run (public_denotation (interpret y)) g)) (conj (reflex g) E)) as V.
   exact (proj1 V (J g F)).
Qed.
Theorem private_sound Ax (atoms:forall G p,Ax G p -> private_consequence [] p) G H p :
 proves Ax G H p -> private_consequence H p.
Proof.
 intro P;apply consequence;apply (public_sound Ax);[|exact P].
 intros D q A;apply consequence,atoms,A.
Qed.

(* A source ground equation may concern arbitrary open PL computations.
   Every occurrence still has its unwrapped hat translation as its public
   constant. The public axiom has only native contextual evidence. *)
Inductive source_axiom (D:presentation) : formula D->Prop :=
| source_equality G B PG PB m n M N :
    G ⨾ [] ⨾ [] ⊩ PEqC B m n ->
    source_axiom D (TEq (@hat G B PG PB D m M) (hat G B PG PB n N)).
Definition native_program {D} G B PG PB x z (P:agrees (interface G B PG PB) z x) : term D _ :=
 @TConst D (interface G B PG PB) x z P.
Inductive public_axiom (D:presentation) : formula D->Prop :=
| observational_equality G B PG PB x y z w P Q :
  ctx_equiv FPL (List.map trV G) (WG G B (proj1_sig z)) (WG G B (proj1_sig w)) (trC B) ->
  public_axiom D (TEq (native_program G B PG PB x z P) (native_program G B PG PB y w Q)).

Theorem public_axioms_valid D p : public_axiom D p -> public_consequence [] p.
Proof.
 intros A;destruct A;intros g _;apply public_equality;assumption.
Qed.
Theorem public_derivations_sound G H p : proves public_axiom G H p -> public_consequence H p.
Proof. apply public_sound,public_axioms_valid. Qed.
Theorem translate G H p : proves source_axiom G H p -> proves public_axiom G H p.
Proof.
 apply map_proof;intros D K q A;destruct A as [U B PG PB m n M N E].
 apply nonlogical;unfold hat;apply observational_equality;exact (Transfer.wrapped U B m n PG PB M N E).
Qed.
Theorem adequacy G H p : proves source_axiom G H p -> public_consequence H p.
Proof. intro E;apply public_derivations_sound,translate,E. Qed.
Print Assumptions map_proof.
Print Assumptions public_derivations_sound.
Print Assumptions translate.
Print Assumptions adequacy.
