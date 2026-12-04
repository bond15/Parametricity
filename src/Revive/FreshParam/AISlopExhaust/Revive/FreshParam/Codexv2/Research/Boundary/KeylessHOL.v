(* A finite-type higher-order calculus over the split native interfaces.
   The public interpretation of a formula only has public variables. *)
From Stdlib Require Import List.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import PublicPredicates.
Import ListNotations.
Local Notation truth_sort := (identical truth).

Definition unit_space : space.
Proof. exact (Space unit (fun _ _=>True) (fun _=>I) (fun _ _ _=>I) (fun _ _ _ _ _=>I)). Defined.
Definition pairs (A B:space) : space.
Proof.
 refine (Space (carrier A * carrier B) (fun x y => same (fst x) (fst y) /\ same (snd x) (snd y)) _ _ _).
 - intros;split;apply reflex.
 - intros x y [X Y];split;[exact (sym X)|exact (sym Y)].
 - intros x y z [X Y] [U V];split;[exact (trans X U)|exact (trans Y V)].
Defined.
Definition both {A B C D} (f:map A C) (g:map B D) : map (pairs A B) (pairs C D).
Proof.
 refine (Map (pairs A B) (pairs C D) (fun x=>(run f (fst x),run g (snd x))) _).
 intros x y [X Y];split;[apply respects,X|apply respects,Y].
Defined.
Definition product (G A:presentation) : presentation.
Proof.
 refine (Presentation (pairs (ordinary G) (ordinary A)) (pairs (public G) (public A))
  (both (expose G) (expose A)) (both (recover G) (recover A)) _ _).
 - intros [g a];split;apply recover_expose.
 - intros [g a];split;apply expose_recover.
Defined.

Record square (G A:presentation) := Square {
 private_denotation : map (ordinary G) (ordinary A);
 public_denotation : map (public G) (public A);
 natural : forall g h,agrees G g h -> agrees A (run public_denotation g) (run private_denotation h)
}.
Arguments private_denotation {_ _} _.
Arguments public_denotation {_ _} _.
Arguments natural {_ _} _ {_ _} _.
Definition const {G A} (x:carrier (ordinary A)) (z:carrier (public A)) (E:agrees A z x) : square G A.
Proof.
 refine (Square G A (Map _ (ordinary A) (fun _=>x) (fun _ _ _=>reflex x))
     (Map _ (public A) (fun _=>z) (fun _ _ _=>reflex z)) (fun _ _ _=>E)).
Defined.
Definition substitution {G D A} (u:square D A) (s:square G D) : square G A :=
 Square G A (compose (private_denotation u) (private_denotation s))
  (compose (public_denotation u) (public_denotation s)) (fun _ _ E=>natural u (natural s E)).
Definition newest {G A} : square (product G A) A.
Proof.
 exact (Square (product G A) A (Map (pairs (ordinary G) (ordinary A)) (ordinary A) snd (fun _ _ E=>proj2 E))
  (Map (pairs (public G) (public A)) (public A) snd (fun _ _ E=>proj2 E)) (fun _ _ E=>proj2 E)).
Defined.
Definition older {G A} : square (product G A) G.
Proof.
 exact (Square (product G A) G (Map (pairs (ordinary G) (ordinary A)) (ordinary G) fst (fun _ _ E=>proj1 E))
  (Map (pairs (public G) (public A)) (public G) fst (fun _ _ E=>proj1 E)) (fun _ _ E=>proj1 E)).
Defined.
Definition apply_in {G A B:space} (f:map G (function_space A B)) (x:map G A) : map G B.
Proof.
 refine (Map G B (fun g=>run (run f g) (run x g)) _).
 intros g h E;exact (trans (respects f E (run x g)) (respects (run f h) (respects x E))).
Defined.
Definition application {G A B} (f:square G (arrows A B)) (x:square G A) : square G B.
Proof.
 refine (Square G B (apply_in (private_denotation f) (private_denotation x))
  (apply_in (public_denotation f) (public_denotation x)) _).
 intros g h E;exact (proj1 (agrees_at_functions A B _ _) (natural f E) _ _ (natural x E)).
Defined.
Definition curry_in {G A B:space} (f:map (pairs G A) B) : map G (function_space A B).
Proof.
 refine (Map G (function_space A B)
   (fun g=>Map A B (fun x=>run f (g,x)) (fun x y E=>respects f (x:=(g,x)) (y:=(g,y)) (conj (reflex g) E))) _).
 intros g h E x;exact (respects f (x:=(g,x)) (y:=(h,x)) (conj E (reflex x))).
Defined.
Definition abstraction {G A B} (f:square (product G A) B) : square G (arrows A B).
Proof.
 refine (Square G (arrows A B) (curry_in (private_denotation f)) (curry_in (public_denotation f)) _).
 intros g h E;apply agrees_at_functions;intros z x Z;exact (natural f (g:=(g,z)) (h:=(h,x)) (conj E Z)).
Defined.
Definition implication_in {G:space} (p q:map G truth) : map G truth.
Proof.
 refine (Map G truth (fun x=>run p x -> run q x) _).
 intros x y E;pose proof (respects p E) as P;pose proof (respects q E) as Q;cbn in P,Q|-*;tauto.
Defined.
Definition implication {G} (p q:square G truth_sort) : square G truth_sort.
Proof.
 refine (Square G truth_sort (implication_in (private_denotation p) (private_denotation q))
  (implication_in (public_denotation p) (public_denotation q)) _).
 intros g h E;pose proof (natural p E) as P;pose proof (natural q E) as Q;cbn in P,Q|-*;unfold agrees in *;cbn in *;tauto.
Defined.
Definition equality_in {G A:space} (p q:map G A) : map G truth.
Proof.
 refine (Map G truth (fun x=>same (run p x) (run q x)) _).
 intros x y E;split;intro V;[exact (trans (sym (respects p E)) (trans V (respects q E)))|
 exact (trans (respects p E) (trans V (sym (respects q E))))].
Defined.
Lemma equality_square A z w x y : agrees A z x -> agrees A w y -> (same z w <-> same x y).
Proof.
 intros Z W;split;intro E.
 - apply agreement_by_recovery in Z,W;exact (trans (sym Z) (trans (respects (recover A) E) W)).
 - exact (trans Z (trans (respects (expose A) E) (sym W))).
Qed.
Definition equality {G A} (p q:square G A) : square G truth_sort.
Proof.
 refine (Square G truth_sort (equality_in (private_denotation p) (private_denotation q))
  (equality_in (public_denotation p) (public_denotation q)) _).
 intros g h E;apply (equality_square A);[apply natural,E|apply natural,E].
Defined.
Definition forall_in {G A:space} (p:map (pairs G A) truth) : map G truth.
Proof.
 refine (Map G truth (fun g=>forall a,run p (g,a)) _).
 intros g h E;split;intros H a;apply (respects p (x:=(g,a)) (y:=(h,a)) (conj E (reflex a)));apply H.
Defined.
Definition universal {G A} (p:square (product G A) truth_sort) : square G truth_sort.
Proof.
 refine (Square G truth_sort (forall_in (private_denotation p)) (forall_in (public_denotation p)) _).
 intros g h E;apply (PublicPredicates.universal A);intros z x Z;exact (natural p (g:=(g,z)) (h:=(h,x)) (conj E Z)).
Defined.

(* The signature may include value sorts, open computation sorts, truth
   and finite function spaces. Each nonlogical constant supplies a pair
   of actual denotations and a proof that the native graph relates them. *)
Inductive term : presentation -> presentation -> Type :=
| TConst G A (x:carrier (ordinary A)) (z:carrier (public A)) : agrees A z x -> term G A
| TVar G A : term (product G A) A
| TWeak G A B : term G B -> term (product G A) B
| TApp G A B : term G (arrows A B) -> term G A -> term G B
| TLam G A B : term (product G A) B -> term G (arrows A B)
| TEq G A : term G A -> term G A -> term G truth_sort
| TImp G : term G truth_sort -> term G truth_sort -> term G truth_sort
| TAll G A : term (product G A) truth_sort -> term G truth_sort.
Arguments TConst {G A} _ _ _.
Arguments TVar {G A}.
Arguments TWeak {G A B} _.
Arguments TApp {G A B} _ _.
Arguments TLam {G A B} _.
Arguments TEq {G A} _ _.
Arguments TImp {G} _ _.
Arguments TAll {G A} _.

Fixpoint interpret {G A} (t:term G A) : square G A :=
 match t with
 | TConst x z P=> const x z P
 | TVar => newest
 | TWeak p => substitution (interpret p) older
 | TApp f x=>application (interpret f) (interpret x)
 | TLam p=>abstraction (interpret p)
 | TEq p q=>equality (interpret p) (interpret q)
 | TImp p q=>implication (interpret p) (interpret q)
 | TAll p=>universal (interpret p)
 end.
Theorem fundamental {G A} (t:term G A) z x : agrees G z x ->
 agrees A (run (public_denotation (interpret t)) z) (run (private_denotation (interpret t)) x).
Proof. exact (natural (interpret t)). Qed.
Definition public_truth {G} (p:term G truth_sort) z := run (public_denotation (interpret p)) z.
Definition private_truth {G} (p:term G truth_sort) x := run (private_denotation (interpret p)) x.
Definition private_consequence {G} (H:list (term G truth_sort)) (p:term G truth_sort) :=
 forall x,(forall h,In h H -> private_truth h x) -> private_truth p x.
Definition public_consequence {G} (H:list (term G truth_sort)) (p:term G truth_sort) :=
 forall z,(forall h,In h H -> public_truth h z) -> public_truth p z.
Theorem consequence {G} (H:list (term G truth_sort)) p :
 private_consequence H p <-> public_consequence H p.
Proof.
 split;intros D x E.
 - pose (r:=recovered G x);apply (fundamental p _ _ r),D;intros h I;apply (fundamental h _ _ r),E,I.
 - pose (r:=exposed G x);apply (fundamental p _ _ r),D;intros h I;apply (fundamental h _ _ r),E,I.
Qed.
Print Assumptions fundamental.
Print Assumptions consequence.
