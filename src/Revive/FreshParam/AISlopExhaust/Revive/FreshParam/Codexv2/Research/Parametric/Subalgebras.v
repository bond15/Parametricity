(* A computation relation can be an admissible subalgebra of the product
   of its endpoint types. In open syntax, allocation is the binding
   operation from a family at Case A :: G to a family at G. This definition
   validates native contextual equality by congruence, without a CIU theorem. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
Import ListNotations.

Definition tuple (I : Type) := I -> cm.
Definition relation (I : Type) := list vty -> tuple I -> Prop.
Definition typed_tuple {I} (types : I -> cty) G (x : tuple I) :=
  forall i, FPL ∣ [] ∣ G ⊢c x i : types i.
Definition equal_tuple {I} (types : I -> cty) G (x y : tuple I) :=
  forall i, ctx_equiv FPL G (x i) (y i) (types i).

Record subalgebra {I} (types:I -> cty) (P : relation I) : Prop := {
  respects : forall G x y, equal_tuple types G x y -> P G x -> P G y;
  allocate_together : forall G A x, typed_tuple types (TCase A :: G) x ->
      P (TCase A :: G) x -> P G (fun i => New A (x i));
  limits : forall G (xs:nat -> tuple I) x, typed_tuple types G x ->
      (forall n, typed_tuple types G (xs n)) ->
      (forall i, limit [] (fun n => xs n i) (x i)) ->
      (forall n, P G (xs n)) -> P G x
}.
Arguments respects {_ _ _} _ _ _ _ _ _.
Arguments allocate_together {_ _ _} _ _ _ _ _ _.
Arguments limits {_ _ _} _ _ _ _ _ _ _ _.

Definition eq_at B : relation bool := fun G x => ctx_equiv FPL G (x true) (x false) B.
Theorem diagonal_subalgebra B : subalgebra (fun _ => B) (eq_at B).
Proof.
 constructor.
 - intros G x y E H. unfold eq_at in *. eapply ctx_equiv_trans; [apply ctx_equiv_sym,E|].
   eapply ctx_equiv_trans; [apply H|apply E].
 - intros G A x _ H. exact (ctx_equiv_cong _ _ _ _ _ (CNew A CHole) _ _ H
      ltac:(constructor;[reflexivity|constructor])).
 - intros G xs x Xt T L H. apply (contextual_observations_exact _ _ _ _ (Xt true) (Xt false)).
   eapply contextual_chain_closed; [apply (L true)|apply (L false)|]. intros n.
   apply (contextual_observations_exact _ _ _ _ (T n true) (T n false)),H.
Qed.

Definition pull {I J} (u:J -> I) (P:relation J) : relation I :=
 fun G x => P G (fun j => x (u j)).
Theorem reindex_subalgebra {I J} (T:I -> cty) (u:J -> I) P :
 subalgebra (fun j => T (u j)) P -> subalgebra T (pull u P).
Proof.
 intros S. constructor.
 - intros G x y E H. exact (respects S G _ _ (fun j => E (u j)) H).
 - intros G A x T' H. exact (allocate_together S G A _ (fun j => T' (u j)) H).
 - intros G xs x Xt Tn L H. exact (limits S G _ _ (fun j => Xt (u j))
      (fun n j => Tn n (u j)) (fun j => L (u j)) H).
Qed.

Theorem intersection_subalgebra {I K} (T:I -> cty) (P:K -> relation I) :
 (forall k, subalgebra T (P k)) -> subalgebra T (fun G x => forall k,P k G x).
Proof.
 intros S. constructor.
 - intros G x y E H k;exact (respects (S k) G x y E (H k)).
 - intros G A x Tx H k;exact (allocate_together (S k) G A x Tx (H k)).
 - intros G xs x Tx Tn L H k;exact (limits (S k) G xs x Tx Tn L (fun n => H n k)).
Qed.

(* Guarded implication needs extension along the fresh binder, precisely
   the ordinary persistence condition on parameter propositions. *)
Theorem guarded_subalgebra {I} (T:I -> cty) P (guard:list vty -> Prop) :
 (forall G A, guard G -> guard (TCase A::G)) ->
 subalgebra T P -> subalgebra T (fun G x => guard G -> P G x).
Proof.
 intros persist S. constructor.
 - intros G x y E H J;exact (respects S G x y E (H J)).
 - intros G A x Tx H J;exact (allocate_together S G A x Tx (H (persist G A J))).
 - intros G xs x Tx Tn L H J;exact (limits S G xs x Tx Tn L (fun n => H n J)).
Qed.

(* A computation map may be used for reindexing a relation precisely when
   it respects equality, allocation, and limits. These are properties of
   the map fixed before choosing the relation. *)
Record morphism (A B:cty) (f:list vty -> cm -> cm) := {
  map_typed : forall G m, FPL ∣ [] ∣ G ⊢c m : A -> FPL ∣ [] ∣ G ⊢c f G m : B;
  map_equal : forall G m n, ctx_equiv FPL G m n A -> ctx_equiv FPL G (f G m) (f G n) B;
  map_new : forall G V m, FPL ∣ [] ∣ TCase V :: G ⊢c m : A ->
     ctx_equiv FPL G (New V (f (TCase V::G) m)) (f G (New V m)) B;
  map_limits : forall G xs x, limit [] xs x -> limit [] (fun n => f G (xs n)) (f G x)
}.

Theorem inverse_image {I} (T U:I -> cty) f P :
 (forall i, morphism (T i) (U i) (f i)) -> subalgebra U P ->
 subalgebra T (fun G x => P G (fun i => f i G (x i))).
Proof.
 intros M S. constructor.
 - intros G x y E H. eapply (respects S);[intro i;apply (map_equal _ _ _ (M i)),E|exact H].
 - intros G A x Tx H.
   eapply (respects S G (fun i => New A (f i (TCase A::G) (x i)))).
   + intro i; apply (map_new _ _ _ (M i)),Tx.
   + apply (allocate_together S);[intro i;apply (map_typed _ _ _ (M i)),Tx|exact H].
 - intros G xs x Tx Tn L H. eapply (limits S G (fun n i => f i G (xs n i))).
   + intro i;apply (map_typed _ _ _ (M i)),Tx.
   + intros n i; apply (map_typed _ _ _ (M i)),Tn.
   + intro i;apply (map_limits _ _ _ (M i)),L.
   + exact H.
Qed.
Print Assumptions diagonal_subalgebra.
Print Assumptions inverse_image.
