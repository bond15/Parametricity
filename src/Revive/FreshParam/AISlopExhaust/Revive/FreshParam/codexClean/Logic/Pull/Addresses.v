(* A physical key identifies a logical allocation and the serial number of
   its incarnation. A table assigns at most one entry to each physical key. *)
From Stdlib Require Import List Lia PeanoNat Arith.Cantor.
Import ListNotations.

Definition logical p := fst (Cantor.of_nat p).
Definition physical i serial := Cantor.to_nat (i,serial).
Lemma logical_physical i k : logical (physical i k) = i.
Proof. unfold logical,physical. rewrite Cantor.cancel_of_to; reflexivity. Qed.

Definition keys {A:Type} (d:list (nat*A)) := map fst d.
Definition older {A:Type} (d:list (nat*A)) := forall i e, In (i,e) d -> snd (Cantor.of_nat i)<length d.
Definition good_keys {A:Type} (d:list (nat*A)) := NoDup (keys d) /\ older d.
Lemma good_empty {A}:good_keys ([]:list (nat*A)).
Proof. split;[constructor|intros i e H;inversion H]. Qed.
Lemma good_push {A} a (d:list (nat*A)) e : good_keys d -> good_keys ((physical a (length d),e)::d).
Proof.
 intros [D O]. assert (S:snd (Cantor.of_nat (physical a (length d)))=length d) by (unfold physical;rewrite Cantor.cancel_of_to;reflexivity).
 split.
 - constructor;[|exact D];intros I;apply in_map_iff in I. destruct I as ([k v]&E&V);change (k=physical a (length d)) in E;subst k.
   specialize (O _ _ V);lia.
 - intros i v [H|H];[injection H as <- <-;change (snd (Cantor.of_nat (physical a (length d))) < Datatypes.S (length d));lia|specialize (O _ _ H);cbn;lia].
Qed.
Lemma map_unique {A} (d:list (nat*A)) k a b : NoDup (keys d) -> In (k,a) d -> In (k,b) d -> a=b.
Proof.
 induction d as [|[j x] d IH];[intros _ []|]. simpl;intros D;inversion D;subst.
 intros [E|E] [F|F];try congruence.
 - injection E as <- <-. exfalso;apply H1;apply in_map with (f:=@fst nat A) in F;exact F.
 - injection F as <- <-. exfalso;apply H1;apply in_map with (f:=@fst nat A) in E;exact E.
 - eapply IH;eassumption.
Qed.
