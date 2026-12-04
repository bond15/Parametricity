(* Precisely when binary observations extend to an indexed family over
   arbitrary sets of runs: stability under the four endomorphisms of
   two coordinates. The extension tests every ordered pair of executions. *)
From Stdlib Require Import List.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Families Reindex.

Definition binary {X:Type} (I:Set) := forall n,(bool->I)->world n bool->(bool->X)->Prop.
Definition edges {X I} (R:@family X I) : binary I := fun n f w x=>R n bool f w x.
Definition extend_edges {X I} (E:@binary X I) : family I := fun n J f w xs=>
 forall p:bool->J,E n (compose f p) (pull n p w) (compose xs p).
Definition edge_natural {X I} (E:@binary X I) := forall n f w xs,E n f w xs ->
 forall p:bool->bool,E n (compose f p) (pull n p w) (compose xs p).

Lemma extend_edges_natural X I (E:@binary X I) : natural (extend_edges E).
Proof. intros n J f w xs T K g p;rewrite pull_compose;apply (T (compose g p)). Qed.
Lemma edges_natural X I (R:@family X I) : natural R -> edge_natural (edges R).
Proof. intro H;intros n f w xs T p;apply (H n bool f w xs T bool p). Qed.
Theorem extension_exact X I (E:@binary X I) :
 edge_natural E <-> (forall n f w xs,edges (extend_edges E) n f w xs <-> E n f w xs).
Proof.
 split.
 - intros N n f w xs;split;[intro H;specialize (H identifier);now rewrite pull_identity in H|intro H;exact (N n f w xs H)].
 - intros Eq n f w xs V p;apply (proj2 (Eq n f w xs) V p).
Qed.
Theorem extension_exists X I (E:@binary X I) :
 edge_natural E <-> exists R:@family X I,natural R /\
    forall n f w xs,edges R n f w xs <-> E n f w xs.
Proof.
 split;[intros H;exists (extend_edges E);split;[apply extend_edges_natural|apply extension_exact,H]|].
 intros (R & H & Eq) n f w xs V p;apply (Eq n (compose f p) (pull n p w) (compose xs p)),
   (edges_natural _ _ R H n f w xs);apply Eq,V.
Qed.
Lemma extension_greatest X I (E:@binary X I) (R:@family X I) : natural R ->
 (forall n f w xs,edges R n f w xs->E n f w xs) ->
 forall n J f w xs,R n J f w xs->extend_edges E n J f w xs.
Proof. intros N Q n J f w xs V p;apply Q,(N n J f w xs V bool p). Qed.

Section spans.
Context {X:Type} (P Q R:X->X->Prop).
Context (Ps:forall x y,P x y->P y x) (Pt:forall x y z,P x y->P y z->P x z).
Context (Qs:forall x y,Q x y->Q y x) (Qt:forall x y z,Q x y->Q y z->Q x z).
Context (domains:forall x y,R x y->P x x /\ Q y y).
Definition entry (a b:bool) := match a,b with
 | false,false=>P | true,true=>Q | false,true=>R | true,false=>fun x y=>R y x end.
Definition ordinary_span : @family X bool := fun n J f w xs=>forall i j,entry (f i) (f j) (xs i) (xs j).
Definition pair {Z:Type} (x y:Z) (i:bool) := if i then y else x.
Lemma ordinary_natural : admissible ordinary_span.
Proof. split;[intros n J f w xs T K g i j;apply T|split;[intros n J f w u x F T;exact T|intros n J f w x T;exact T]]. Qed.
Lemma mixed_edge n (w:world n bool) x y : ordinary_span n bool identifier w (pair x y) <-> R x y.
Proof.
 split;[intro H;apply (H false true)|].
 intro T;destruct (domains _ _ T) as [L K];intros [|] [|];assumption.
Qed.
Lemma left_diagonal n (w:world n bool) x y :
 ordinary_span n bool (fun _=>false) w (pair x y) <-> P x y.
Proof.
 split;[intro H;apply (H false true)|]. intro T.
 pose proof (Ps _ _ T) as D;intros [|] [|];cbn; eauto.
Qed.
Lemma right_diagonal n (w:world n bool) x y :
 ordinary_span n bool (fun _=>true) w (pair x y) <-> Q x y.
Proof.
 split;[intro H;apply (H false true)|]. intro T.
 pose proof (Qs _ _ T) as D;intros [|] [|];cbn;eauto.
Qed.
End spans.
Print Assumptions extension_exists.
Print Assumptions mixed_edge.
