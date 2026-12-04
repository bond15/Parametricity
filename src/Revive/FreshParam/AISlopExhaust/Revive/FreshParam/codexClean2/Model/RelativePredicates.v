(* A computation predicate is observable on a table containing both
   endpoints of every run. Other tables need only pass its strict tests. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Dynamic Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality EndpointLaws RelatedFixpoints PredicateSpans AdmissiblePredicates.
Import ListNotations.

Definition hull {I:Set}(R:@family cm I) := throughout(local_tests R).
Definition represents {I:Set}(P Q:@family cm I)(D:predicate cm I) :=
 forall n (J:Set) f w x y, P n J f w x -> Q n J f w y ->
 mixed (hull(pasted P Q D)) n f w x y -> D n J f w x y.
Definition relative_relation {I:Set}(P Q:@family cm I)(D:predicate cm I) :=
 stable P Q D /\ represents P Q D /\ localized D.
Definition pred_along {X:Type}{I J:Set}(g:J->I)(D:predicate X I) : predicate X J :=
 fun n K f=>D n K (compose g f).
Lemma stable_along {X:Type}{I J:Set}(g:J->I)(P Q:@family X I)(D:predicate X I):
 stable P Q D -> stable (along g P)(along g Q)(pred_along g D).
Proof.
 intro S;constructor.
 - intros n K f w x y H L h;exact(pred_pull S _ _ _ _ _ _ H L h).
 - intros n K f w x y H k u A;exact(pred_access S _ _ _ _ _ _ H k u A).
 - intros n K f w x y x' y' U V L R H;exact(pred_respects S _ _ _ _ _ _ _ _ U V L R H).
Qed.
Lemma pred_future {X:Type}{I J K:Set}(P Q:@family X I)(D:predicate X I) n (f:J->I) w x y (g:K->J) k u :
 stable P Q D -> D n J f w x y -> access n (pull n g w) k u ->
 D k K (compose f g) u (compose x g)(compose y g).
Proof. intros S H F;exact(pred_access S _ _ _ _ _ _ (pred_pull S _ _ _ _ _ _ H K g) k u F). Qed.
Lemma relative_along {I J:Set}(g:J->I)(P Q:@family cm I)(D:predicate cm I):
 relative_relation P Q D -> relative_relation (along g P)(along g Q)(pred_along g D).
Proof.
 intros [St [Rep Loc]];split;[apply stable_along,St|].
 split;[intros n K f w x y X Y H;apply (Rep n K (compose g f) w x y X Y);exact H|].
 intros n K f w x y H;apply (Loc _ K (compose g f) _ _ _ H).
Qed.
Lemma strong_relative {I:Set}(P Q:@family cm I)(D:predicate cm I):
 computation P -> computation Q -> admissible_relation P Q D -> relative_relation P Q D.
Proof.
 intros [SP CP][SQ CQ][SD [CD Loc]];split;[exact SD|];split;[|exact Loc].
 intros n J f w x y X Y H;apply Loc;intro j;apply(pasted_exact P Q D n J f w x y j SP SQ SD), CD,H.
Qed.
Lemma equality_relative {I:Set}(P:@family cm I): computation P -> relative_relation P P (equality P).
Proof. intro C;eapply strong_relative;[exact C|exact C|apply equality_admissible,C]. Qed.
Lemma hull_pointwise {I:Set}(R:@family cm I):pointwise(hull R).
Proof.
 intros n J f w x y E H K g k u F i j s t A B Test;specialize(H K g k u F i j s t A B Test).
 unfold accepts,compose in *;now rewrite <-!E.
Qed.
Lemma hull_frame {I L J:Set}(R:@family cm I)(S:@family cm L) n (f:J->I)(q:J->L) w (z:J->cm)(fs:J->frame):
 (forall j,strict(fs j))->
 (forall (K:Set)(g:K->J) k u,access n (pull n g w) k u->forall xs,
   R k K (compose f g) u xs->S k K (compose q g) u (fun i=>perform(fs(g i))(xs i))) ->
 hull R n J f w z -> hull S n J q w (fun j=>perform(fs j)(z j)).
Proof.
 intros Frames Map H K g k u F i j s t A B Test.
 apply(H K g k u F i j (fs(g i)::s)(fs(g j)::t));[constructor;auto|constructor;auto|].
 intros l v G ys Y;apply(Test l v G (fun b=>perform(fs(g b))(ys b))),Map;[eapply access_trans;eassumption|exact Y].
Qed.
(* Both strict-test closure and closure inside the native types admit
   these operations. Type constructors use only this elimination interface. *)
Record observation_closure := {
 close_family: forall (I:Set),@family cm I->@family cm I;
 close_admissible:forall I R,admissible(close_family I R);
 close_pointwise:forall I R,pointwise(close_family I R);
 close_along:forall (I J:Set)(g:J->I)(R:@family cm I),equivalent(close_family J (along g R))(along g (close_family I R));
 close_frame:forall (I L J:Set)(R:@family cm I)(S:@family cm L) n (f:J->I)(q:J->L) w z (a:J->frame),
  (forall j,strict(a j))->
  (forall (K:Set)(g:K->J) k u,access n (pull n g w) k u->forall xs,R k K (compose f g) u xs->
    S k K (compose q g) u (fun i=>perform(a(g i))(xs i)))->
  close_family I R n J f w z ->close_family L S n J q w (fun j=>perform(a j)(z j))
}.
Arguments close_family _ {_} _.
Definition strict_observation:observation_closure :=
 Build_observation_closure (@hull) (fun I R=>throughout_good _ _ _) (@hull_pointwise)
  (fun I J g R n K f w x=>iff_refl _) (@hull_frame).
Definition represented_by (H:observation_closure){I:Set}(P Q:@family cm I)(D:predicate cm I) :=
 forall n (J:Set) f w x y,P n J f w x ->Q n J f w y ->mixed(close_family H (pasted P Q D)) n f w x y ->D n J f w x y.
Definition relation_for (H:observation_closure){I:Set}(P Q:@family cm I)(D:predicate cm I) :=
 stable P Q D /\ represented_by H P Q D /\ localized D.
Lemma relation_along_for (H:observation_closure){I J:Set}(g:J->I)(P Q:@family cm I)(D:predicate cm I):
 relation_for H P Q D->relation_for H (along g P)(along g Q)(pred_along g D).
Proof.
 intros [SD [Rep Loc]];split;[apply stable_along,SD|];split.
 - intros n K f w x y X Y M;apply(Rep n K (compose g f) w x y X Y).
   apply(close_along H _ _ (mark g)(pasted P Q D) _ _ (mark f) _ _),M.
 - intros n K f w x y F;apply(Loc n K (compose g f) w x y F).
Qed.
Lemma mixed_future_for (H:observation_closure){I J K:Set}(R:@family cm (bool*I)%type) n (f:J->I) w x y (g:K->J) k u:
 mixed(close_family H R) n f w x y -> access n (pull n g w) k u ->
 mixed(close_family H R) k (compose f g) u (compose x g)(compose y g).
Proof.
 intros M F;eapply close_pointwise;[|exact(related_future _ _ _ _ _ _ _ _ _ (duplicated_map g) _ _ (close_admissible H _ R) M (access_duplicates _ _ _ _ _ _ _ F))].
 intros [[] j];reflexivity.
Qed.
Lemma mixed_hull_future {I J K:Set}(R:@family cm (bool*I)%type) n (f:J->I) w x y (g:K->J) k u:
 mixed(hull R) n f w x y -> access n (pull n g w) k u ->
 mixed(hull R) k (compose f g) u (compose x g)(compose y g).
Proof.
 intros H F;eapply hull_pointwise;[|exact(related_future _ _ _ _ _ _ _ _ _ (duplicated_map g) _ _ (throughout_good _ _ _) H (access_duplicates _ _ _ _ _ _ _ F))].
 intros [[] j];reflexivity.
Qed.
Lemma relative_exact {I J:Set}(P Q:@family cm I)(D:predicate cm I) n (f:J->I) w x y:
 computation P -> computation Q -> relative_relation P Q D ->P n J f w x ->Q n J f w y ->
 (D n J f w x y <-> mixed(hull(pasted P Q D)) n f w x y).
Proof.
 intros [SP CP][SQ CQ][SD [Rep Loc]] X Y;split;[|apply Rep;assumption].
 intro Dxy;apply closure_intro;[apply pasted_admissible;[apply SP|apply SQ|exact SD]|apply paste_pair;assumption].
Qed.

(* Apply the two endpoint operations to the witnesses of a pasted tuple.
   Reindexing may discard or duplicate either endpoint. *)
Lemma pasted_frame {I L J:Set}(P Q:@family cm I)(D:predicate cm I)
 (S T:@family cm L)(E:predicate cm L) n (f:J->bool*I)(q:J->bool*L) w (z:J->cm)(a b:J->frame):
 pointwise S->pointwise T->(forall j,fst(f j)=fst(q j))->
 (forall x,P n J (compose snd f) w x->S n J (compose snd q) w (fun j=>perform(a j)(x j)))->
 (forall y,Q n J (compose snd f) w y->T n J (compose snd q) w (fun j=>perform(b j)(y j)))->
 (forall x y,P n J (compose snd f) w x ->Q n J (compose snd f) w y->D n J (compose snd f) w x y ->
  E n J (compose snd q) w (fun j=>perform(a j)(x j))(fun j=>perform(b j)(y j)))->
 pasted P Q D n J f w z -> pasted S T E n J q w (fun j=>perform(select f a b j)(z j)).
Proof.
 intros PS PT Side Lft Rgt Rel [[M Mono]|[[N R]|(x & y & M & N & H & Z)]].
 - left;split;[eapply PS;[|exact(Lft z M)];intro j;unfold select;now rewrite Mono|intro j;rewrite <-Side;apply Mono].
 - right;left;split;[eapply PT;[|exact(Rgt z N)];intro j;unfold select;now rewrite R|intro j;rewrite <-Side;apply R].
 - right;right;exists(fun j=>perform(a j)(x j)),(fun j=>perform(b j)(y j));split;[apply Lft,M|].
   split;[apply Rgt,N|];split;[apply Rel;assumption|intro j;rewrite Z;unfold select;rewrite <-Side;destruct (fst(f j));reflexivity].
Qed.

Lemma observation_for (O:observation_closure){I J:Set}(P Q:@family cm I)(D:predicate cm I)
 (S T:@family cm J)(E:predicate cm J) n (f:J->I) w (x y:J->cm)(a b:J->frame):
 relation_for O S T E ->(forall j,strict(a j))->(forall j,strict(b j))->
 S n J identifier w (fun j=>perform(a j)(x j))->T n J identifier w (fun j=>perform(b j)(y j))->
 (forall (K:Set)(g:K->bool*J) k u,access n (pull n (compose duplicates g) w) k u->forall z,
   pasted P Q D k K (compose (mark f) g) u z ->
   pasted S T E k K g u (fun i=>perform(select (compose (mark f) g) (fun j=>a(snd(g j)))(fun j=>b(snd(g j))) i)(z i)))->
 mixed(close_family O (pasted P Q D)) n f w x y -> E n J identifier w (fun j=>perform(a j)(x j))(fun j=>perform(b j)(y j)).
Proof.
 intros [_ [Rep _]] Fa Fb X Y Acts H;apply Rep;[exact X|exact Y|].
 eapply close_pointwise;[|eapply (close_frame O _ _ _ (pasted P Q D) (pasted S T E) _ (mark f) (mark identifier) _ (choose x y) (choose a b));[| |exact H]].
 - intros [[] i];reflexivity.
 - intros [[] i];[apply Fb|apply Fa].
 - intros K g k u F z Z;rewrite pull_compose in F;exact(Acts K g k u F z Z).
Qed.
Lemma relative_observation {I J:Set}(P Q:@family cm I)(D:predicate cm I)
 (S T:@family cm J)(E:predicate cm J) n (f:J->I) w (x y:J->cm)(a b:J->frame):
 relative_relation S T E ->(forall j,strict(a j))->(forall j,strict(b j))->
 S n J identifier w (fun j=>perform(a j)(x j))->T n J identifier w (fun j=>perform(b j)(y j))->
 (forall (K:Set)(g:K->bool*J) k u,access n (pull n (compose duplicates g) w) k u->forall z,
   pasted P Q D k K (compose (mark f) g) u z ->
   pasted S T E k K g u (fun i=>perform(select (compose (mark f) g) (fun j=>a(snd(g j)))(fun j=>b(snd(g j))) i)(z i)))->
 mixed(hull(pasted P Q D)) n f w x y -> E n J identifier w (fun j=>perform(a j)(x j))(fun j=>perform(b j)(y j)).
Proof. exact(observation_for strict_observation P Q D S T E n f w x y a b). Qed.
