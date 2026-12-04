(* A protocol can keep a store, take private steps, and exchange events
   with a running computation. Both parties must reach an accepting state.
   Only the part of an interaction leading to an answer needs to be finite. *)
From Stdlib Require Import List.
From Revive.FreshParam.codexClean2.Interaction Require Import Handler.
Import ListNotations.

Record protocol (S : Type) := Protocol {
  final : S -> Prop;
  private : S -> S -> Prop;
  communicates : S -> event -> S -> Prop
}.
Arguments Protocol {_}.
Arguments final {_}.
Arguments private {_}.
Arguments communicates {_}.

Section product.
Context {S:Type}(P:protocol S).
Inductive accepts : S -> tape -> Prop :=
| stopped i : final P i -> accepts i []
| move i j t : private P i j -> accepts j t -> accepts i t
| message i j a t : communicates P i a j -> accepts j t -> accepts i (a::t).

Inductive runs : S -> uc -> uc -> Prop :=
| both_done i m : final P i -> uterm m -> runs i m m
| observer_step i j m o : private P i j -> runs j m o -> runs i m o
| program_step i m n o : m ⤳ n -> runs i n o -> runs i m o
| control_step i m n o : external [] [] m [] n -> runs i n o -> runs i m o
| shared_step i j a m n o : communicates P i a j -> external [a] [] m [] n ->
    runs j n o -> runs i m o.

Lemma from_empty i m : accepts i [] -> uterm m -> runs i m m.
Proof.
 intros H T;remember (@nil event) as t in H;induction H;try discriminate;
 eauto using both_done,observer_step.
Qed.
Lemma from_exchange i t a m n o : accepts i (a::t) -> external [a] [] m [] n ->
 (forall j, accepts j t -> runs j n o) -> runs i m o.
Proof.
 intros H Act Rest;remember (a::t) as word in H;induction H;try discriminate.
 - eapply observer_step;[eassumption|auto].
 - injection Heqword as -> ->;eapply shared_step;eauto.
Qed.
Theorem transcript i m o : runs i m o <-> exists t, accepts i t /\ observes t m o.
Proof.
 split.
 - induction 1 as [i m F T|i j m o E _ [s [A R]]|i m n o E _ [s [A R]]|
                    i m n o E _ [s [A R]]|i j a m n o E L _ [s [A R]]].
   + exists [];split;[constructor;exact F|exists 0;constructor;exact T].
   + exists s;split;[eapply move;eassumption|exact R].
   + exists s;split;[exact A|apply (pure_step _ _ E),R].
   + exists s;split;[exact A|apply (external_step _ _ _ _ (external_append _ _ _ _ _ E s)),R].
   + exists (a::s);split;[eapply message;eassumption|].
     apply (external_step _ _ _ _ (external_append _ _ _ _ _ L s)),R.
 - intros (s & A & d & R). revert i A.
   induction R as [m T|d s m n o E _ IH|d s t m n o E _ IH];intros i A.
   + apply from_empty;assumption.
   + eapply program_step;[exact E|apply IH,A].
   + destruct (external_head _ _ _ _ _ E) as [[-> silent]|(a & -> & sent)].
     * eapply control_step;[exact silent|apply IH,A].
     * eapply from_exchange;[exact A|exact sent|exact IH].
Qed.
End product.

(* Exact finite exchanges are protocols too. This lets small operational
   calculations use words while the model quantifies over live observers. *)
Inductive consumes : tape -> event -> tape -> Prop :=
| consume a t : consumes (a::t) a t.
Definition exact_protocol := Protocol (fun t=>t=[]) (fun _ _=>False) consumes.
Lemma exact_accepts s t : accepts exact_protocol s t <-> s=t.
Proof.
 split.
 - induction 1 as [i F|i j t E _ IH|i j a t E _ IH].
   + exact F.
   + contradiction.
   + inversion E;subst;reflexivity.
 - intros ->;induction t;[constructor;reflexivity|eapply message;[constructor|assumption]].
Qed.
Lemma exact_runs t m o : runs exact_protocol t m o <-> Machine.observes t m o.
Proof.
 rewrite transcript;split;[intros (s & E & R);apply exact_accepts in E;now subst|].
 intro R;exists t;split;[apply exact_accepts;reflexivity|exact R].
Qed.

Definition handling {A} := Protocol (fun h:handler A=>exists x,h=finished x)
                                    (fun _ _=>False) advances.
Lemma handling_exact {A} (h:handler A) t :
 accepts handling h t <-> exists x, read h t=Some(x,[]).
Proof.
 split.
 - induction 1 as [i [x ->]|i j t E _ IH|i j a t E _ [x R]].
   + exists x;reflexivity.
   + contradiction.
   + exists x;now rewrite (read_advance _ _ _ _ E).
 - intros [x R];revert h R;induction t as [|a s IH];intros h R.
   + destruct h;cbn in R;try discriminate;apply stopped;exists result;reflexivity.
   + destruct (read_event _ _ _ _ _ R) as [(k & step & rest)|[_ bad]];[|discriminate].
     eapply message;[exact step|apply IH,rest].
Qed.

(* In a round the observer hears the marks or supplies the answers needed
   for one operation. The result is its next control state. Between rounds
   the same observer may choose any of its available operations. *)
Section rounds.
Context {S:Type}(may_finish:S->Prop)(offer:S->handler S->Prop).
Inductive phase := ready (i:S) | busy (h:handler S).
Inductive internal : phase -> phase -> Prop :=
| start i h : offer i h -> internal (ready i) (busy h)
| finish i : internal (busy (finished i)) (ready i).
Inductive visible : phase -> event -> phase -> Prop :=
| exchange h a k : advances h a k -> visible (busy h) a (busy k).
Definition complete i := match i with ready s=>may_finish s|busy _=>False end.
Definition rounds := Protocol complete internal visible.

Lemma hear_round s h i t : Handler.read h s=Some(i,[]) ->
 accepts rounds (ready i) t -> accepts rounds (busy h) (s++t).
Proof.
 revert h;induction s as [|a s IH];intros h Read Rest.
 - destruct h;cbn in Read;try discriminate;injection Read as ->.
   eapply move;[apply finish|exact Rest].
 - destruct (read_event h a s i [] Read) as [(k & E & R)|[_ bad]];[|discriminate].
   eapply message;[apply exchange,E|apply IH;assumption].
Qed.

Inductive conversation : S -> tape -> Prop :=
| resting i : may_finish i -> conversation i []
| another i h pre j rest : offer i h -> Handler.read h pre=Some(j,[]) ->
    conversation j rest -> conversation i (pre++rest).

Lemma empty_prefix {A}(h:handler A) a k s (x:A): advances h a k ->
 read k s=Some(x,[]) -> read h (a::s)=Some(x,[]).
Proof. intros E;rewrite(read_advance _ _ _ _ E);trivial. Qed.

Theorem rounds_exact i s : accepts rounds (ready i) s <-> conversation i s.
Proof.
 split;[|intro H;induction H;[constructor;exact H|eapply move;[apply start,H|eapply hear_round;eassumption]]].
 intro H.
 assert (General:forall q t, accepts rounds q t ->
   match q with ready j=>conversation j t|busy h=>exists pre j rest,
     t=pre++rest /\ read h pre=Some(j,[]) /\ conversation j rest end).
 { intros q t A;induction A as [q F|q r t E _ IH|q r a t E _ IH].
   - destruct q as [j|h];cbn in *;[constructor;exact F|contradiction].
   - destruct E;cbn in *.
     + destruct IH as (pre & j & rest & -> & R & C);eapply another;eassumption.
     + eexists [],_,t;split;[reflexivity|split;[reflexivity|exact IH]].
   - destruct E;cbn in IH;destruct IH as (pre & j & rest & -> & R & C).
     exists (a::pre),j,rest;split;[reflexivity|];split;[eapply empty_prefix;eassumption|exact C]. }
 exact (General _ _ H).
Qed.
End rounds.
