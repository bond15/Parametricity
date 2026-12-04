(* Two Boolean ground interpretations are sufficient to separate native
   outcomes. This theorem makes no higher-order logical interpretation. *)
From Stdlib Require Import List Bool.
Require Import Revive.FreshParam.CtxEquiv Revive.FreshParam.OblTests.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
Import ListNotations.

Inductive outcome := returned (b:bool) | error | infinite.

Definition interpret (i:bool) (x:outcome) :=
 match x with returned b=>b | error=>i | infinite=>negb i end.
Definition ground_equal i x y := interpret i x = interpret i y.
Definition printed_relation i x y :=
 exists b c:bool, ground_equal i x (returned b) /\
                  ground_equal i y (returned c) /\ b=c.

Theorem ground_interpretation i x y :
 printed_relation i x y <-> ground_equal i x y.
Proof.
 unfold printed_relation,ground_equal;cbn;split.
 - intros (b & c & E & F & ->);congruence.
 - intro E;exists (interpret i x),(interpret i y);auto.
Qed.

Theorem jointly_separating x y :
 (ground_equal true x y /\ ground_equal false x y) <-> x=y.
Proof. destruct x as [[]| |], y as [[]| |];unfold ground_equal;cbn;intuition congruence. Qed.

Lemma one_interpretation_identifies i :
 ground_equal i error (returned i) /\ error <> returned i.
Proof. split;[reflexivity|discriminate]. Qed.

(* Use the native outcome graphs; we never decide termination or choose a
   result for a run. Divergence is the original small-step predicate. *)
Definition reports p x :=
 match x with
 | returned b => halts p (if b then VTru else VFls)
 | error => errs p
 | infinite => diverges p
 end.
Lemma terminal_unique h p j t : steps h p j t -> terminal t ->
 forall k u,steps h p k u -> terminal u -> t=u.
Proof.
 induction 1 as [h p|h p j q l t S T IH];intros H k u U K.
 - inversion U;subst;[reflexivity|].
   match goal with R:step _ ?a _ _ , M:terminal ?a |- _ => inversion M;subst;inversion R end.
 - inversion U as [|? ? j' q' ? ? S' U'];subst.
   + inversion K;subst;inversion S.
   + destruct (step_det _ _ _ _ S _ _ S') as [-> ->];eapply IH;eassumption.
Qed.
Lemma no_halt_error p b : halts p b -> ~errs p.
Proof.
 intros [j H] [k E].
 discriminate (terminal_unique _ _ _ _ H (Te_Halt b) _ _ E Te_Err).
Qed.
Lemma no_divergent_halt p b : diverges p -> ~halts p b.
Proof.
 intros D [h H];destruct (D _ _ H) as (j&q&S);inversion S.
Qed.
Lemma no_divergent_error p : diverges p -> ~errs p.
Proof.
 intros D [h H];destruct (D _ _ H) as (j&q&S);inversion S.
Qed.
Lemma reports_unique p x y : reports p x -> reports p y -> x=y.
Proof.
 destruct x as [[]| |],y as [[]| |];cbn;intros X Y;try reflexivity;
 try solve [discriminate (halts_det _ _ _ X Y)];
 exfalso; first [exact (no_halt_error _ _ X Y)|exact (no_halt_error _ _ Y X)|
 exact (no_divergent_error _ X Y)|exact (no_divergent_error _ Y X)|
 exact (no_divergent_halt _ _ X Y)|exact (no_divergent_halt _ _ Y X)].
Qed.

Definition sees i p b := exists x,reports p x /\ interpret i x=b.
Definition coarse_agreement i p q := forall b,sees i p b <-> sees i q b.

Lemma reflect_reports p q :
 (forall x,reports p x <-> reports q x) <->
 coarse_agreement true p q /\ coarse_agreement false p q.
Proof.
 split.
 - intros E;split;intros b;unfold sees;split;intros (x&H&Y);
   exists x;split;first [exact Y|apply E;exact H].
 - intros [T F].
   assert (transfer : forall a d,coarse_agreement true a d -> coarse_agreement false a d ->
                                  forall x,reports a x -> reports d x).
   { intros a d I J x X.
     destruct (proj1 (I (interpret true x)) (ex_intro _ x (conj X eq_refl))) as (y & Y & E).
     destruct (proj1 (J (interpret false x)) (ex_intro _ x (conj X eq_refl))) as (z & Z & H).
     destruct (reports_unique d y z Y Z).
     assert (y=x) by (apply jointly_separating;split;assumption);congruence. }
   intro x;split;apply transfer;try assumption;intro b;symmetry;[apply T|apply F].
Qed.

Lemma native_agreement p q :
 FPL ∣ [] ∣ [] ⊢c p:TObs -> FPL ∣ [] ∣ [] ⊢c q:TObs ->
 (same_outcome p q <-> forall x,reports p x <-> reports q x).
Proof.
 intros P Q;split.
 - intros E [b| |];cbn;[apply (proj1 E)|apply (proj2 E)|apply (same_outcome_diverges FPL p q P Q E)].
 - intro E;split;[|exact (E error)].
   intro b;split;intro H.
   + destruct (halting_boolean _ _ P H) as [->| ->];[apply (E (returned true))|apply (E (returned false))];exact H.
   + destruct (halting_boolean _ _ Q H) as [->| ->];[apply (E (returned true))|apply (E (returned false))];exact H.
Qed.

Definition contextual_agreement i G B m n :=
 forall C,ctx_typed FPL C G B -> coarse_agreement i (cplug C m) (cplug C n).

Theorem contextual_joint_separation G B m n :
 FPL ∣ [] ∣ G ⊢c m:B -> FPL ∣ [] ∣ G ⊢c n:B ->
 (ctx_equiv FPL G m n B <->
  contextual_agreement true G B m n /\ contextual_agreement false G B m n).
Proof.
 intros M N.
 assert (K:forall C,ctx_typed FPL C G B ->
   (same_outcome (cplug C m) (cplug C n) <->
    coarse_agreement true (cplug C m) (cplug C n) /\ coarse_agreement false (cplug C m) (cplug C n))).
 { intros C T;rewrite <-reflect_reports;apply native_agreement;
   [exact (proj1 (plug_typed _ _ _ _ M) _ _ _ T)|exact (proj1 (plug_typed _ _ _ _ N) _ _ _ T)]. }
 split.
 - intros (_&_&E);split;intros C T;[apply (proj1 (proj1 (K C T) (E C T)))|
                                      apply (proj2 (proj1 (K C T) (E C T)))].
 - intros [L R];split;[exact M|split;[exact N|]];intros C T;apply (K C T);split;[apply L|apply R];exact T.
Qed.
Print Assumptions ground_interpretation.
Print Assumptions contextual_joint_separation.
