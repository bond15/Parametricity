From Stdlib Require Import List PeanoNat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.codexClean.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Logic.Pull Require Export Machine.
Import ListNotations.
Inductive ticket := idle | waiting (t:inspection) | carrying (t:inspection).
Record cell := Cell { born:creation; armed:ticket }.
Definition table := list (nat*cell).
Record state := State {registry:table; clock:nat; heap:list vty; program:cm}.
Module Label.
Inductive packet :=
| create (fresh:nat)
| miss (from into:nat)
| pull (from into fresh:nat)
| push (from fresh:nat)
| take (from:nat)
| deliver (from into:nat).
End Label.

(* A primitive interaction fixes all programs, stores and continuations
   of the successor. Its last index records the authorization to take
   this transition. A native schedule establishes that proposition.
   The compiled methods offer an interaction; the public certificate
   supplies the authorization independently of any payload. *)
Inductive interaction : state -> option Label.packet -> state -> Prop -> Prop :=
| i_internal d n L m q : ordinary m q ->
    interaction (State d n L m) None (State d n L q) True
| i_create d c p : Forall strict (before_new c) ->
    interaction (State d (created c) (old_heap c) (create_redex c)) (Some (Label.create p))
      (State ((p,Cell c idle)::d) (created c) (old_heap c++[payload_type c]) (give c p)) (p = physical (length (old_heap c)) (length d))
| i_miss d t : Forall strict (before_cast t) ->
    interaction (State d (inspected t) (test_heap t) (cast_redex t)) (Some (Label.miss (sender t) (receiver t)))
      (State d (S (inspected t)) (test_heap t) (execute (before_cast t) (failure t))) (logical (receiver t) <> logical (sender t))
| i_pull d t c old p : Forall strict (before_cast t) -> In (receiver t, Cell c old) d ->
    interaction (State d (inspected t) (test_heap t) (cast_redex t)) (Some (Label.pull (sender t) (receiver t) p))
      (State ((p,Cell c (waiting t))::d) (created c) (old_heap c++[payload_type c]) (give c p)) (p = physical (logical (receiver t)) (length d))
| i_push d t c old p : Forall strict (before_cast t) -> In (sender t, Cell c old) d ->
    interaction (State d (inspected t) (test_heap t) (cast_redex t)) (Some (Label.push (sender t) p))
      (State ((p,Cell c (carrying t))::d) (created c) (old_heap c++[payload_type c]) (give c p)) (p = physical (logical (sender t)) (length d))
| i_take d t c u : Forall strict (before_cast t) -> In (sender t, Cell c (waiting u)) d ->
    interaction (State d (inspected t) (test_heap t) (cast_redex t)) (Some (Label.take (sender t)))
      (State d (S (inspected u)) (test_heap u) (resume u (payload t))) (inspected t = inspected u)
| i_deliver d t c u : Forall strict (before_cast t) -> In (receiver t, Cell c (carrying u)) d ->
    interaction (State d (inspected t) (test_heap t) (cast_redex t)) (Some (Label.deliver (sender t) (receiver t)))
      (State d (S (inspected t)) (test_heap t) (resume t (payload u))) (inspected t = inspected u).

Definition dialogue st op z := exists G, interaction st op z G.
Definition move st z := exists op G, interaction st op z G /\ G.

Definition offer {st op z G} (e : interaction st op z G) : dialogue st op z :=
  ex_intro _ G e.
Definition authorize {st op z G} (e : interaction st op z G) (valid : G) : move st z :=
  ex_intro _ op (ex_intro _ G (conj e valid)).

Definition internal d n L m q O := authorize (i_internal d n L m q O) I.
Definition generate d c S := authorize (i_create d c (physical (length (old_heap c)) (length d)) S) eq_refl.
Definition miss d t S N := authorize (i_miss d t S) N.
Definition pull d t c old S H := authorize (i_pull d t c old (physical (logical (receiver t)) (length d)) S H) eq_refl.
Definition push d t c old S H := authorize (i_push d t c old (physical (logical (sender t)) (length d)) S H) eq_refl.
Definition take d t c u S H T := authorize (i_take d t c u S H) T.
Definition deliver d t c u S H T := authorize (i_deliver d t c u S H) T.

Inductive run q : state -> Prop :=
| done : run q q
| more u v : run q u -> move u v -> run q v.
Definition start m := State [] 0 [] m.

(* Saving a value or continuation merely rewinds to a known allocation.
   The eventual rendezvous is justified by determinism at the same native
   inspection ordinal. Either participant may make the first offer. *)
Lemma same_keys t u : Forall strict (before_cast t) -> Forall strict (before_cast u) ->
 erase (cast_redex t)=erase (cast_redex u) ->
 logical (receiver t)=logical (receiver u) /\ logical (sender t)=logical (sender u).
Proof.
 intros H K E;unfold erase,cast_redex in E;rewrite !rename_spine in E by assumption.
 apply (f_equal active_head) in E;rewrite !head_spine in E by (apply renamed_strict;assumption).
 cbn in E;split;congruence.
Qed.

Section soundness.
Variable m : cm.
Definition recorded t := Forall strict (before_cast t) /\ here m (inspected t) (test_heap t) (cast_redex t).
Definition linked p k :=
 logical p=length (old_heap (born k)) /\ good_birth m (born k) /\
 match armed k with
 | idle=>True
 | waiting t=>recorded t /\ logical p=logical (receiver t)
 | carrying t=>recorded t /\ logical p=logical (sender t)
 end.
Definition coherent st := here m (clock st) (heap st) (program st) /\
 Forall (fun a=>linked (fst a) (snd a)) (registry st).
Lemma lookup d p k : Forall (fun a=>linked (fst a) (snd a)) d -> In (p,k) d -> linked p k.
Proof. intros T I;rewrite Forall_forall in T;exact (T _ I). Qed.
Lemma equal_inspections t u : recorded t -> recorded u -> inspected t=inspected u ->
 erase (cast_redex t)=erase (cast_redex u).
Proof. intros [S A] [R B] E. unfold here in A,B;rewrite E in A.
 exact (proj2 (unique_inspection _ _ _ _ _ A _ _ B (cast_meter _ S) (cast_meter _ R))).
Qed.
Lemma after_hit t x : recorded t -> logical (receiver t)=logical (sender t) ->
 atomsV logical x=atomsV logical (payload t) -> here m (S (inspected t)) (test_heap t) (resume t x).
Proof.
 intros [S H] E P. unfold here in *;rewrite (same_resume _ _ _ S P).
 pose proof (snoc _ _ _ _ _ _ _ H (native_hit _ S E)) as J.
 now rewrite (cast_meter _ S),Nat.add_1_r in J.
Qed.
Theorem preserves st st' : move st st' -> coherent st -> coherent st'.
Proof.
 intros (op & guard & edge & permission).
 destruct edge as [d n L x y O|d c p S|d t S|d t c old p S I|d t c old p S I|d t c u S I|d t c u S I];
 try subst p;
 intros [H HD];cbn [registry clock heap program] in *;split;cbn [registry clock heap program];try exact HD.
 - unfold here in *. pose proof (snoc _ _ _ _ _ _ _ H (ordinary_under logical x y O L)) as K.
   unfold erase in K;rewrite atoms_cost,(proj2 O),Nat.add_0_r in K;exact K.
 - apply birth_reached;[apply logical_physical|split;assumption].
 - constructor;[|exact HD]. split;[apply logical_physical|exact (conj (conj S H) Logic.I)].
 - unfold here in *. pose proof (snoc _ _ _ _ _ _ _ H (native_miss _ S permission)) as K.
   now rewrite (cast_meter _ S),Nat.add_1_r in K.
 - destruct (lookup _ _ _ HD I) as [A [B _]]. apply birth_reached;[rewrite logical_physical;exact A|exact B].
 - destruct (lookup _ _ _ HD I) as [A [B _]]. constructor;[|exact HD]. unfold linked;cbn [fst snd born armed].
   rewrite logical_physical;exact (conj A (conj B (conj (conj S H) eq_refl))).
 - destruct (lookup _ _ _ HD I) as [A [B _]]. apply birth_reached;[rewrite logical_physical;exact A|exact B].
 - destruct (lookup _ _ _ HD I) as [A [B _]]. constructor;[|exact HD]. unfold linked;cbn [fst snd born armed].
   rewrite logical_physical;exact (conj A (conj B (conj (conj S H) eq_refl))).
 - destruct (lookup _ _ _ HD I) as [_ [_ [U Name]]]. pose proof (equal_inspections t u (conj S H) U permission) as E.
   destruct (same_keys _ _ S (proj1 U) E) as [R T]. apply after_hit;[exact U|cbn in Name;congruence|].
   apply same_payload;[exact S|apply U|assumption].
 - destruct (lookup _ _ _ HD I) as [_ [_ [U Name]]]. pose proof (equal_inspections t u (conj S H) U permission) as E.
   destruct (same_keys _ _ S (proj1 U) E) as [R T]. apply after_hit;[exact (conj S H)|cbn in Name;congruence|].
   symmetry;apply same_payload;[exact S|apply U|assumption].
Qed.
Lemma run_preserves st q : run st q -> coherent st -> coherent q.
Proof. induction 1;eauto using preserves. Qed.
End soundness.
Theorem reflects m st o : run (start m) st -> program st=observation o -> reaches [] (erase m) o.
Proof.
 intros R E. assert (H:coherent (erase m) (start m)) by (split;constructor).
 destruct (run_preserves _ _ _ R H) as [K _];unfold here in K;rewrite E in K.
 exists (heap st);unfold erase in K;rewrite atoms_observation in K;apply forget_cost in K;exact K.
Qed.
Print Assumptions reflects.
