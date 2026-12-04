(* The nonempty computation stoup of the prelim permits a variable and three
   eliminations. A value argument contains no occurrence of that variable. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Operational Require Import Approximants FreshStacks.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import Private StableRelations Instances.
Import ListNotations.

Inductive stoup :=
| hole
| appl (z : stoup) (v : vl)
| inst_value (z : stoup) (A : vty)
| inst_comp (z : stoup) (B : cty).

Fixpoint fill (z : stoup) (m : cm) :=
  match z with
  | hole => m
  | appl z v => App (fill z m) v
  | inst_value z A => TAppV (fill z m) A
  | inst_comp z B => TAppC (fill z m) B
  end.

Fixpoint frames (z : stoup) :=
  match z with
  | hole => []
  | appl z v => frames z ++ [argument v]
  | inst_value z A => frames z ++ [value_type A]
  | inst_comp z B => frames z ++ [comp_type B]
  end.

Lemma fill_is_stack z m : fill z m = apply_stack (frames z) m.
Proof. induction z; cbn; rewrite ?apply_join; cbn; congruence. Qed.

Inductive stoup_typed (h : list vty) (B : cty) : stoup -> cty -> Prop :=
| type_hole : stoup_typed h B hole B
| type_appl z A C v :
    stoup_typed h B z (TArr A C) -> FPL ∣ h ∣ [] ⊢v v:A -> stoup_typed h B (appl z v) C
| type_inst_value z A C :
    stoup_typed h B z (TAllV C) -> stoup_typed h B (inst_value z A) (vinst C A)
| type_inst_comp z D C :
    stoup_typed h B z (TAllC C) -> stoup_typed h B (inst_comp z D) (cinst C D).

Lemma append_paths h B f C :
  path h B f C -> forall g D, path h C g D -> path h B (f++g) D.
Proof. induction 1; intros g target K; cbn; [exact K|econstructor|econstructor|econstructor]; eauto. Qed.

Lemma stoup_is_typed_path h B z C : stoup_typed h B z C -> path h B (frames z) C.
Proof.
  induction 1; cbn; [constructor| | |];
  eapply append_paths; [eassumption|eapply arg; [eassumption|constructor]|
                        eassumption|apply tv, done|eassumption|apply tc, done].
Qed.

Section relations.
Context {label : Type}.
Local Notation W := (world label).
Local Notation Rel := (family label).
Local Notation next := (future label).

(* At the observation type this includes both errors and nontermination.
   At higher types use identical typed strict observations in both stores. *)
Definition observation_equality (D : cty) : Rel := fun w m n =>
  forall u, next w u -> forall k,
  stack_at (left_heap label u) D k -> stack_at (right_heap label u) D k ->
  agrees label u k k m n.

Lemma observation_type_exact w m n :
  observation_equality TObs w m n <->
  forall u, next w u -> forall o,
    reached (left_heap label u) m o <-> reached (right_heap label u) n o.
Proof.
  split.
  - intros E u U; exact (E u U [] (observation_stack _) (observation_stack _)).
  - intros E u U k L R; inversion L; subst; exact (E u U).
Qed.

Lemma equality_closed D : admissible D D (observation_equality D).
Proof.
  split.
  - intros w u U m n E t T; apply E, (compose w u t U T).
  - intros w m n Cl u U k L R. apply (Cl u U k k L R).
    intros t T p q E. destruct (stores u t T) as [[a A] [b B]].
    apply (E t (now label t)); [rewrite A|rewrite B]; apply stack_grows; assumption.
Qed.

(* A guard can depend on previously quantified values, types and relations.
   Its truth is a Kripke proposition, independently of the two computations
   in the relation under construction. *)
Definition monotone {I : Type} (g : W -> I -> Prop) :=
  forall w u, next w u -> forall i, g w i -> g u i.

Definition all_at {I : Type} (g : W -> I -> Prop) (P : I -> Rel) : Rel :=
  fun w m n => forall u, next w u -> forall i, g u i -> P i u m n.

Lemma quantified_relation_closed {I} B C (g : W -> I -> Prop) P :
  monotone g -> (forall i, admissible B C (P i)) -> admissible B C (all_at g P).
Proof.
  intros G A. apply (quantified_closed g (fun _ => []) (fun _ => [])
    (fun _ => B) (fun _ => C) P B C); [exact G|intros;split;constructor|exact A].
Qed.

Definition atom (g : W -> Prop) z z' D : Rel := fun w m n =>
  forall u, next w u -> g u -> observation_equality D u (fill z m) (fill z' n).

Lemma atom_closed B C g z z' D :
  (forall w u, next w u -> g w -> g u) ->
  (forall w, g w -> stoup_typed (left_heap label w) B z D /\ stoup_typed (right_heap label w) C z' D) ->
  admissible B C (atom g z z' D).
Proof.
  intros G T.
  pose proof (quantified_closed (fun w (_ : unit) => g w)
    (fun _ => frames z) (fun _ => frames z') (fun _ => D) (fun _ => D)
    (fun _ => observation_equality D) B C) as Q.
  eapply pointwise; [|apply Q].
  - intros w m n; unfold atom, quantified; rewrite !fill_is_stack.
    split; [intros H u U K; exact (H u U tt K)|intros H u U [] K; exact (H u U K)].
  - intros w u U [] K; exact (G w u U K).
  - intros w [] K; destruct (T w K) as [L R]; split; apply stoup_is_typed_path; assumption.
  - intros []; apply equality_closed.
Qed.

Lemma intersection_closed B C (P Q : Rel) :
  admissible B C P -> admissible B C Q -> admissible B C (fun w m n => P w m n /\ Q w m n).
Proof.
  intros A D.
  pose (indexed := fun b : bool => if b then P else Q).
  pose proof (quantified_relation_closed B C (fun _ (_ : bool) => True) indexed
    ltac:(intros w u U b t; exact I) ltac:(intros [|]; [exact A|exact D])) as K.
  eapply pointwise; [|exact K].
  intros w m n; split.
  - intro H; split; [exact (H w (now label w) true I)|exact (H w (now label w) false I)].
  - intros [p q] u U [|] _; [exact (proj1 A w u U m n p)|exact (proj1 D w u U m n q)].
Qed.

(* This is the formation judgment after closing its ordinary variables.
   It contains the displayed computation-relation clauses from §4:
   a strict equation, conjunction, and guarded universal intersections.
   Implication by a proposition independent of the two operands uses I=unit.
   A relation variable denotes an entry of the given semantic environment. *)
Variable (Ivar : Type) (domL domR : Ivar -> cty) (relvar : Ivar -> Rel).
Hypothesis var_closed : forall i, admissible (domL i) (domR i) (relvar i).

Inductive formed : cty -> cty -> Rel -> Prop :=
| form_var i : formed (domL i) (domR i) (relvar i)
| form_eq B C g z z' D :
    (forall w u, next w u -> g w -> g u) ->
    (forall w, g w -> stoup_typed (left_heap label w) B z D /\ stoup_typed (right_heap label w) C z' D) ->
    formed B C (atom g z z' D)
| form_and B C P Q : formed B C P -> formed B C Q ->
    formed B C (fun w m n => P w m n /\ Q w m n)
| form_all B C (I : Type) (g : W -> I -> Prop) P :
    monotone g -> (forall i, formed B C (P i)) -> formed B C (all_at g P).

Theorem formation_sound B C P : formed B C P -> admissible B C P.
Proof. induction 1; eauto using atom_closed, intersection_closed, quantified_relation_closed. Qed.

Lemma raw_generator_run h A B k : steps h (invoke (newF A) B k) (h++[A])
                                    (apply_callback k (VName (length h))).
Proof.
  unfold invoke, newF, apply_callback.
  eapply St_step; [apply S_App, S_BetaC|cbn].
  eapply St_step; [apply S_Beta|cbn].
  rewrite renSubst_vty. rewrite idSubst_vty by reflexivity.
  eapply St_step; [apply S_New|cbn].
  rewrite idSubst_vty by reflexivity.
  rewrite renSubst_vl. rewrite idSubst_vl by reflexivity. constructor.
Qed.

Theorem fresh_church B C P : formed B C P -> forall w A A' r k l,
  (forall u, next w u -> forall i j, registered label u A A' r i j ->
     P u (apply_callback k (VName i)) (apply_callback l (VName j))) ->
  P w (invoke (newF A) B k) (invoke (newF A') C l).
Proof.
  intros F w A A' r k l K. destruct (formation_sound B C P F) as [_ Close].
  apply Close; intros u U s t S T V o.
  rewrite (head_prefix _ _ _ _ (stack_steps s _ _ _ _ (raw_generator_run _ A B k)) o),
          (head_prefix _ _ _ _ (stack_steps t _ _ _ _ (raw_generator_run _ A' C l)) o).
  apply (V _ (grow label u u A A' r (now label u)) _ _
    (K _ (grow label _ _ A A' r U) _ _ (push_registers label u A A' r)) o).
Qed.
End relations.
Print Assumptions formation_sound.
Print Assumptions fresh_church.

From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import ChurchTest.

Definition once_twice (w : world unit) p q := forall o,
  reached (left_heap unit w) (once p) o <-> reached (right_heap unit w) (twice q) o.

Lemma callbacks_pass w i j :
  once_twice w (apply_callback callback (VName i)) (apply_callback callback (VName j)).
Proof.
  intro o.
  assert (L : steps (left_heap unit w) (once (apply_callback callback (VName i))) (left_heap unit w) (Halt VTru))
    by (unfold once, bind, check_same, callback, apply_callback, ret; run).
  assert (R : steps (right_heap unit w) (twice (apply_callback callback (VName j))) (right_heap unit w) (Halt VTru))
    by (unfold twice, bind, check_same, callback, apply_callback, ret; run).
  rewrite (head_prefix _ _ _ _ L o), (head_prefix _ _ _ _ R o).
  split; intros [h S]; destruct (to_path _ _ _ _ S) as [n N];
    pose proof (terminal_path_eq _ _ _ _ _ (Te_Halt _ ) N) as E; unfold reached; rewrite <- E; eexists; constructor.
Qed.

Theorem once_twice_unrepresentable Ivar L R env :
  (forall i, @admissible unit (L i) (R i) (env i)) ->
  ~formed Ivar L R env answer answer once_twice.
Proof.
  intros Env F.
  pose (w := World unit [] [] []).
  pose (call := invoke (newF TBool) answer callback).
  assert (Bad : once_twice w call call) by
    (apply (fresh_church Ivar L R env Env answer answer once_twice F w TBool TBool tt);
     intros; apply callbacks_pass).
  assert (A : halts (once call) VTru)
    by (eexists; unfold once, call, invoke, check_same, callback, newF, bind, ret; run).
  assert (B : halts (twice call) VFls)
    by (eexists; unfold twice, call, invoke, check_same, callback, newF, bind, ret; run).
  discriminate (halts_det _ _ _ (proj1 (Bad (boolean true)) A) B).
Qed.
Print Assumptions once_twice_unrepresentable.
