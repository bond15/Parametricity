(* Each allocation site contributes its payload type to a finite Church
   sum. Keys for different summands share one wire. A key remembers its
   injection and projection, and its label distinguishes different
   allocations even when their payload types agree. *)
From Stdlib Require Import List.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import PLRules Derived CtxEquiv Erase.
From Revive.FreshParam.codexClean2.Target Require Import Language Observational.
From Revive.FreshParam.codexClean2.Direct Require Import Dictionary Evaluation.
From Revive.FreshParam.codexClean2.Direct.Schemas Require Import Sites Codecs Compile Operational Rows.
Import ListNotations.

Section representation.
Context (wire : vty) (select : vty -> codec) (allowed : vty -> Prop).
Hypothesis closed_wire : Sites.closed wire.
Hypothesis typed_codecs : forall A, allowed A ->
  let payload := hV (Dictionary.Wire wire) A in
  typed wire (upC payload) (select A) /\ typed wire (upC (upC payload)) (select A).

Definition codec_interpretation : interpretation allowed.
Proof.
  set (carrier := Dictionary.Wire wire).
  assert (closed_carrier : Sites.closed carrier) by (apply wire_closed,closed_wire).
  refine (Interpretation carrier (fun A => make (select A)) (heap_name select [])
    (closed_ren carrier closed_carrier _ _) (closed_ren carrier closed_carrier _ _) _).
  intros env A at_site. apply allocator_at; [exact closed_wire|apply (typed_codecs A at_site)|apply (typed_codecs A at_site)].
Defined.

Lemma codec_adequate :
  (forall A, allowed A -> Sites.invariant select A) ->
  adequate codec_interpretation service (idle 0).
Proof.
  intros stable program outcome typed_program sites.
  assert (safe : safeC select program).
  { apply Forall_forall. intros A member. apply stable.
    exact (proj1 (Forall_forall _ _) sites A member). }
  pose proof (compiled_observation select program outcome typed_program safe) as agrees.
  destruct outcome;exact agrees.
Qed.
End representation.

Lemma schema_member schemas : Forall Sites.closed schemas -> forall A, In A schemas -> Sites.closed A.
Proof. exact (proj1 (Forall_forall _ _)). Qed.

(* Polymorphic decoding weakens value types under two computation binders.
   The enclosing list contains closed payloads, so the same injection and
   projection typecheck at both weakenings. *)
Lemma row_codecs schemas (all_closed : Forall Sites.closed schemas) :
  forall A, In A schemas ->
  let wire := row schemas in
  let select := choose_codec schemas A in
  let payload := hV (Dictionary.Wire wire) A in
  typed wire (upC payload) select /\ typed wire (upC (upC payload)) select.
Proof.
  intros A member. pose proof (schema_member schemas all_closed A member) as closed_A.
  cbv zeta. rewrite (proj1 hpure A _ (proj1 closed_A)). unfold upC.
  rewrite !(closed_ren A closed_A). split; apply row_codec,member.
Qed.

Definition row_interpretation schemas (all_closed : Forall Sites.closed schemas) :=
  codec_interpretation (row schemas) (choose_codec schemas) (fun A => In A schemas)
    (row_closed schemas all_closed) (row_codecs schemas all_closed).

Lemma row_adequate schemas all_closed : adequate (row_interpretation schemas all_closed) service (idle 0).
Proof.
  apply codec_adequate. intros A member. apply closed_invariant.
  exact (schema_member schemas all_closed A member).
Qed.

Theorem closed_schema_transfer Γ B left right :
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  Γ ⊢PLc left : B -> Γ ⊢PLc right : B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B left right ->
  forall context, ctx_typed FPL context Γ B -> Forall Sites.closed (context_sites context) ->
    same_outcome (cplug context left) (cplug context right).
Proof.
  intros pure_env pure_result typed_left typed_right equation context typed_context all_closed.
  set (schemas := context_sites context) in *.
  apply (transfer_context (row_interpretation schemas all_closed) service (idle 0)
    (row_adequate schemas all_closed) Γ B left right pure_env pure_result typed_left typed_right
    equation context typed_context).
  apply Forall_forall;auto.
Qed.
Definition accepts_context K := forallb closed_PL_typeb (context_sites K).
Corollary accepts_context_spec K :
  accepts_context K = true <-> Forall Sites.closed (context_sites K).
Proof. exact (classify_sites _ _ closed_PL_type_decides (context_sites K)). Qed.
Print Assumptions closed_schema_transfer.
