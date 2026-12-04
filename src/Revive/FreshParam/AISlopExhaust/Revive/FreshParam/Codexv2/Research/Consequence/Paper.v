(* An explicitly keyed native implementation may carry an ordinary
   representative. The relation on this boundary is the mixed type-world
   relation. It compares each implementation with its own representative,
   and imposes no relation between the two programs in the conclusion. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic CtxEquiv Translate.
From Revive.FreshParam.Codex.Bridge Require Import
 TTSound Reentry MixedBoundary OpenAdapters OpenCharacterization AlgebraAdequacy.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Literal Language.
From Revive.FreshParam.Codexv2.Research.Consequence Require Linked.
Import ListNotations.

Record represents Γ B (implementation representative:cm) := {
 ordinary_typed : FPL ∣ [] ∣ Γ ⊢c representative : B;
 keyed_typed : FPL ∣ [] ∣ map trV Γ ⊢c implementation : trC B;
 from_ordinary : forall Σ `{fplG Σ}, ⊢ present_qC (mode left_literal) Γ representative implementation B;
 to_ordinary : forall Σ `{fplG Σ}, ⊢ present_qC (mode right_literal) Γ implementation representative B
}.
Lemma source_rep Γ B m : Γ ⊢PLc m:B -> represents Γ B (trc m) m.
Proof.
 intros T;constructor;[apply (proj2 AlgebraAdequacy.embed_typed),T|exact (proj2 tr_typed _ _ _ _ T)| |].
 - intros;apply (proj1 (proj2 raw_translated _ _ _ _ T)).
 - intros;apply (proj2 (proj2 raw_translated _ _ _ _ T)).
Qed.
Lemma boundary Γ B p m : Forall (fun A=>plV A=true) Γ -> plC B=true -> represents Γ B p m ->
 ctx_equiv FPL (map trV Γ) (boundary_program false Γ B m) (WG Γ B p) (trC B).
Proof.
 intros G T [M P L R];apply native_sound.
 - apply boundary_program_typed;[exact G|exact T|]. now rewrite plain_map.
 - rewrite -public_program;apply boundary_program_typed;assumption.
 - intros;rewrite -public_program;iApply (open_conversion left_literal _ _ _ _ eq_refl G T);iApply L.
 - intros;rewrite -public_program;iApply (open_conversion right_literal _ _ _ _ eq_refl G T);iApply R.
Qed.

Definition assertion Γ B p q := exists m n,
 represents Γ B p m /\ represents Γ B q n /\ Linked.equation Γ B m n.

Theorem public_equivalence Γ B p q m n : Forall (fun A=>plV A=true) Γ -> plC B=true ->
 represents Γ B p m -> represents Γ B q n -> ctx_equiv FPL Γ m n B ->
 ctx_equiv FPL (map trV Γ) (WG Γ B p) (WG Γ B q) (trC B).
Proof.
 intros G T M N D;eapply ctx_equiv_trans;[apply ctx_equiv_sym;exact (boundary _ _ _ _ G T M)|].
 eapply ctx_equiv_trans;[|exact (boundary _ _ _ _ G T N)].
 change (ctx_equiv FPL (map (viewV true) Γ)
   (cross_program false true Γ B m) (cross_program false true Γ B n) (viewC true B)).
 apply cross_congruence;[exact G|exact T|];now rewrite plain_map.
Qed.
Theorem sound Γ B p q : Forall (fun A=>plV A=true) Γ -> plC B=true ->
 assertion Γ B p q -> ctx_equiv FPL (map trV Γ) (WG Γ B p) (WG Γ B q) (trC B).
Proof. intros G T (m & n & M & N & D);apply (public_equivalence _ _ _ _ _ _ G T M N),Linked.sound,D. Qed.
Theorem proof_translation Γ B m n : Literal.pureG Γ -> Γ ⊢PLc m:B -> Γ ⊢PLc n:B ->
 Γ ⨾ [] ⨾ [] ⊩ PEqC B m n -> assertion Γ B (trc m) (trc n).
Proof. intros G M N D;exists m,n;split;[apply source_rep,M|split;[apply source_rep,N|exact (Linked.source_equation _ _ _ _ G M N D)]]. Qed.
Theorem wrapped_transfer Γ B m n : Literal.pureG Γ -> Γ ⊢PLc m:B -> Γ ⊢PLc n:B ->
 Γ ⨾ [] ⨾ [] ⊩ PEqC B m n ->
 ctx_equiv FPL (map trV Γ) (WG Γ B (trc m)) (WG Γ B (trc n)) (trC B).
Proof.
 intros G M N D;apply sound;[apply Literal.pure_members,G|exact (proj2 Literal.type_of_source _ _ _ _ M G)|].
 exact (proof_translation _ _ _ _ G M N D).
Qed.
Print Assumptions source_rep.
Print Assumptions sound.
Print Assumptions wrapped_transfer.
