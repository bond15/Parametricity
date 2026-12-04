(* Meaning of an arbitrary marked higher-order sequent, after installing
   native generation. Each free program variable may be instantiated by any closed
   native value of its type. Predicate variables range over the
   extensional predicates of the realizing model at their indicated sorts. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic.
From Revive.FreshParam.Codex.Bridge Require Import
 Algebra NativeAlgebra AbstractAlgebra AlgebraAdequacy AlgebraContexts.
From Revive.FreshParam.Codex.ScriptReplay Require Import
 Soundness CaseTypes Emission RawTerms TypedInterface.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Marked Presentation.
From Revive.FreshParam.Codexv2.Research.Consequence Require Certificate Realization.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require TypedDisplay Native.
Import ListNotations.

Definition world η := penv_subst Certificate.specializeD var_cty η.
Definition read_value p := emitV (subst_vl var_vty var_cty AlgebraAdequacy.arguments p).
Definition environment (xs:list uv) := fun i=>nth i (xs ++ [emitV native]) UTru.

Lemma native_value η A v : FPL ∣ [] ∣ [] ⊢v v:A ->
 tPV (semV (handleV A)) η (emitV v) (emitV v).
Proof.
 intro T;pose proof (proj1 self [] [] v A T eq_refl) as V.
 destruct (rawV_dom _ _ _ _ (diag η) var_uv var_uv V (wf_diag η)
     ltac:(intros [|i] X E;discriminate)) as [D _].
 now rewrite instId'_uv in D.
Qed.
Lemma native_argument η A v p : vi [] A v p ->
 tPV (semV (compiled_type A)) (world η) (read_value p) (read_value p).
Proof.
 intros [_ P];unfold world. apply (sem_substP_V _ _ _ η).
 unfold compiled_type;rewrite (proj1 Certificate.recover_types _ (proj1 Certificate.converted A)).
 apply native_value. pose proof (proj1 (typed_subst FPL) _ _ _ _ P var_vty var_cty
    AlgebraAdequacy.arguments [] (okS_id FPL)) as S.
 rewrite subst_id_vty in S;apply S.
 intros [|[|i]] T E;try discriminate;injection E as <-;rewrite subst_id_vty;apply native_typed.
Qed.
Lemma native_generator η :
 tPV (semV abstract_generator) (world η) (emitV native) (emitV native).
Proof.
 unfold world;apply (sem_substP_V _ _ _ η).
 unfold abstract_generator;rewrite (proj1 Certificate.recover_types generator ltac:(repeat split)).
 apply native_value,native_typed.
Qed.

Inductive actual : list vty -> list vl -> list vl -> Prop :=
| nil : actual [] [] []
| cons A Γ v vs r rs : vi [] A v r -> actual Γ vs rs -> actual (A::Γ) (v::vs) (r::rs).
Theorem represent_values Γ vs : Forall2 (fun A v=>FPL ∣ [] ∣ [] ⊢v v:A) Γ vs ->
 exists rs,actual Γ vs rs.
Proof.
 induction 1;[exists [];constructor|]. destruct IHForall2 as [rs R].
 destruct (vi_total _ _ _ H) as [r E];exists (r::rs);constructor;assumption.
Qed.
Lemma environment_valid η Γ vs rs : actual Γ vs rs ->
 GrelP (world η) (hG schematic Γ) (environment (map read_value rs)) (environment (map read_value rs)).
Proof.
 induction 1.
 - intros [|[|i]] T E;try discriminate;injection E as <-;apply native_generator.
 - intros [|i] T E;[injection E as <-;apply (native_argument _ _ _ _ H)|exact (IHactual i T E)].
Qed.

Theorem valid_at_native_values (Γ:list vty) Δ H
  (p:Presentation.assertion Realization.presents schematic Γ Δ) :
 Presentation.sequent H p -> forall η vs rs,actual Γ vs rs ->
 forall δ, Dwf δ -> DrelP (world η) (map (hL schematic) Δ) δ δ ->
 (forall h,In h H -> holds (world η) (environment (map read_value rs)) δ (code (representative h))) ->
 holds (world η) (environment (map read_value rs)) δ (code (representative p)).
Proof.
 intros D η vs rs A δ Well Log Hyps. 
 eapply (soundness _ _ _ _ D);[exact Well|exact (environment_valid _ _ _ _ A)|exact Log|].
 intros ψ I;unfold readings, witnesses in I;rewrite map_map in I.
 apply in_map_iff in I as (h & <- & I);apply Hyps,I.
Qed.
Print Assumptions valid_at_native_values.

Theorem native_sequent Γ Δ H (p:Native.assertion schematic Γ Δ) :
 Native.sequent H p -> forall η vs rs,actual Γ vs rs ->
 forall δ, Dwf δ -> DrelP (world η) (map (hL schematic) Δ) δ δ ->
 (forall h,In h H -> holds (world η) (environment (map read_value rs)) δ
                            (code (TypedDisplay.interpretation h))) ->
 holds (world η) (environment (map read_value rs)) δ (code (TypedDisplay.interpretation p)).
Proof.
 intros D η vs rs A δ Well Log Hyps.
 eapply (soundness _ _ _ _ D);[exact Well|exact (environment_valid _ _ _ _ A)|exact Log|].
 intros ψ I;unfold Marked.readings,TypedDisplay.readings in I;rewrite map_map in I.
 apply in_map_iff in I as (h & <- & I);apply Hyps,I.
Qed.
Print Assumptions native_sequent.
