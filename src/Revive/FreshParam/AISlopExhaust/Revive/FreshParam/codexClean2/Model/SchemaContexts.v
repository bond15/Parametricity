(* A heterogeneous equation at a PL interface is preserved by every FPL
   context whose allocations have closed FPL payload types. *)
From Stdlib Require Import List.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Endpoint Dynamic Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality Programs Adequacy EndpointLaws PredicateSpans AdmissiblePredicates RelativePredicates RelativeUniversals DynamicPredicates LogicalTypes LogicalPrograms IdentityExtension SchemaPrograms.
Import ListNotations.
Local Abbreviation BV := (binary_v schemas value_relation comp_relation (@valid)).
Local Abbreviation BC := (binary_c schemas value_relation comp_relation (@valid)).
Local Abbreviation W := (fun I e (H:@valid I e)=>H).
Local Abbreviation TV := (fun A (_:okV FPL A) I e=>proj1(all_types schemas) A I e).
Local Abbreviation TC := (fun B (_:okC FPL B) I e=>proj2(all_types schemas) B I e).
Local Abbreviation VL := (fun _ _ g r s D=>stable_along g r s D).
Local Abbreviation CL := (fun _ _ g r s D=>relative_along g r s D).
Local Abbreviation project := (fun _ _ g e=>valid_project g e).
Local Abbreviation addV := (fun _ e r s D=>valid_value e r s D).
Local Abbreviation addC := (fun _ e r s D=>valid_comp e r s D).
Local Abbreviation force := (force_related schemas FPL value_relation comp_relation (@valid) W computation_admissible TC).
Local Abbreviation lam := (lambda_related schemas FPL value_relation comp_relation (@valid) W value_admissible computation_admissible TV TC).
Local Abbreviation app := (apply_related schemas FPL value_relation comp_relation (@valid) W).
Local Abbreviation tabsV := (abstract_value schemas FPL value_relation comp_relation (@valid) W project addV value_admissible computation_admissible TV TC).
Local Abbreviation tabsC := (abstract_comp schemas FPL value_relation comp_relation (@valid) W project addC value_admissible computation_admissible TV TC).
Local Abbreviation tappV := (instantiate_value schemas FPL value_relation comp_relation (@valid) W VL TV).
Local Abbreviation tappC := (instantiate_comp schemas FPL value_relation comp_relation (@valid) W CL TC).
Local Abbreviation branch := (boolean_case schemas FPL value_relation comp_relation (@valid) W computation_admissible TC).
Local Abbreviation fields := (product_case schemas FPL value_relation comp_relation (@valid) W computation_admissible TC).
Local Abbreviation report := (halt_related schemas value_relation comp_relation (@valid)).
Local Abbreviation fixpoint := (fixpoint_related schemas FPL value_relation comp_relation (@valid) W computation_admissible TC).
Local Lemma pair_related Γ x y A B:BV Γ x A->BV Γ y B->BV Γ (fun z=>VPair(x z)(y z)) (TProd A B).
Proof. intros X Y I J e n f w α β γ α' β' δ G T;split;[apply(X I J e n f w α β γ α' β' δ)|apply(Y I J e n f w α β γ α' β' δ)];assumption. Qed.
Local Lemma suspend Γ x B:BC Γ x B->BV Γ (fun z=>VThunk(x z))(TU B).
Proof. intros X I J e n f w α β γ α' β' δ G T;apply(X I J e n f w α β γ α' β' δ);assumption. Qed.

Definition schema_context K:=safe_comp closed_payload (cplug K Err).
Definition schema_value_context K:=safe_value closed_payload (vplug K Err).
Theorem preserves_schema_equations Γ B ms:(forall z,FPL ∣ [] ∣ Γ ⊢c ms z:B)->BC Γ ms B->
 (forall K Δ T,FPL ∣ Γ ⊢ B ⇝c K : Δ ⊢ T->schema_context K->BC Δ (fun z=>cplug K(ms z)) T) /\
 (forall K Δ T,FPL ∣ Γ ⊢ B ⇝v K : Δ ⊢ T->schema_value_context K->BV Δ (fun z=>vplug K(ms z)) T).
Proof.
 intros Types Eq;apply ctx_typed_ind;unfold schema_context,schema_value_context;intros;cbn [cplug vplug safe_value safe_comp] in *.
 all:repeat match goal with H:_ /\ _ |- _ =>destruct H end.
 all:repeat match goal with
 | S:safe_value closed_payload ?v, T:FPL ∣ [] ∣ ?D ⊢v ?v:?A |- _ =>
  let R:=fresh in pose proof(proj1 schema_fundamental D v A T S) as R;clear S
 | S:safe_comp closed_payload ?m, T:FPL ∣ [] ∣ ?D ⊢c ?m:?A |- _ =>
  let R:=fresh in pose proof(proj2 schema_fundamental D m A T S) as R;clear S
 | H:safe_comp closed_payload ?x -> BC _ _ _, S:safe_comp closed_payload ?x |- _ =>specialize(H S)
 | H:safe_value closed_payload ?x -> BV _ _ _, S:safe_value closed_payload ?x |- _ =>specialize(H S)
 end.
 all:try assumption.
 all:first [eapply force|eapply lam|eapply app|eapply tabsV|eapply tabsC|eapply tappV|eapply tappC|
 eapply branch|eapply fields|eapply report|eapply fixpoint|eapply schema_new|eapply schema_inspect|eapply schema_inject|eapply pair_related|eapply suspend].
 all:first [eassumption|exact Logic.I|apply native_types|intro z;eassumption|
  intro z;apply(proj1(plug_typed FPL Γ B (ms z)(Types z)));eassumption|
  intro z;apply(proj2(plug_typed FPL Γ B (ms z)(Types z)));eassumption].
Qed.

Local Lemma ground_programmes ms:BC [] ms TObs->agree_observations [] (ms false) [] (ms true).
Proof.
 intro H;apply depth_adequate;intro n.
 specialize(H unit unit (diagonal(ground_env unit)) n identifier [] (constant var_vty)(constant var_cty)(constant var_vl)
  (constant var_vty)(constant var_cty)(constant var_vl)(diagonal_well_formed _ (ground_env_wf _))).
 assert(G:program_substitutions schemas value_relation comp_relation (diagonal(ground_env unit)) n identifier [] [] (constant var_vl)(constant var_vl))
  by (repeat split;intros [|x] A E;discriminate).
 specialize(H G);apply now in H;specialize(H(false,tt)(true,tt)).
 cbn [choose fst snd compose constant heap pull] in H;rewrite !instId'_cm in H;exact H.
Qed.
Lemma native_at_interface Γ B ms:Forall(fun A=>plV A=true) Γ->plC B=true->
 binary_c no_dynamic value_relation comp_relation (@valid) Γ ms B->BC Γ ms B.
Proof.
 intros Pure Ty H I J e n f w α β γ α' β' δ W' [L [R G]].
 apply(proj2(pure_predicates schemas value_relation comp_relation) B Ty I e);apply H;[exact W'|split;[exact L|split;[exact R|]]].
 intros x A InΓ;assert(T:plV A=true) by (apply(proj1(Forall_forall _ _) Pure);eapply nth_error_In;exact InΓ).
 apply(proj1(pure_predicates schemas value_relation comp_relation) A T I e),G,InΓ.
Qed.

Definition schema_contextual_equivalence Γ B left right :=
  FPL ∣ [] ∣ Γ ⊢c left : B /\ FPL ∣ [] ∣ Γ ⊢c right : B /\
  forall context, ctx_typed FPL context Γ B -> schema_context context ->
    same_outcome (cplug context left) (cplug context right).

(* The equation quantifies over heterogeneous closing value and type
   substitutions. The FPL context can capture them under its binders. *)
Theorem schema_contextual Γ B m p :
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  FPL ∣ [] ∣ Γ ⊢c m : B -> FPL ∣ [] ∣ Γ ⊢c p : B ->
  binary_c no_dynamic value_relation comp_relation (@valid) Γ (Edges.pair m p) B ->
  schema_contextual_equivalence Γ B m p.
Proof.
 intros Pure Ty M P E;split;[exact M|split;[exact P|]];intros K T S.
 assert(Two:forall z:bool,FPL ∣ [] ∣ Γ ⊢c Edges.pair m p z:B) by (intros [];assumption).
 pose proof(proj1(preserves_schema_equations Γ B (Edges.pair m p) Two (native_at_interface Γ B _ Pure Ty E)) K [] TObs T S) as H.
 pose proof(ground_programmes _ H) as G;split;[|exact(G Replay.error)].
 intros b;split;intro Stops.
 - destruct(halting_boolean _ _ (proj1(plug_typed _ _ _ _ M) K [] TObs T) Stops) as [->| ->];[apply(G yes)|apply(G no)];exact Stops.
 - destruct(halting_boolean _ _ (proj1(plug_typed _ _ _ _ P) K [] TObs T) Stops) as [->| ->];[apply(G yes)|apply(G no)];exact Stops.
Qed.
(* Both schema backends use the same list of allocation sites. The native
   model accepts every closed FPL schema in that list. *)
From Revive.FreshParam.codexClean2.Target Require Encoding.
Lemma checks_sites (P:vty->Prop) :
 (forall v,safe_value P v <-> Forall P (Encoding.sitesV v)) /\
 (forall m,safe_comp P m <-> Forall P (Encoding.sitesC m)).
Proof.
 apply safe_terms_ind;intros;cbn [safe_value safe_comp Encoding.sitesV Encoding.sitesC];
 repeat rewrite Forall_app;repeat match goal with H:_ <-> _ |- _=>rewrite H;clear H end;
 try tauto;try solve[split;intros;[constructor|exact Logic.I]].
 split;[intros [A M];constructor;assumption|intros H;inversion H;subst;auto].
Qed.
Definition accepts_native_context K := forallb closed_typeb (Encoding.context_sites K).
Lemma accepts_native_context_spec K : accepts_native_context K = true <-> schema_context K.
Proof.
 unfold accepts_native_context,schema_context,Encoding.context_sites;rewrite (proj2(checks_sites closed_payload)).
 apply classify_sites,closed_type_decides.
Qed.
Print Assumptions schema_contextual.
