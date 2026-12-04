(* A heterogeneous program relation is a congruence for all native
   contexts. Endpoint equality suffices to replace a source term under
   any such context, since types respect replacement at each run. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Families Reindex Edges Endpoint Dynamic Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality Programs.
Import ListNotations.

Lemma contexts {Z:Set} Γ B (ms:Z->cm) : open_c Γ ms B ->
 (forall K D A, FPL ∣ Γ ⊢ B ⇝c K : D ⊢ A -> open_c D (fun z=>cplug K (ms z)) A) /\
 (forall K D A, FPL ∣ Γ ⊢ B ⇝v K : D ⊢ A -> open_v D (fun z=>vplug K (ms z)) A).
Proof.
 intros Rel;apply ctx_typed_ind;intros;cbn [cplug vplug].
 all:repeat match goal with
 | T:FPL ∣ [] ∣ _ ⊢v _:_ |- _ => pose proof (proj1 (fundamental Z) _ _ _ _ T eq_refl);clear T
 | T:FPL ∣ [] ∣ _ ⊢c _:_ |- _ => pose proof (proj2 (fundamental Z) _ _ _ _ T eq_refl);clear T
 end.
 all:first [assumption|apply force_comp;assumption|apply lam_comp;assumption|eapply app_comp;eassumption|
   apply allV_comp;assumption|apply instV_comp;assumption|apply allC_comp;assumption|apply instC_comp;assumption|
   apply recB_comp;assumption|eapply recProd_comp;eassumption|apply halt_comp;assumption|apply fix_comp;assumption|
   apply new_comp;assumption|eapply match_comp;eassumption|apply pair_value;assumption|apply thunk_value;assumption|
   eapply inject_value;eassumption].
Qed.

Definition ground_env I := @Env I (fun _=>dynamic I) (fun _=>observe exact_cost I).
Lemma ground_env_wf I : well_formed (ground_env I).
Proof.
 split;intro x;[exact (dynamic_span I)|]. split;[exact (observe_span _ cost_symmetric cost_transitive I)|exact (ground_closed I)].
Qed.

Lemma ground_adequacy p q : open_c [] (pair p q) TObs -> agree_observations [] p [] q.
Proof.
 intro H;apply depth_adequate;intro n.
 specialize (H bool bool identifier (ground_env bool) n identifier [] (fun _=>var_vty)(fun _=>var_cty)(fun _=>var_vl)
   (ground_env_wf _) ltac:(intros [|x] A E;discriminate)).
 apply now in H;specialize (H false true);cbn [pair identifier heap] in H.
 now rewrite !instId'_cm in H.
Qed.

Theorem native_adequacy Γ B m n : FPL ∣ [] ∣ Γ ⊢c m:B -> FPL ∣ [] ∣ Γ ⊢c n:B ->
 open_c Γ (pair m n) B -> ctx_equiv FPL Γ m n B.
Proof.
 intros M N Rel;apply (contextual_observations_exact _ _ _ _ M N).
 intros K T o. pose proof (proj1 (contexts Γ B _ Rel) K [] TObs T) as E.
 assert (G:open_c [] (pair (cplug K m)(cplug K n)) TObs).
 { intros I J d e k f w α β γ W H. apply (proj1 (proj2 (proj2 type_spans TObs I e W)) k J f w (fun j=>
       subst_cm (α j)(β j)(γ j)(cplug K (pair m n (d j))))).
   - intro j;destruct (d j);reflexivity.
   - exact (E I J d e k f w α β γ W H). }
 pose proof (ground_adequacy _ _ G) as A. destruct o as [[]|];[apply (A yes)|apply (A no)|apply (A Replay.error)].
Qed.

(* A formula model need supply only equality at a single chosen execution.
   The same type and program substitutions close both sides of its equation. *)
Definition endpoint_equation Γ B m m' :=
 forall (I J:Set) (e:env I) n (f:J->I) w (j:J) (α:nat->vty)(β:nat->cty) γ,
 well_formed e -> bindings e n f w Γ γ ->
 at_index (C B e) n J f w j (subst_cm α β (γ j) m) (subst_cm α β (γ j) m').

Theorem equation_to_program Γ B m m' : FPL ∣ [] ∣ Γ ⊢c m:B ->
 endpoint_equation Γ B m m' -> open_c Γ (pair m m') B.
Proof.
 intros M E I J d e n f w α β γ W G.
 pose proof (proj2 (fundamental bool) [] Γ m B M eq_refl I J d e n f w α β γ W G) as Self.
 pose proof (proj2 type_spans B I e W) as [AR [P S]].
 eapply S;[exact Self|]. intro j. destruct (d j).
 - exact (E I J e n f w j (α j) (β j) γ W G).
 - exact (index_domain I cm (C B e) (proj1 AR) P n J f w _ j Self).
Qed.
Corollary endpoint_adequacy Γ B m m' : FPL ∣ [] ∣ Γ ⊢c m:B -> FPL ∣ [] ∣ Γ ⊢c m':B ->
 endpoint_equation Γ B m m' -> ctx_equiv FPL Γ m m' B.
Proof. intros M N E;apply native_adequacy;[exact M|exact N|apply equation_to_program;assumption]. Qed.
Print Assumptions endpoint_adequacy.
