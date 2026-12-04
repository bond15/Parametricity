(* Each of FPL's strict elimination frames is a morphism of computation
   algebras.  Congruence supplies respect for native equality, operational
   scope extrusion supplies respect for allocation. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import IrisLang CtxEquiv.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import Strict Subalgebras.
Import ListNotations.

Definition as_context e :=
 match e with AppCtx v => CAppL CHole v
 | TAppVCtx A => CTAppV CHole A | TAppCCtx B => CTAppC CHole B end.
Lemma fill_plug e m : fill_citem e m = cplug (as_context e) m.
Proof. destruct e;reflexivity. Qed.

Theorem strict_morphism A B e :
 (forall G, FPL ∣ G ⊢ A ⇝c as_context (e G) : G ⊢ B) ->
 (forall G V, e (TCase V::G) = raise_item (e G)) ->
 morphism A B (fun G => fill_citem (e G)).
Proof.
 intros E W. assert (T : forall G m, FPL ∣ [] ∣ G ⊢c m : A ->
   FPL ∣ [] ∣ G ⊢c fill_citem (e G) m : B).
 { intros. rewrite fill_plug. eapply (proj1 (plug_typed _ _ _ _ H));apply E. }
 constructor;[exact T| | |].
 - intros G m n H. rewrite !fill_plug;apply (ctx_equiv_cong _ _ _ _ _ _ _ _ H),E.
 - intros G V m M. apply ctx_equiv_sym,lockstep_equation.
   + apply T,T_New;[reflexivity|exact M].
   + apply T_New;[reflexivity|apply T,M].
   + rewrite W. apply new_scope_square.
 - intros G xs x L. apply map_limit;[|exact L].
   unfold compatible;intros b m n H; destruct (e G);cbn;constructor;auto using ap_refl.
   apply (proj1 (ap_refl _)).
Qed.
Print Assumptions strict_morphism.
