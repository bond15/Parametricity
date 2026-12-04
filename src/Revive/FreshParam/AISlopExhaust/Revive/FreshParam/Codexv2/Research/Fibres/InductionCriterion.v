(* The missing premise of fixpoint induction can instead live on the
   induction rule itself. For every extensional limit-closed predicate,
   native FixClosed is equivalent to containing the two bottoms. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Stacks.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel.
From Revive.FreshParam.Codexv2.Research.Fibres Require Import Admissibility ThunkSort FixClosed.
Import ListNotations.

Definition identity B := VThunk (Lam (TU B) (Force (var_vl 0))).
Lemma identity_typed G B : FPL ∣ [] ∣ G ⊢v identity B:TU (TArr (TU B) B).
Proof. apply T_Thunk,T_Lam;[exact I|apply T_Force,T_Var;reflexivity]. Qed.
Lemma identity_steps B x : pure_steps (App (Force (identity B)) x) (Force x).
Proof. econstructor;[intros;apply S_App,S_Force|];econstructor;[intros;apply S_Beta|constructor]. Qed.
Lemma identity_input G B x : FPL ∣ [] ∣ G ⊢v x:TU B ->
 ctx_equiv_v FPL G (VThunk (App (Force (identity B)) x)) x (TU B).
Proof.
 intro X;eapply ctx_equiv_trans;[apply thunks_respect,pure_equal with (n:=Force x)|apply thunk_force,X].
 - eapply T_App;[apply T_Force,identity_typed|exact X].
 - apply T_Force,X.
 - apply identity_steps.
Qed.
Lemma identity_body G B : equation (TU B::G) B (recursive_body (identity B)) (Force (var_vl 0)).
Proof.
 apply equation_rule;[apply body_typed,identity_typed|apply T_Force,T_Var;reflexivity|].
 apply internal;unfold recursive_body,identity;cbn [ren_vl ren_cm];cbn [ren_vty];rewrite ?rinstId'_cty.
 apply identity_steps.
Qed.
Lemma identity_fix G B : ctx_equiv FPL G (native_fix B (identity B)) (loop B) B.
Proof.
 apply Kernel.sound;exact (context_rule (TU B::G) B _ _ (CFix B CHole) G B (identity_body G B)
   (CT_Fix FPL (TU B::G) B CHole G B I (CT_Hole _ _ _))).
Qed.

Theorem necessary G B D T R : predicate G B D T R -> closed_under_fix G B D T R ->
 R (VThunk (loop B)) (VThunk (loop T)).
Proof.
 intros P H;pose proof (H (identity B) (identity T) (identity_typed G B) (identity_typed D T)) as F.
 assert (L:R (VThunk (native_fix B (identity B))) (VThunk (native_fix T (identity T)))).
 { apply F;intros x y X Y A;apply (P _ _ _ _ (identity_input G B x X) (identity_input D T y Y)),A. }
 apply (P _ _ _ _ (thunks_respect G B _ _ (identity_fix G B)) (thunks_respect D T _ _ (identity_fix D T))),L.
Qed.
Theorem fixpoint_induction_iff G B D T R : predicate G B D T R -> closure (on_thunks G B D T R) ->
 (closed_under_fix G B D T R <-> R (VThunk (loop B)) (VThunk (loop T))).
Proof.
 intros P L;split;[apply necessary with (G:=G)(D:=D),P|intro Base;apply fix_closed;[exact P|split;assumption]].
Qed.
Print Assumptions fixpoint_induction_iff.
