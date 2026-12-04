(* The allocation guard is an ordinary formula in the target logic.
   Its parameters include the relation on newly allocated keys.  The
   result relation has to be a homomorphism relation for this operation.
   No identity-extension or relational-allocation axiom is used here. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Derived PLRules.
From Revive.FreshParam.Codex.Bridge Require Import Stacks.
From Revive.FreshParam.Codexv2.Research.Boundary Require Kernel.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
Import ListNotations.
Open Scope prop_scope.

Definition call k x := App (Force k) x.
Definition allocate A k :=
  New A (call (ren_vl id id unscoped.shift k) (var_vl 0)).

Definition preserves_keys A A' keys outputs k l :=
  ∀ᵥ TCase A, ∀ᵥ TCase A',
  app2 (lift_vln 2 keys) (var_vl 1) (var_vl 0) ⇒
  appC (lift_vln 2 outputs)
    (call (ren_vl id id sh2 k) (var_vl 1))
    (call (ren_vl id id sh2 l) (var_vl 0)).

Definition allocation_algebra A A' B B' keys outputs :=
  ∀ᵥ TU (TArr (TCase A) B), ∀ᵥ TU (TArr (TCase A') B'),
  preserves_keys A A' (lift_vln 2 keys) (lift_vln 2 outputs) (var_vl 1) (var_vl 0) ⇒
  appC (lift_vln 2 outputs) (allocate A (var_vl 1)) (allocate A' (var_vl 0)).

(* At two arbitrary key types and answer types, in the generic context of
   two relation variables.  There are no restrictions on the two callbacks. *)
Definition A0 := var_vty 1.
Definition A1 := var_vty 0.
Definition B0 := var_cty 1.
Definition B1 := var_cty 0.
Definition left_k := TU (TArr (TCase A0) B0).
Definition right_k := TU (TArr (TCase A1) B1).
Definition keys := var_ltm 1.
Definition answers := var_ltm 0.
Definition relations := [CRel B0 B1; Rel (TCase A0) (TCase A1)].
Definition guard := allocation_algebra A0 A1 B0 B1 keys answers.
Definition premise := preserves_keys A0 A1 keys answers (var_vl 1) (var_vl 0).
Definition allocated := appC answers (allocate A0 (var_vl 1)) (allocate A1 (var_vl 0)).

Theorem algebra_elimination : [right_k;left_k] ⨾ relations ⨾ [guard;premise] ⊩₀ allocated.
Proof.
 pose proof (F_Hyp empty [right_k;left_k] relations [guard;premise] guard (in_eq _ _)) as H.
 pose proof (F_AllVE empty _ _ _ _ _ (var_vl 1) H ltac:(apply T_Var;reflexivity)) as H1.
 pose proof (F_AllVE empty _ _ _ _ _ (var_vl 0) H1 ltac:(apply T_Var;reflexivity)) as H2.
 apply (F_ImpE empty _ _ _ premise allocated H2).
 apply F_Hyp;right;left;reflexivity.
Qed.

(* The syntactic Church producer reduces to one freshly bound key in each
   hand, without a parametricity or allocation axiom. *)
Definition church_call A B k := App (TAppC (newF A) B) k.
Lemma church_call_pure A B k :
 pure_steps (church_call A B k) (allocate A k).
Proof.
 unfold church_call,newF,allocate,call.
 eapply PS_cons;[intros;apply S_App,S_BetaC|].
 eapply PS_cons;[intros;apply S_Beta|].
 unfold tsubstC,vsubst1. cbn. rewrite !renSubst_vty.
 repeat rewrite subst_id_vty.
 asimpl. apply PS_refl.
Qed.
Lemma church_call_steps s A B k : steps s (church_call A B k) s (allocate A k).
Proof. apply pure_steps_state,church_call_pure. Qed.
Print Assumptions algebra_elimination.

(* Every nonlogical computation equation used here is a derivation in the
   native equational calculus. Kernel.sound proves its observational validity. *)
Inductive program_equations : axiom_family :=
| program_equation G D B m n : Kernel.equation G B m n ->
  program_equations G D (PEqC B m n).

Lemma church_beta G D A B k : G ⊢Fv k : TU (TArr (TCase A) B) ->
 program_equations G D (PEqC B (allocate A k) (church_call A B k)).
Proof.
 intros K. apply program_equation,Kernel.symmetry_rule,Kernel.equation_rule.
 - unfold church_call. eapply T_App; [|exact K].
   rewrite <- (FTy_inst (TCase A) B).
   apply T_TAppC; [exact I|apply T_NewF].
 - apply T_New;[reflexivity|]. unfold call. eapply T_App.
   + apply T_Force,typed_wk,K.
   + apply T_Var;reflexivity.
 - apply Kernel.internal,church_call_pure.
Qed.

Definition produced := appC answers
  (church_call A0 B0 (var_vl 1)) (church_call A1 B1 (var_vl 0)).

Lemma core_monotone a b : (forall G D p, a G D p -> b G D p) ->
  forall G D F p, fderiv a G D F p -> fderiv b G D F p.
Proof.
 intros I G D F p H; induction H; eauto using fderiv.
Qed.

(* Applying the allocation guard proves the source Church elimination
   formula for the actual freshly allocated keys. *)
Theorem native_church_elimination :
 fderiv program_equations [right_k;left_k] relations [guard;premise] produced.
Proof.
 set (g := [right_k;left_k]).
 set (f := [guard;premise]).
 assert (E : fderiv program_equations g relations f allocated).
 { eapply (core_monotone empty program_equations);[intros ? ? ? H;destruct H|exact algebra_elimination]. }
 assert (EL : fderiv program_equations g relations f (PEqC B0
   (allocate A0 (var_vl 1)) (church_call A0 B0 (var_vl 1)))).
 { apply F_Axiom,church_beta,T_Var;reflexivity. }
 assert (ER : fderiv program_equations g relations f (PEqC B1
   (allocate A1 (var_vl 0)) (church_call A1 B1 (var_vl 0)))).
 { apply F_Axiom,church_beta,T_Var;reflexivity. }
 set (mid := appC answers (church_call A0 B0 (var_vl 1)) (allocate A1 (var_vl 0))).
 assert (Em : fderiv program_equations g relations f mid).
 { refine (F_Subst _ _ _ _ _ _ _ (app2 answers (var_vl 0) (VThunk (allocate A1 (var_vl 1))))
   _ EL E).
   eapply FL_AppV; [eapply FL_AppV; [apply FL_Var;reflexivity|apply T_Var;reflexivity]|].
   apply T_Thunk,T_New;[reflexivity|]. eapply T_App; [apply T_Force,T_Var;reflexivity|apply T_Var;reflexivity]. }
 refine (F_Subst _ _ _ _ _ _ _
   (app2 answers (VThunk (church_call A0 B0 (var_vl 2))) (var_vl 0)) _ ER Em).
 eapply FL_AppV;[eapply FL_AppV;[apply FL_Var;reflexivity|]|apply T_Var;reflexivity].
 apply T_Thunk. eapply T_App; [|apply T_Var;reflexivity].
 apply (T_TAppC _ _ _ _ (TArr (TU (TArr (ren_vty id unscoped.shift (TCase A0)) (var_cty 0))) (var_cty 0))).
 - exact I.
 - apply T_NewF.
Qed.
Print Assumptions native_church_elimination.
