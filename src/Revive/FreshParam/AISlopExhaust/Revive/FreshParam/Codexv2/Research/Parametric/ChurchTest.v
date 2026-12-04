(* Native specialization of the source theorem in ChurchLaw.v.  The
   relation class is a parameter: the obstruction identifies an equation
   a sound choice of computation relations has to satisfy. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Operational Require Import Approximants FreshStacks.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import ChurchLaw.
Import ListNotations.

Definition answer := FTy token.
Definition callback := VThunk (Lam token (ret token (var_vl 0))).
Definition native_call := invoke wrapped_name answer callback.

Lemma callback_agrees s v w : name_at s v w ->
  nonlinear_family s (apply_callback callback v) (apply_callback callback w).
Proof.
 intros (i & _ & -> & ->) o.
 assert (L : steps s (once (apply_callback callback (VName i))) s (Halt VTru))
  by (unfold once,bind,check_same,callback,apply_callback,ret;run).
 assert (R : steps s (twice (apply_callback callback (VName i))) s (Halt VTru))
  by (unfold twice,bind,check_same,callback,apply_callback,ret;run).
 now rewrite (head_prefix _ _ _ _ L o),(head_prefix _ _ _ _ R o).
Qed.

Lemma native_call_distinguished : ~ nonlinear_family [] native_call native_call.
Proof.
 intro H. assert (L : halts (once native_call) VTru) by
   (eexists; unfold native_call,callback,invoke,wrapped_name,once,bind;run).
 assert (R : halts (twice native_call) VFls) by
   (eexists; unfold native_call,callback,invoke,wrapped_name,twice,bind;run).
 discriminate (halts_det _ _ _ (proj1 (H (boolean true)) L) R).
Qed.

Lemma nonlinear_pointed s : nonlinear_family s Err Err.
Proof.
 intro o. assert (L : steps s (once Err) s Err) by (unfold once,bind;run).
 assert (R : steps s (twice Err) s Err) by (unfold twice,bind;run).
 now rewrite (head_prefix _ _ _ _ L o),(head_prefix _ _ _ _ R o).
Qed.

(* Exactly the instance of church_elimination at the native import.
   Related names are equal registered name values. *)
Definition native_church_instance (relations : computation_family -> Prop) :=
 forall S, relations S ->
   (forall s v w, name_at s v w ->
     S s (apply_callback callback v) (apply_callback callback w)) ->
   S [] native_call native_call.

Theorem separates_relation_classes :
  native_church_instance stack_closed /\
  ~native_church_instance (fun S => (forall s, S s Err Err) /\ forall s, chain_closed s (S s)).
Proof.
 split.
 - intros S C H. apply (fresh_stack_good [] answer answer S C);auto.
 - intro E. apply native_call_distinguished. apply E.
   + split; [apply nonlinear_pointed|apply nonlinear_preserves_limits].
   + exact callback_agrees.
Qed.
Print Assumptions separates_relation_classes.
