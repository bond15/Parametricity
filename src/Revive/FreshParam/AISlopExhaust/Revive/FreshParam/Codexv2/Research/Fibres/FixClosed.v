(* The ordinary thunk-value reading of the two source rules D_AdmEq and
   D_FixInd. The function, its argument, and the recursive body are native
   syntactic programs from the definition of PLLogic.FixClosed. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules CtxEquiv.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import ProgramPredicates Values.
From Revive.FreshParam.Codexv2.Research.Fibres Require Import Admissibility AdmissibilityPredicate ThunkSort.
Import ListNotations.

Definition predicate (G:list vty) B (D:list vty) T (R:vl->vl->Prop) :=
 forall v x w y,ctx_equiv_v FPL G v x (TU B) -> ctx_equiv_v FPL D w y (TU T) ->
 (R v w <-> R x y).
Definition on_thunks G B D T (R:vl->vl->Prop) (m:programs G B) (n:programs D T) :=
 R (VThunk (proj1_sig m)) (VThunk (proj1_sig n)).
Definition Adm G B D T R := adm (on_thunks G B D T R).
Theorem adm_eq G B : Adm G B G B (fun v w=>ctx_equiv_v FPL G v w (TU B)).
Proof.
 assert (E:forall x y:programs G B,@PublicPredicates.same (observations G B) x y <->
  on_thunks G B G B (fun v w=>ctx_equiv_v FPL G v w (TU B)) x y).
 { intros x y;split;[apply thunks_respect|intro H].
   pose proof (force_respects G B _ _ (T_Thunk _ _ _ _ _ (proj2_sig x)) (T_Thunk _ _ _ _ _ (proj2_sig y)) H) as F.
   eapply ctx_equiv_trans;[apply ctx_equiv_sym,force_thunk;exact (proj2_sig x)|].
   eapply ctx_equiv_trans;[exact F|apply force_thunk;exact (proj2_sig y)]. }
 apply (proj1 (AdmissibilityPredicate.extensional G B G B _ _ E)),equality_admissible.
Qed.

Definition recursive_body f := App (Force (ren_vl id id shift f)) (var_vl 0).
Definition native_fix B f := Fix B (recursive_body f).
Lemma body_typed G B f : FPL ∣ [] ∣ G ⊢v f:TU (TArr (TU B) B) ->
 FPL ∣ [] ∣ TU B::G ⊢c recursive_body f:B.
Proof. intro F;apply (T_App _ _ _ _ _ (TU B));[apply T_Force,typed_wk,F|apply T_Var;reflexivity]. Qed.
Lemma fill_body f x : vsubst1 (recursive_body f) x=App (Force f) x.
Proof. unfold vsubst1,recursive_body;cbn;rewrite renSubst_vl;f_equal;f_equal;apply idSubst_vl;reflexivity. Qed.

Definition closed_under_fix G B D T (R:vl->vl->Prop) :=
 forall f g,FPL ∣ [] ∣ G ⊢v f:TU (TArr (TU B) B) -> FPL ∣ [] ∣ D ⊢v g:TU (TArr (TU T) T) ->
 (forall x y,FPL ∣ [] ∣ G ⊢v x:TU B -> FPL ∣ [] ∣ D ⊢v y:TU T ->
    R x y -> R (VThunk (App (Force f) x)) (VThunk (App (Force g) y))) ->
 R (VThunk (native_fix B f)) (VThunk (native_fix T g)).

Theorem fix_closed G B D T R : predicate G B D T R -> Adm G B D T R -> closed_under_fix G B D T R.
Proof.
 intros E A f g F K Step.
 pose (h:=(exist _ _ (body_typed G B f F)):programs (TU B::G) B).
 pose (k:=(exist _ _ (body_typed D T g K)):programs (TU T::D) T).
 change (on_thunks G B D T R (term_fix h) (term_fix k)).
 eapply fix_induction;[|exact A|].
 - intros x x' y y' X Y;apply E;apply thunks_respect;assumption.
 - intros x y Z;unfold on_thunks,unfold_at;cbn [proj1_sig];unfold h,k;cbn [proj1_sig].
   rewrite !fill_body;apply Step;[apply T_Thunk;exact (proj2_sig x)|apply T_Thunk;exact (proj2_sig y)|exact Z].
Qed.
Print Assumptions adm_eq.
Print Assumptions fix_closed.
