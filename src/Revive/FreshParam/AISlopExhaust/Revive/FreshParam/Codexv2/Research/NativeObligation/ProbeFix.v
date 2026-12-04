(* Full, two-sided native fixpoint induction for the separating relation.
   A heap observer may pass an arbitrary runtime thunk to a closed lambda.
   This transfers ordinary thunk eta to probes that duplicate the computation. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import FPLSubst OblTests.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Operational Require Import Approximants FreshStacks.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Observation.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import ChurchTest.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import HeapAnswers ModalChurch.
Import ListNotations.
Definition suspend m := Force (VThunk m).
Definition skip k := ren_cm id id (up_ren shift) k.
Lemma skip_typed B k D : FPL ∣ [] ∣ [TU B] ⊢c k:D ->
 FPL ∣ [] ∣ [TU B;TU B] ⊢c skip k:D.
Proof.
 intro K;pose proof (proj2 (typed_ren FPL) _ _ _ _ K id id (up_ren shift) [TU B;TU B]) as T.
 rewrite rinstId'_cty in T;apply T;intros [|[|i]];cbn;now rewrite ?rinstId'_cty.
Qed.
Definition vsubst1_value x y := subst_vl var_vty var_cty (scons y var_vl) x.
Lemma discharge k x y : vsubst1 (vsubst1 (skip k) x) y = vsubst1 k (vsubst1_value x y).
Proof.
 unfold vsubst1,vsubst1_value,skip;rewrite renSubst_cm,substSubst_cm;
 apply ext_cm;intros [|i];cbn;rewrite ?instId'_vty,?instId'_cty;reflexivity.
Qed.
Definition caller m := App (Force (var_vl 0)) (VThunk (ren_cm id id shift m)).
Lemma call_lam w B k m : steps w (test (caller m) (Lam (TU B) k)) w (vsubst1 k (VThunk m)).
Proof.
 unfold test,caller,vsubst1;cbn [subst_cm subst_vl];rewrite renSubst_cm.
 rewrite idSubst_cm by (intros;reflexivity).
 eapply St_step;[apply S_App,S_Force|];eapply St_step;[apply S_Beta|constructor].
Qed.
Lemma observer_suspend w B k m : FPL ∣ [] ∣ [TU B] ⊢c k:TObs ->
 FPL ∣ w ∣ [] ⊢c m:B ->
 forall o,reached w (test k (suspend m)) o <-> reached w (test k m) o.
Proof.
 intros K M. pose proof (thunk_eta_rule [TU B] B TObs (var_vl 0) (skip k)
    ltac:(constructor;reflexivity) (skip_typed _ _ _ K)) as E.
 pose proof (sound _ _ _ _ (context_rule _ _ _ _ (CLam (TU B) CHole) [] (TArr (TU B) TObs)
    E ltac:(apply CT_Lam;[exact I|constructor]))) as C.
 assert (T:FPL ∣ w ∣ [TU (TArr (TU B) TObs)] ⊢c caller m:TObs).
 { unfold caller;eapply T_App;[apply T_Force,T_Var;reflexivity|apply T_Thunk].
   pose proof (typed_wk _ _ _ _ _ (TU (TArr (TU B) TObs)) (T_Thunk _ _ _ _ _ M)) as U.
   inversion U;subst;assumption. }
 intros o;pose proof (contextual_at_heap _ _ _ _ w (TArr (TU B) TObs) CHole (caller m)
    C (conj (CT_Hole _ _ _) T) o) as O. cbn [cplug] in O.
 rewrite !(head_prefix _ _ _ _ (call_lam _ _ _ _) o), !discharge in O. exact O.
Qed.

Lemma probe_suspend w m n : FPL ∣ w ∣ [] ⊢c m:answer -> FPL ∣ w ∣ [] ⊢c n:answer ->
 (probe_family w (suspend m) (suspend n) <-> probe_family w m n).
Proof.
 intros M N. pose proof (observer_suspend w _ _ _ (proj1 (probes_typed [])) M) as L.
 pose proof (observer_suspend w _ _ _ (proj2 (probes_typed [])) N) as R.
 rewrite !(proj1 (probes _)) in L; rewrite !(proj2 (probes _)) in R.
 split;intros F o;[apply iff_trans with (nn (reached w (once (suspend m)) o));
    [symmetry;apply nn_iff,L|eapply iff_trans;[apply F|apply nn_iff,R]]|
   apply iff_trans with (nn (reached w (once m) o));[apply nn_iff,L|eapply iff_trans;[apply F|symmetry;apply nn_iff,R]]].
Qed.
Lemma probe_bottom w : probe_family w (loop answer) (loop answer).
Proof.
 apply nonlinear_includes;intros o;split;intros E;exfalso;
   destruct o as [[|]|];first [eapply (bottom_probe w answer _ (Some VTru));exact E|eapply (bottom_probe w answer _ (Some VFls));exact E|eapply (bottom_probe w answer _ None);exact E].
Qed.
Definition typed_fixclosed (R:computation_family) :=
 forall w body other,
 FPL ∣ w ∣ [TU answer] ⊢c body:answer -> FPL ∣ w ∣ [TU answer] ⊢c other:answer ->
 (forall x y,FPL ∣ w ∣ [] ⊢c x:answer -> FPL ∣ w ∣ [] ⊢c y:answer ->
   R w x y -> R w (vsubst1 body (VThunk x)) (vsubst1 other (VThunk y))) ->
 R w (Fix answer body) (Fix answer other).
Theorem genuine_fix_induction : typed_fixclosed probe_family.
Proof.
 intros w p q P Q Step. eapply probe_limits;[apply finite_fix|apply finite_fix|]. intro i.
 induction i as [|i I];[apply probe_bottom|].
 pose proof (approximate_typed i FPL w [] answer p Logic.I P) as M.
 pose proof (approximate_typed i FPL w [] answer q Logic.I Q) as N.
 apply (proj2 (probe_suspend w _ _ (typed_vsubst1 _ _ _ _ _ _ _ P (T_Thunk _ _ _ _ _ M))
    (typed_vsubst1 _ _ _ _ _ _ _ Q (T_Thunk _ _ _ _ _ N)))).
 apply Step;assumption.
Qed.
Theorem fix_induction_still_insufficient :
 ~native_church_instance (fun R=>modal_computation_relation R /\
     (forall w,R w (loop answer) (loop answer)) /\ typed_fixclosed R).
Proof.
 intro H;apply generator_fails,H.
 - split;[|split;[apply probe_bottom|apply genuine_fix_induction]].
   split;[intro;apply nonlinear_includes,nonlinear_pointed|].
   split;[apply probe_limits|]. split;[apply probe_stable|]. split;[apply future_probe|apply probe_respects].
 - intros;apply nonlinear_includes,callback_agrees;assumption.
Qed.
Print Assumptions genuine_fix_induction.
Print Assumptions fix_induction_still_insufficient.
