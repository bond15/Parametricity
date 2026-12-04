(* The literal once/twice unary predicate has the native limit and
   pointedness properties even though the freshly allocating Church
   producer violates the corresponding relation instance. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.Codex.Operational Require Import Approximants FreshStacks.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import PublicPredicates ProgramPredicates.
From Revive.FreshParam.Codexv2.Research.Fibres Require Import Admissibility AdmissibilityPredicate Equalizers RelationFormers ThunkSort.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Observation.
From Revive.FreshParam.Codexv2.Research.Obstructions Require Import LogicalTags.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import ChurchTest.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import HeapAnswers ModalChurch Unary.
Import ListNotations.

Lemma ordinary_at_any_heap G B m n w : FPL ∣ [] ∣ G ⊢c m:B -> FPL ∣ [] ∣ G ⊢c n:B ->
 (equal_at G B m n w <-> ctx_equiv FPL G m n B).
Proof.
 intros M N;split.
 - intro H;apply (contextual_observations_exact _ _ _ _ M N);intros C T o.
   pose proof (proj1 (plug_typed _ _ _ _ M) _ _ _ T) as L.
   pose proof (proj1 (plug_typed _ _ _ _ N) _ _ _ T) as R.
   assert (Z:LogicalTags.future [] w) by (exists w;reflexivity).
   assert (K:FPL ∣ w ∣ [TU TObs] ⊢c Force (var_vl 0):TObs) by (apply T_Force,T_Var;reflexivity).
   specialize (H w (future_id w) TObs C (Force (var_vl 0))
     (conj (conj T K) (conj (typed_future _ _ _ _ _ Z L) (typed_future _ _ _ _ _ Z R))) o).
   pose proof (fun p=>head_prefix w (test (Force (var_vl 0)) p) w p
     (St_step _ _ _ _ _ _ (S_Force w p) (St_refl w p)) o) as E.
   rewrite !E in H. rewrite (typed_garbage [] w _ _ L o),(typed_garbage [] w _ _ R o);exact H.
 - intros E;apply (equal_grows _ _ _ _ [] w);[exists w;reflexivity|].
   apply (empty_contextual _ _ _ _ M N),E.
Qed.

Definition left : template [] answer TObs := exist _ once_test (proj1 (probes_typed [])).
Definition right : template [] answer TObs := exist _ twice_test (proj2 (probes_typed [])).
Definition pair := Equalizers.diagonal [] answer TObs left right.
Lemma left_code m : proj1_sig (call left m)=once (proj1_sig m).
Proof. exact (proj1 (probes (proj1_sig m))). Qed.
Lemma right_code m : proj1_sig (call right m)=twice (proj1_sig m).
Proof. exact (proj2 (probes (proj1_sig m))). Qed.
Lemma same_predicate w x y :
 Unary.diagonal w (proj1_sig x) (proj1_sig y) <-> pair x y.
Proof.
 unfold Unary.diagonal,unary,pair,Equalizers.diagonal,equalizer.
 change (equal_at [] TObs (once (proj1_sig x)) (twice (proj1_sig x)) w /\
     equal_at [] answer (proj1_sig x) (proj1_sig y) w <->
     ctx_equiv FPL [] (proj1_sig (call left x)) (proj1_sig (call right x)) TObs /\
     ctx_equiv FPL [] (proj1_sig x) (proj1_sig y) answer).
 rewrite <- (left_code x),<- (right_code x).
 rewrite (ordinary_at_any_heap _ _ _ _ _ (proj2_sig (call left x)) (proj2_sig (call right x))).
 rewrite (ordinary_at_any_heap _ _ _ _ _ (proj2_sig x) (proj2_sig y));reflexivity.
Qed.
Lemma diag_admissible : adm pair.
Proof.
 apply (proj2 (equalizer_admissible [] answer TObs left right)).
 change (ctx_equiv FPL [] (proj1_sig (call left (bottom [] answer))) (proj1_sig (call right (bottom [] answer))) TObs).
 rewrite left_code,right_code. destruct loop_probe_typed as [L R].
 apply (contextual_observations_exact _ _ _ _ L R),audit_relation_bottom.
Qed.
Lemma call_proper {G B C} (k:template G B C) x y : @same (observations G B) x y ->
 @same (observations G C) (call k x) (call k y).
Proof.
 intro E;eapply ctx_equiv_trans;[apply ctx_equiv_sym,as_context_same|].
 eapply ctx_equiv_trans;[eapply ctx_equiv_cong;[exact E|apply as_context_typed]|apply as_context_same].
Qed.
Lemma typed_predicate w : computation_relation [] answer [] answer (Unary.diagonal w).
Proof.
 constructor.
 - intros x x' y y' X Y;unfold on_programs;rewrite !same_predicate.
   assert (E:equalizer [] answer TObs left right x <-> equalizer [] answer TObs left right x').
   { split;intro H;[exact (trans (sym (call_proper left _ _ X)) (trans H (call_proper right _ _ X)))|
      exact (trans (call_proper left _ _ X) (trans H (sym (call_proper right _ _ X))))]. }
   assert (F:@same (observations [] answer) x y <-> @same (observations [] answer) x' y').
   { split;intro H;[exact (trans (sym X) (trans H Y))|exact (trans X (trans H (sym Y)))]. }
   unfold pair,Equalizers.diagonal;tauto.
 - change (Unary.diagonal w (proj1_sig (err [] answer)) (proj1_sig (err [] answer))).
   apply same_predicate;split;[|apply reflex].
   change (ctx_equiv FPL [] (proj1_sig (call left (err [] answer))) (proj1_sig (call right (err [] answer))) TObs).
   eapply ctx_equiv_trans with (N:=Err);[|apply ctx_equiv_sym];
     apply pure_equal;try exact (proj2_sig (call left (err [] answer)));try exact (proj2_sig (call right (err [] answer)));
     try solve [apply T_Err;exact I].
   all: cbn;repeat first [econstructor;[intro;apply S_App,S_AppC,S_Force|]
                         |econstructor;[intro;apply S_App,S_ErrAppC|]
                         |econstructor;[intro;apply S_ErrApp|]|constructor].
 - apply (proj2 (AdmissibilityPredicate.extensional _ _ _ _ _ _ (same_predicate w))),diag_admissible.
Qed.
Theorem admissibility_does_not_imply_church :
 (forall w,computation_relation [] answer [] answer (Unary.diagonal w)) /\
 ~native_church_instance (fun R=>R=Unary.diagonal).
Proof. split;[apply typed_predicate|apply native_unary_equation_refutes_church]. Qed.
Print Assumptions admissibility_does_not_imply_church.
