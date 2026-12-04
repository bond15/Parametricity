(* Does truth-level fresh descent plus ordinary fixpoint admissibility
   suffice for identity extension? Observe one execution at the left and
   two at the right. Double negation of each individual observation lets
   the answer be given constructively, even for divergent programs. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Operational Require Import Approximants FreshStacks.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Observation.
From Revive.FreshParam.Codexv2.Research.Obstructions Require Import LogicalTags.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import ChurchTest.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import Definable HeapAnswers.
Import ListNotations.

Definition nn (P:Prop) := (P->False)->False.
Lemma nn_unit P : P -> nn P.
Proof. firstorder. Qed.
Lemma nn_map (P Q:Prop) : (P->Q) -> nn P -> nn Q.
Proof. firstorder. Qed.
Lemma nn_iff (P Q:Prop) : (P<->Q) -> (nn P<->nn Q).
Proof. firstorder. Qed.
#[local] Instance nn_mono : Morphisms.Proper (Morphisms.respectful iff iff) nn. Proof. intros p q;apply nn_iff. Qed.
Definition probe_family : computation_family := fun s m n =>
 forall o,nn (reached s (once m) o) <-> nn (reached s (twice n) o).
Lemma nonlinear_includes s m n : nonlinear_family s m n -> probe_family s m n.
Proof. intros H o;apply nn_iff,H. Qed.
Lemma negative s m n : nn (probe_family s m n) -> probe_family s m n.
Proof. unfold nn,probe_family;firstorder. Qed.
Lemma probe_limits s : chain_closed s (probe_family s).
Proof.
 intros xs ys x y L R E o. rewrite (L _ once_compatible o),(R _ twice_compatible o).
 split;intros T K;apply T;intros [i I].
 - apply (proj1 (E i o) (nn_unit _ I));intros J;apply K;exists i;exact J.
 - apply (proj2 (E i o) (nn_unit _ I));intros J;apply K;exists i;exact J.
Qed.

Definition once_test := bind token TObs (Force (var_vl 0)) (check_same (var_vl 0) (var_vl 0)).
Definition twice_test := bind token TObs (Force (var_vl 0))
 (bind token TObs (Force (var_vl 1)) (check_same (var_vl 1) (var_vl 0))).
Lemma probes_typed s :
 FPL ∣ s ∣ [TU answer] ⊢c once_test:TObs /\ FPL ∣ s ∣ [TU answer] ⊢c twice_test:TObs.
Proof.
 split;unfold once_test,twice_test,check_same,answer;repeat first
 [reflexivity|exact I|apply T_Bind|apply T_Force|eapply (T_RecOSum _ _ _ _ _ _ _ TBool)
 |eapply (T_Inj _ _ _ _ _ TBool)|apply T_Var;reflexivity|apply T_Halt|apply T_True|apply T_False].
Qed.
Lemma probes m : test once_test m=once m /\ test twice_test m=twice m.
Proof.
 split;unfold test,vsubst1,once_test,twice_test,once,twice,check_same,bind;asimpl;reflexivity.
Qed.
Lemma probe_eq s m n : FPL ∣ s ∣ [] ⊢c m:answer -> FPL ∣ s ∣ [] ⊢c n:answer ->
 equal_at [] answer m n s -> forall k,
 FPL ∣ s ∣ [TU answer] ⊢c k:TObs -> forall o,reached s (test k m) o <-> reached s (test k n) o.
Proof.
 intros M N E k K o. apply (E s (future_id s) answer CHole k).
 split;[split;[constructor|exact K]|split;assumption].
Qed.
Lemma probe_respects s m m' n n' :
 FPL ∣ s ∣ [] ⊢c m:answer -> FPL ∣ s ∣ [] ⊢c m':answer ->
 FPL ∣ s ∣ [] ⊢c n:answer -> FPL ∣ s ∣ [] ⊢c n':answer ->
 equal_at [] answer m m' s -> equal_at [] answer n n' s ->
 (probe_family s m n <-> probe_family s m' n').
Proof.
 intros M M' N N' X Y. pose proof (probe_eq _ _ _ M M' X _ (proj1 (probes_typed s))) as L.
 pose proof (probe_eq _ _ _ N N' Y _ (proj2 (probes_typed s))) as R.
 rewrite (proj1 (probes m)),(proj1 (probes m')) in L.
 rewrite (proj2 (probes n)),(proj2 (probes n')) in R.
 split;intros T o;[rewrite <-(L o),<-(R o)|rewrite (L o),(R o)];apply T.
Qed.
Lemma future_probe s t m n : LogicalTags.future s t ->
 FPL ∣ s ∣ [] ⊢c m:answer -> FPL ∣ s ∣ [] ⊢c n:answer ->
 (probe_family s m n <-> probe_family t m n).
Proof.
 intros [tail ->] M N.
 pose proof (closed_test s answer once_test m (proj1 (probes_typed s)) M) as L.
 pose proof (closed_test s answer twice_test n (proj2 (probes_typed s)) N) as R.
 rewrite (proj1 (probes m)) in L;rewrite (proj2 (probes n)) in R.
 split;intros T o;[rewrite <-(typed_garbage _ tail _ _ L o),<-(typed_garbage _ tail _ _ R o)|
 rewrite (typed_garbage _ tail _ _ L o),(typed_garbage _ tail _ _ R o)];apply T.
Qed.
Lemma false_answer s : ~equal_at [] TObs (Halt VTru) (Halt VFls) s.
Proof.
 intro E. set (k:=Force (var_vl 0)).
 assert (K:FPL ∣ s ∣ [TU TObs] ⊢c k:TObs) by (apply T_Force,T_Var;reflexivity).
 assert (T:test_at [] TObs (Halt VTru) (Halt VFls) s TObs CHole k) by
 (split;[split;[constructor|exact K]|split;repeat constructor]).
 specialize (E s (future_id s) TObs CHole k T (boolean true)).
 change (reached s (Force (VThunk (Halt VTru))) (boolean true) <->
         reached s (Force (VThunk (Halt VFls))) (boolean true)) in E.
 rewrite (head_prefix _ _ _ _ (St_step _ _ _ _ _ _ (S_Force s (Halt VTru)) (St_refl _ _))),
         (head_prefix _ _ _ _ (St_step _ _ _ _ _ _ (S_Force s (Halt VFls)) (St_refl _ _))) in E.
 assert (Y:reached s (Halt VTru) (boolean true)) by (exists s;constructor).
 destruct (proj1 E Y) as [u U];inversion U;subst. match goal with H:step _ (Halt _) _ _ |- _=>inversion H end.
Qed.
Definition modally_closed (R:computation_family) := forall s m n,
 FPL ∣ s ∣ [] ⊢c m:answer -> FPL ∣ s ∣ [] ⊢c n:answer ->
 modal (fun t=>R t m n) s -> R s m n.
Theorem probe_stable : modally_closed probe_family.
Proof.
 intros s m n M N J. apply negative;intro NQ;apply (false_answer s).
 apply (J s (future_id s) [] TObs (Halt VTru) (Halt VFls)).
 intros t T Q;exfalso;apply NQ,(proj2 (future_probe s t m n T M N)),Q.
Qed.
Lemma generator_fails : ~probe_family [] native_call native_call.
Proof.
 intro H. assert (L : halts (once native_call) VTru) by
   (eexists;unfold native_call,callback,invoke,wrapped_name,once,bind;run).
 assert (R : halts (twice native_call) VFls) by
   (eexists;unfold native_call,callback,invoke,wrapped_name,twice,bind;run).
 apply (proj1 (H (boolean true)) (nn_unit _ L));intro X.
 discriminate (halts_det _ _ _ X R).
Qed.
Definition modal_computation_relation (R:computation_family) :=
 (forall s,R s Err Err) /\ (forall s,chain_closed s (R s)) /\ modally_closed R /\
 (forall s t m n,LogicalTags.future s t ->
   FPL ∣ s ∣ [] ⊢c m:answer -> FPL ∣ s ∣ [] ⊢c n:answer ->
   (R s m n <-> R t m n)) /\
 (forall s m m' n n',FPL ∣ s ∣ [] ⊢c m:answer -> FPL ∣ s ∣ [] ⊢c m':answer ->
   FPL ∣ s ∣ [] ⊢c n:answer -> FPL ∣ s ∣ [] ⊢c n':answer ->
   equal_at [] answer m m' s -> equal_at [] answer n n' s -> (R s m n <-> R s m' n')).
Theorem stable_admissibility_does_not_imply_church :
 ~native_church_instance modal_computation_relation.
Proof.
 intro E;apply generator_fails,E.
 - split;[intro;apply nonlinear_includes,nonlinear_pointed|].
   split;[apply probe_limits|]. split;[apply probe_stable|]. split;[apply future_probe|apply probe_respects].
 - intros;apply nonlinear_includes,callback_agrees;assumption.
Qed.
Print Assumptions stable_admissibility_does_not_imply_church.
