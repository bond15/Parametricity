(* Observational lifting of a native proof theory to values. Substituting a
   certified value into a typed client produces a proof in that theory.
   The test on the right below is a native derivation, never an assumption
   about contextual equivalence. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules CtxEquiv Derived Translate.
From Revive.FreshParam.Codex.Bridge Require Import WrapperSubst Stacks TTBoundary NativeAlgebra.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Congruence Values Environments LocalRules Universal.
From Revive.FreshParam.Codexv2.Research.Boundary Require Linking KernelSubstitution Fusion ValueSubstitution.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import TypedDisplay Reindex TypeInstances.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require StableValues Native Language Marked Equality DisplayedValues FreshFormulas Presentation.
From Revive.FreshParam.Codexv2.Research.Consequence Require Nominal Linked Realization.
Import ListNotations.

Lemma rule Γ B m n : Kernel.equation Γ B m n -> Nominal.equation Γ B m n.
Proof. intro E;apply Nominal.installed,Linked.native,E. Qed.
Lemma typed Γ B m n : Nominal.equation Γ B m n -> Γ ⊢Fc m:B /\ Γ ⊢Fc n:B.
Proof. intro E;destruct (Nominal.sound _ _ _ _ E) as [M [N _]];auto. Qed.

Record tests Γ A v w : Prop := {
 left_typed:Γ ⊢Fv v:A; right_typed:Γ ⊢Fv w:A;
 continuation : forall B k, A::Γ ⊢Fc k:B -> Nominal.equation Γ B (vsubst1 k v) (vsubst1 k w)
}.
Definition equal : value_relation := fun Γ A v w=>forall a b σ Δ,
 StableValues.substitution Γ Δ a b σ ->
 tests Δ (subst_vty a b A) (subst_vl a b σ v) (subst_vl a b σ w).
Lemma at_identity Γ A v w : equal Γ A v w -> tests Γ A v w.
Proof.
 intro E;pose proof (E _ _ _ _ (StableValues.identity Γ)) as R;rewrite instId'_vty in R;now rewrite !instId'_vl in R.
Qed.
Lemma include_kernel Γ A v w : vequation Γ A v w -> equal Γ A v w.
Proof.
 intros E a b σ Δ T.
 pose proof (KernelSubstitution.value_substitution Γ A v w E (Close a b σ) Δ T) as V.
 destruct (veq_typed _ _ _ _ V) as [L R];constructor;[exact L|exact R|].
 intros B k K;apply rule;exact (LocalRules.use_value _ _ _ _ _ _ V K).
Qed.
Lemma act Γ Δ A v w a b σ : equal Γ A v w -> StableValues.substitution Γ Δ a b σ ->
 equal Δ (subst_vty a b A) (subst_vl a b σ v) (subst_vl a b σ w).
Proof.
 intros E T c d τ J F;rewrite substSubst_vty;rewrite !substSubst_vl;eapply E,StableValues.compose;eassumption.
Qed.
Theorem reindex : renames equal.
Proof. intros G A v w E a b f K R;rewrite rinstInst'_vty;rewrite !rinstInst'_vl;eapply act;[exact E|apply StableValues.renaming_sub,R]. Qed.
Theorem retype : retypes equal.
Proof. intros G A v w E a b;rewrite !(proj1 sv_sc);eapply act;[exact E|apply types_ok]. Qed.
Lemma reflexive : reflexive_values equal.
Proof. intros G A v T;apply include_kernel,value_refl,T. Qed.
Theorem source : source_operands equal.
Proof. intros G A v T;apply include_kernel,Native.source,T. Qed.

Lemma application Δ A B f v w : Δ ⊢Fc f:TArr A B -> tests Δ A v w ->
 Nominal.equation Δ B (App f v) (App f w).
Proof.
 intros F [V W K]. pose proof (K B (App (ren_cm id id unscoped.shift f) (var_vl 0))
         ltac:(eapply T_App;[apply typed_cwk,F|apply T_Var;reflexivity])) as E.
 change (Nominal.equation Δ B (App (vsubst1 (ren_cm id id unscoped.shift f) v) v)
                                (App (vsubst1 (ren_cm id id unscoped.shift f) w) w)) in E.
 now rewrite !fill_weaken_comp in E.
Qed.
Definition arguments Γ Δ σ τ := forall i A,nth_error Γ i=Some A -> tests Δ A (σ i) (τ i).
Lemma left_env Γ Δ σ τ : arguments Γ Δ σ τ -> envtype Γ Δ σ.
Proof. intros R i A E;exact (left_typed _ _ _ _ (R _ _ E)). Qed.
Lemma right_env Γ Δ σ τ : arguments Γ Δ σ τ -> envtype Γ Δ τ.
Proof. intros R i A E;exact (right_typed _ _ _ _ (R _ _ E)). Qed.
Theorem environment Γ : forall B m, Γ ⊢Fc m:B -> forall Δ σ τ, arguments Γ Δ σ τ ->
 Nominal.equation Δ B (instance σ m) (instance τ m).
Proof.
 induction Γ as [|A Γ IH];intros B m M Δ σ τ E.
 - rewrite !(env_empty _ _ _ M).
   apply rule,reflexivity_rule;rewrite <-(env_empty σ _ _ M);apply (type_instance [] _ _ _ _ (left_env _ _ _ _ E) M).
 - pose proof (left_env _ _ _ _ E) as L;pose proof (right_env _ _ _ _ E) as R.
   eapply Nominal.transitive;[apply Nominal.symmetric,rule;exact (Linking.beta_environment _ _ _ _ _ _ L M)|].
   eapply Nominal.transitive;[|apply rule;exact (Linking.beta_environment _ _ _ _ _ _ R M)].
   assert (T:arguments Γ Δ (fun i=>σ (S i)) (fun i=>τ (S i))) by (intros i X H;exact (E (S i) X H)).
   assert (F:Γ ⊢Fc Lam A m:TArr A B) by (apply T_Lam;[exact I|exact M]).
   eapply Nominal.transitive.
   + eapply (Nominal.congruent _ _ _ _ (CAppL CHole (σ 0)));[exact (IH _ _ F _ _ _ T)|].
     eapply CT_AppL;[constructor|exact (L 0 A eq_refl)].
   + eapply application;[apply (type_instance Γ _ _ _ _ (right_env _ _ _ _ T) F)|exact (E 0 A eq_refl)].
Qed.

Lemma return_test Γ A v B k : Γ ⊢Fv v:A -> A::Γ ⊢Fc k:B ->
 Kernel.equation Γ B (bind A B (ret A v) k) (vsubst1 k v).
Proof.
 intros V K;apply Fusion.evaluate;[apply T_Bind;[exact I|exact I|apply T_Ret;[exact I|exact V]|exact K]|].
 unfold bind,ret.
 eapply PS_cons;[intro;apply S_App,S_BetaC|].
 eapply PS_cons;[intro;apply S_Beta|].
 eapply PS_cons;[intro;apply S_App,S_Force|].
 eapply PS_cons;[intro;apply S_Beta|].
 match goal with |- pure_steps ?x ?y => replace x with y;[constructor|] end.
 unfold tsubstC,vsubst1;cbn [subst_cm subst_vl].
 fold subst_vl. f_equal. f_equal. fold subst_vl.
 symmetry;rewrite substSubst_vl renSubst_vl;apply idSubst_vl;reflexivity.
Qed.

Lemma continuations Γ A v w : Γ ⊢Fv v:A -> Γ ⊢Fv w:A ->
 Nominal.equation Γ (FTy A) (ret A v) (ret A w) -> tests Γ A v w.
Proof.
 intros V W D;constructor;[exact V|exact W|]. intros B k K.
 eapply Nominal.transitive;[apply Nominal.symmetric,rule;exact (return_test Γ A v B k V K)|].
 eapply Nominal.transitive;[|apply rule;exact (return_test Γ A w B k W K)].
 eapply (Nominal.congruent _ _ _ _ (CAppL (CTAppC CHole B) (VThunk (Lam A k))));[exact D|].
 eapply CT_AppL with (A:=TU (TArr A B));[rewrite <-(FTy_inst A B);apply CT_TAppC;[exact I|constructor]|].
 apply T_Thunk,T_Lam;[exact I|exact K].
Qed.
Lemma related_values_test Γ v A : Γ ⊢Fv v:A -> forall Δ σ τ, arguments Γ Δ σ τ ->
 tests Δ A (ValueSubstitution.put σ v) (ValueSubstitution.put τ v).
Proof.
 intros V Δ σ τ R;eapply continuations.
 - eapply ValueSubstitution.typed_put;[exact (left_env _ _ _ _ R)|exact V].
 - eapply ValueSubstitution.typed_put;[exact (right_env _ _ _ _ R)|exact V].
 - pose proof (environment Γ _ _ (T_Ret FPL [] Γ A v I V) Δ σ τ R) as E.
   unfold instance,Environments.environment,comp in E;cbn [tv WrapperSubst.tc WrapperSubst.val] in E.
   rewrite !ret_sub !instId'_vty in E;exact E.
Qed.
Lemma trans Γ A x y z : tests Γ A x y -> tests Γ A y z -> tests Γ A x z.
Proof.
 intros [X _ E] [_ Z F];constructor;[exact X|exact Z|]. intros B k K;eapply Nominal.transitive;[exact (E _ _ K)|exact (F _ _ K)].
Qed.
Theorem substitutes_equal : substitutes equal.
Proof.
 intros G A v w E K s t R a b τ L T.
 rewrite !StableValues.two_steps.
 set (U:=tyG a b G);set (sw:=subst_vl a b var_vl w);
 set (ls:=fun i=>subst_vl a b τ (s i));set (rs:=fun i=>subst_vl a b τ (t i)).
 assert (P:arguments U L ls rs).
 { intros i V H;unfold U,tyG in H;rewrite nth_error_map in H;
   destruct (nth_error G i) as [X|] eqn:Q;[injection H as <-|discriminate].
   exact (R i X Q a b τ L T). }
 eapply trans with (y:=ValueSubstitution.put ls sw).
 - pose proof (act _ _ _ _ _ _ _ _ E (StableValues.typed_variables a b G)) as D.
   pose proof (D var_vty var_cty ls L ltac:(intros i V H;rewrite instId'_vty;exact (left_env _ _ _ _ P i V H))) as F.
   rewrite instId'_vty in F;exact F.
 - apply (related_values_test U sw);[exact (right_typed _ _ _ _ (E a b var_vl U (StableValues.typed_variables a b G)))|exact P].
Qed.
Print Assumptions substitutes_equal.

Definition assertion Γ Δ := TypedDisplay.assertion equal AbstractAlgebra.schematic Γ Δ.
Definition stable Γ B m n := forall a b σ Δ, StableValues.substitution Γ Δ a b σ ->
 Nominal.equation Δ (subst_cty a b B) (subst_cm a b σ m) (subst_cm a b σ n).
Lemma native_rule Γ B m n : Kernel.equation Γ B m n -> stable Γ B m n.
Proof. intros E a b σ Δ T;apply rule;exact (KernelSubstitution.computation_substitution _ _ _ _ E (Close a b σ) Δ T). Qed.
Lemma type_stable Γ B m n : stable Γ B m n -> Γ ⊢Fc m:B /\ Γ ⊢Fc n:B.
Proof.
 intro E;pose proof (typed _ _ _ _ (E _ _ _ _ (StableValues.identity Γ))) as T.
 rewrite instId'_cty !instId'_cm in T;exact T.
Qed.
Lemma thunks Γ B m n : stable Γ B m n -> equal Γ (TU B) (VThunk m) (VThunk n).
Proof.
 intros E a b σ Δ T;specialize (E _ _ _ _ T). destruct (typed _ _ _ _ E) as [M N].
 constructor;[constructor;exact M|constructor;exact N|].
 cbn [subst_vty subst_vl];intros C k K. set (A:=TU (subst_cty a b B)).
 assert (Kl:Δ ⊢Fc Lam A k:TArr A C) by (apply T_Lam;[exact I|exact K]).
 eapply Nominal.transitive;[apply Nominal.symmetric,rule,Fusion.evaluate;[eapply T_App;[exact Kl|apply T_Thunk,M]|eapply PS_cons;[intro;apply S_Beta|constructor]]|].
 eapply Nominal.transitive;[|apply rule,Fusion.evaluate;[eapply T_App;[exact Kl|apply T_Thunk,N]|eapply PS_cons;[intro;apply S_Beta|constructor]]].
 eapply (Nominal.congruent _ _ _ _ (CAppR (Lam A k) (VCThunk CHole)));[exact E|].
 eapply CT_AppR;[exact Kl|constructor;constructor].
Qed.

Theorem native_equality Γ Δ A v w : equal Γ A v w -> exists p:assertion Γ Δ,
 TypedDisplay.display p=PEq A v w /\ TypedDisplay.sequent [] p.
Proof.
 intro E;pose proof (right_typed _ _ _ _ (at_identity _ _ _ _ E)) as W.
 destruct (Marked.all_values id AbstractAlgebra.schematic Γ A w (fun _ _ _ T=>T)
  AbstractAlgebra.basic_pl W) as [u U].
 set (x:= {|term:=v;operational:=u;value_proof:=ltac:(rewrite U;exact E)|} : operand equal AbstractAlgebra.schematic Γ A).
 set (y:= {|term:=w;operational:=u;value_proof:=ltac:(rewrite U;exact (reflexive Γ A w W))|} : operand equal AbstractAlgebra.schematic Γ A).
 exists (@Equality.equality equal AbstractAlgebra.schematic Γ Δ A x y);split;[reflexivity|].
 apply D_Refl,Marked.value_typing.
Qed.
Theorem native_computation Γ Δ B m n : stable Γ B m n -> exists p:assertion Γ Δ,
 TypedDisplay.display p=PEqC B m n /\ TypedDisplay.sequent [] p.
Proof. intro E;apply native_equality,thunks,E. Qed.

Lemma force_tests Γ B m v : equal Γ (TU B) (VThunk m) v ->
 Nominal.equation Γ B m (Force v).
Proof.
 intro E;destruct (at_identity _ _ _ _ E) as [M V H].
 eapply Nominal.transitive;[apply Nominal.symmetric,rule,Fusion.evaluate;[apply T_Force,M|apply pure_force]|].
 exact (H B (Force (var_vl 0)) ltac:(apply T_Force,T_Var;reflexivity)).
Qed.
Theorem sound Γ B m n (p:assertion Γ []) :
 TypedDisplay.display p=PEqC B m n -> TypedDisplay.sequent [] p -> ctx_equiv FPL Γ m n B.
Proof.
 intros Surface D;pose proof (TypedDisplay.exhibits p) as F;rewrite Surface in F.
 pose proof (Marked.forget id Γ [] [] (TypedDisplay.interpretation p) D) as H.
 unfold FreshFormulas.normalized_proves in H;rewrite Presentation.leaves_identity in H.
 inversion F;subst.
 match goal with
 | A:equal _ _ (VThunk m) ?x, Z:equal _ _ (VThunk n) ?y |- _=>
   pose proof (force_tests _ _ _ _ A) as L;pose proof (force_tests _ _ _ _ Z) as R;
   eapply ctx_equiv_trans;[exact (Nominal.sound _ _ _ _ L)|];
   eapply ctx_equiv_trans;[|apply ctx_equiv_sym;exact (Nominal.sound _ _ _ _ R)];
   apply Linked.sound_formula_equation;[exact (proj2 (typed _ _ _ _ L))|exact (proj2 (typed _ _ _ _ R))|apply Realization.force_uniform]
 end.
 cbn [Marked.surfaces map] in H;congruence.
Qed.
Theorem proof_translation Γ Δ H p PG PD TH Tp : Γ ⨾ Δ ⨾ H ⊩ p ->
 TypedDisplay.sequent (TypedDisplay.origins source Γ Δ H PG PD TH)
                      (TypedDisplay.origin source Γ Δ p LProp PG PD Tp eq_refl).
Proof. apply TypedDisplay.translate. Qed.
Theorem leibniz {e Γ Δ A} H (p:TypedDisplay.assertion equal e (A::Γ) Δ) (x y:operand equal e Γ A) :
 TypedDisplay.sequent H (Equality.equality x y) ->
 TypedDisplay.sequent H (DisplayedValues.instance reflexive reindex substitutes_equal p x) ->
 TypedDisplay.sequent H (DisplayedValues.instance reflexive reindex substitutes_equal p y).
Proof. apply Equality.substitution. Qed.
Print Assumptions sound.
Print Assumptions proof_translation.
Print Assumptions leibniz.
