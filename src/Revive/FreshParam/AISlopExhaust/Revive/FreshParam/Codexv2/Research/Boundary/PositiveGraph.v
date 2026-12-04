(* A native formula for the graph of a positive import.  Returning a value
   makes the CPS adapter observable at a computation type. Both projections
   of this relation cover their respective value sorts. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate PLRules Derived CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Adapters WrapperSubst Stacks
 AdapterSubstitution ContextPath NativeAlgebra.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Congruence Patterns
 Values Fusion Retraction Environments Positive Linking NativePatterns.
Import ListNotations.
Open Scope prop_scope.
Definition return_map s d A v := adaptV s d A v (ret (viewV d A) (var_vl 0)).
Definition graph A x y := PEqC (FTy A) (return_map true false A x) (ret A y).
Lemma return_typed s d Γ A v : plV A=true -> Γ ⊢Fv v:viewV s A -> Γ ⊢Fc return_map s d A v:FTy (viewV d A).
Proof. intros P V;eapply (proj1 adapters_typed);[exact P|exact V|apply T_Ret;[exact I|constructor;reflexivity]]. Qed.
Lemma graph_formed Γ Δ A x y : plV A=true -> Γ ⊢Fv x:trV A -> Γ ⊢Fv y:A -> Γ ⨾ Δ ⊢ₗF graph A x y:LProp.
Proof. intros P X Y;apply FL_Eq;apply T_Thunk;[apply (return_typed true false Γ A x P X)|apply T_Ret;[exact I|exact Y]]. Qed.
Lemma returned_reduction s d A v : shaped A v -> pure_steps (return_map s d A v) (ret (viewV d A) (converted s d A v)).
Proof.
 intro H. pose proof (ready s d A id_close v id_fixed) as R.
 change (value id_close v) with (subst_vl var_vty var_cty var_vl v) in R;rewrite instId'_vl in R.
 specialize (R H (ret (viewV d A) (var_vl 0)));rewrite closed_identity in R.
 change (comp (push id_close (converted s d A v)) (ret (viewV d A) (var_vl 0))) with
 (subst_cm var_vty var_cty (scons (converted s d A v) var_vl) (ret (viewV d A) (var_vl 0))) in R.
 rewrite ret_sub instId'_vty in R;exact R.
Qed.
Lemma same_return Γ A v w : vequation Γ A v w -> equation Γ (FTy A) (ret A v) (ret A w).
Proof.
 intro E;pose proof (environment_equations (A::Γ) (ret A (var_vl 0)) (FTy A)
 ltac:(apply T_Ret;[exact I|constructor;reflexivity]) Γ (scons v var_vl) (scons w var_vl)
 ltac:(intros [|i] T H;cbn in H;[injection H as <-;exact E|apply value_refl,T_Var,H])) as R.
 unfold instance,environment,comp in R;rewrite !ret_sub !instId'_vty in R;exact R.
Qed.
Lemma graph_import Γ Δ Φ A x : plV A=true -> Γ ⊢Fv x:trV A -> shaped A x ->
 entails Γ Δ Φ (graph A x (converted true false A x)).
Proof.
 intros P X S;apply F_Axiom,native_value_eq,value_thunk;apply evaluate;[exact (return_typed true false Γ A x P X)|apply returned_reduction,S].
Qed.
Lemma graph_export Γ Δ Φ A y : plV A=true -> Γ ⊢Fv y:A -> shaped A y ->
 entails Γ Δ Φ (graph A (converted false true A y) y).
Proof.
 intros P Y S;pose proof (converted_typed false true A Γ y P S Y) as X.
 apply F_Axiom,native_value_eq,value_thunk;eapply transitivity_rule.
 - apply evaluate;[exact (return_typed true false Γ A _ P X)|apply returned_reduction,converted_shape,S].
 - apply same_return;eapply value_trans;[apply (proj1 fusion A false true false Γ y P S Y)|apply (proj1 units A Γ y P S Y)].
Qed.
Lemma return_sub s d A v σ : subst_cm var_vty var_cty σ (return_map s d A v) = return_map s d A (subst_vl var_vty var_cty σ v).
Proof.
 unfold return_map. change (comp (environment σ) (adaptV s d A v (ret (viewV d A) (var_vl 0))) = adaptV s d A (subst_vl var_vty var_cty σ v) (ret (viewV d A) (var_vl 0))).
 rewrite (proj1 adapter_sub _ _ _ (environment σ) _ _ id_fixed);f_equal;unfold comp;rewrite ret_sub. cbn [lift_slot environment tv WrapperSubst.tc];rewrite instId'_vty;reflexivity.
Qed.
Lemma graph_sub σ A x y : observe_formula σ (graph A x y) = graph A (subst_vl var_vty var_cty σ x) (subst_vl var_vty var_cty σ y).
Proof. unfold observe_formula,graph,PEqC;cbn [subst_ltm subst_vl];rewrite return_sub ret_sub !instId'_vty;reflexivity. Qed.
Lemma graph_one A x y v : instP_vl (graph A x y) v = graph A (subst_vl var_vty var_cty (scons v var_vl) x) (subst_vl var_vty var_cty (scons v var_vl) y).
Proof. apply graph_sub. Qed.
Lemma graph_no_logic r A x y : ren_ltm id id id r (graph A x y)=graph A x y.
Proof. unfold graph,PEqC;cbn [ren_ltm ren_vl];rewrite !rinstId'_vty !rinstId'_cm;reflexivity. Qed.
Lemma formed_exists_graph Γ Δ A T x y : plV A=true -> T::Γ ⊢Fv x:trV A -> T::Γ ⊢Fv y:A -> Γ ⨾ Δ ⊢ₗF PExV T (graph A x y):LProp.
Proof.
 intros P X Y;apply FL_AllL,FL_Imp;[apply FL_AllV,FL_Imp;[unfold lift_ltm;rewrite graph_no_logic;apply graph_formed;assumption|apply FL_Var;reflexivity]|apply FL_Var;reflexivity].
Qed.
Lemma observe_exists σ A p : observe_formula σ (PExV A p)=PExV A (observe_formula (up_vl_vl σ) p).
Proof.
 unfold observe_formula,PExV,lift_ltm;cbn [subst_ltm];rewrite !instId'_vty;f_equal;f_equal;f_equal;f_equal.
 rewrite renSubst_ltm substRen_ltm;apply ext_ltm;intros [|i];unfold_ups;cbn;unfold funcomp;cbn;asimpl;reflexivity.
Qed.
Definition import_total A := PAllV (trV A) (PExV A (graph A (var_vl 1) (var_vl 0))).
Definition import_onto A := PAllV A (PExV (trV A) (graph A (var_vl 0) (var_vl 1))).
Theorem graph_total A Δ : plV A=true -> entails [] Δ [] (import_total A).
Proof.
 intros P;apply F_AllVI;cbn [map];apply derive_identity_context.
 - apply formed_exists_graph;[exact P|constructor;reflexivity|constructor;reflexivity].
 - intros Γ σ V S;rewrite observe_exists graph_sub. cbn [subst_vl];unfold_ups;cbn.
   set (x:=σ 0);assert (X:Γ ⊢Fv x:trV A) by (apply (V 0 (trV A) eq_refl)).
   assert (Sx:shaped A x) by (apply (proj2 (shaped_view A true x));exact (S 0 (trV A) eq_refl)).
   apply (exists_intro _ _ _ _ _ _ (converted true false A x));[exact (converted_typed true false A Γ x P Sx X)|].
   rewrite graph_one;unfold funcomp;rewrite subst_vl_shift.
   exact (graph_import Γ Δ [] A x P X Sx).
Qed.
Theorem graph_surjective A Δ : plV A=true -> entails [] Δ [] (import_onto A).
Proof.
 intros P;apply F_AllVI;cbn [map];apply derive_identity_context.
 - apply formed_exists_graph;[exact P|constructor;reflexivity|constructor;reflexivity].
 - intros Γ σ V S;rewrite observe_exists graph_sub. cbn [subst_vl];unfold_ups;cbn.
   set (y:=σ 0);assert (Y:Γ ⊢Fv y:A) by (apply (V 0 A eq_refl)).
   assert (Sy:shaped A y) by (apply (S 0 A eq_refl)).
   apply (exists_intro _ _ _ _ _ _ (converted false true A y));[exact (converted_typed false true A Γ y P Sy Y)|].
   rewrite graph_one;unfold funcomp;rewrite subst_vl_shift.
   exact (graph_export Γ Δ [] A y P Y Sy).
Qed.
Print Assumptions graph_total.
Print Assumptions graph_surjective.

Lemma weaken_hypotheses ax Γ Δ Φ p : fderiv ax Γ Δ Φ p -> forall Ψ,incl Φ Ψ -> fderiv ax Γ Δ Ψ p.
Proof.
 induction 1;intros Ψ Inc;try solve [econstructor;eauto using incl_map];try solve [econstructor;auto].
 apply F_ImpI,IHfderiv;apply incl_cons;[left;reflexivity|apply incl_tl,Inc].
Qed.
Lemma graph_witness Γ Δ Φ A y : plV A=true -> Γ ⊢Fv y:A ->
 entails Γ Δ Φ (PExV (trV A) (graph A (var_vl 0) (ren_vl id id unscoped.shift y))).
Proof.
 intros P Y;set (q:=PExV (trV A) (graph A (var_vl 0) (var_vl 1))).
 assert (T:[A] ⨾ Δ ⊢ₗF q:LProp) by (apply formed_exists_graph;[exact P|constructor;reflexivity|constructor;reflexivity]).
 assert (R:forall Ξ σ, envtype [A] Ξ σ -> envshape [A] σ -> entails Ξ Δ [] (observe_formula σ q)).
 { intros Ξ σ V S;unfold q;rewrite observe_exists graph_sub;cbn [subst_vl];unfold_ups;cbn.
   set (a:=σ 0). pose proof (V 0 A eq_refl) as V0;pose proof (S 0 A eq_refl) as S0.
   apply (exists_intro _ _ _ _ _ _ (converted false true A a));[exact (converted_typed false true A Ξ a P S0 V0)|].
   rewrite graph_one;unfold funcomp;rewrite subst_vl_shift;exact (graph_export Ξ Δ [] A a P V0 S0). }
 pose proof (reconstruction _ _ _ T R Γ (fun _=>y) ltac:(intros [|i] D E;cbn in E;[injection E as <-;exact Y|destruct i;discriminate])) as D.
 unfold q in D;rewrite observe_exists graph_sub in D;eapply weaken_hypotheses;[exact D|intros z E;contradiction].
Qed.

(* x is the ordinary witness and z its public presentation. The formula
   under the sequent can depend on all the surrounding free variables. *)
Definition protect_all A p := PAllV (trV A) (PAllV A
 (graph A (var_vl 1) (var_vl 0) ⇒ log_ren (up_ren unscoped.shift) p)).
Lemma log_shifting r σ p : observe_formula σ (log_ren r p)=observe_formula (fun i=>σ(r i)) p.
Proof. unfold observe_formula,log_ren;rewrite renSubst_ltm;apply ext_ltm;intros;reflexivity. Qed.
Lemma log_shift p : lift_vl p=observe_formula (fun i=>var_vl(S i)) p.
Proof. unfold lift_vl,observe_formula;rewrite rinstInst'_ltm;reflexivity. Qed.
Lemma graph_ren r A x y : log_ren r (graph A x y)=graph A (ren_vl id id r x) (ren_vl id id r y).
Proof. unfold log_ren;rewrite rinstInst'_ltm !rinstInst'_vl;apply graph_sub. Qed.
Lemma protect_rename r A p : log_ren r (protect_all A p) = protect_all A (log_ren (up_ren r) p).
Proof.
 unfold protect_all;cbn [log_ren ren_ltm];rewrite !rinstId'_vty.
 change (PAllV (trV A) (PAllV A (log_ren (up_ren (up_ren r)) (graph A (var_vl 1) (var_vl 0)) ⇒
   log_ren (up_ren (up_ren r)) (log_ren (up_ren unscoped.shift) p))) =
 PAllV (trV A) (PAllV A (graph A (var_vl 1) (var_vl 0) ⇒ log_ren (up_ren unscoped.shift) (log_ren (up_ren r) p)))).
 rewrite graph_ren. unfold log_ren;rewrite !renRen_ltm;f_equal;f_equal;f_equal;apply extRen_ltm;intros [|i];reflexivity.
Qed.
Lemma public_all_elim Γ Δ Φ A p x z : entails Γ Δ Φ (protect_all A p) -> Γ ⊢Fv z:trV A -> Γ ⊢Fv x:A ->
 entails Γ Δ Φ (graph A z x) -> entails Γ Δ Φ (instP_vl p x).
Proof.
 intros F Z X G;pose proof (two_arguments _ _ _ _ _ _ _ _ _ F Z X) as E.
 change (entails Γ Δ Φ (observe_formula (scons x (scons z var_vl)) (graph A (var_vl 1) (var_vl 0)) ⇒
    observe_formula (scons x (scons z var_vl)) (log_ren (up_ren unscoped.shift) p))) in E.
 rewrite graph_sub log_shifting in E. unfold instP_vl. eapply F_ImpE;[|exact G].
 replace (subst_ltm var_vty var_cty (scons x var_vl) var_ltm p) with
 (observe_formula (fun i=>scons x (scons z var_vl) (up_ren unscoped.shift i)) p);[exact E|apply ext_ltm;intros [|i];reflexivity].
Qed.
Lemma all_from_private Γ Δ Φ A p : entails Γ Δ Φ ((∀ᵥ A,p) ⇒ protect_all A p).
Proof.
 apply F_ImpI,F_AllVI,F_AllVI,F_ImpI.
 set (Γ':= A::trV A::Γ). set (F:=graph A (var_vl 1) (var_vl 0)::map lift_vl (map lift_vl (PAllV A p::Φ))).
 assert (D:entails Γ' Δ F (PAllV A (log_ren (up_ren (fun i=>S(S i))) p))).
 { apply F_Hyp;right;left;unfold lift_vl,log_ren;cbn [ren_ltm];rewrite !rinstId'_vty renRen_ltm;f_equal;apply extRen_ltm;intros [|i];reflexivity. }
 pose proof (F_AllVE _ _ _ _ _ _ _ D (T_Var FPL [] Γ' 0 A eq_refl)) as H.
 unfold instP_vl,log_ren in *;rewrite renSubst_ltm in H;rewrite rinstInst'_ltm.
 match type of H with fderiv _ _ _ _ ?q => match goal with |- fderiv _ _ _ _ ?z => replace z with q;[exact H|] end end.
 apply ext_ltm;intros [|i];reflexivity.
Qed.
Lemma all_to_private Γ Δ Φ A p : plV A=true -> A::Γ ⨾ Δ ⊢ₗF p:LProp ->
 entails Γ Δ Φ (protect_all A p ⇒ (∀ᵥ A,p)).
Proof.
 intros P T;apply F_ImpI,F_AllVI. set (F:=map lift_vl (protect_all A p::Φ)).
 pose proof (graph_witness (A::Γ) Δ F A (var_vl 0) P ltac:(constructor;reflexivity)) as W.
 eapply exists_elim;[exact W| |exact T].
 set (Γ':=trV A::A::Γ). set (Fs:=graph A (var_vl 0) (var_vl 1)::map lift_vl F).
 assert (D:entails Γ' Δ Fs (protect_all A (log_ren (up_ren (fun i=>S(S i))) p))).
 { apply F_Hyp;right;left. change (lift_vl (lift_vl (protect_all A p)) = protect_all A (log_ren (up_ren (fun i=>S(S i))) p)).
   unfold lift_vl;rewrite renRen_ltm;apply protect_rename. }
 pose proof (public_all_elim Γ' Δ Fs A _ (var_vl 1) (var_vl 0) D ltac:(constructor;reflexivity) ltac:(constructor;reflexivity) ltac:(apply F_Hyp;left;reflexivity)) as H.
 unfold instP_vl,log_ren in H;rewrite renSubst_ltm in H;rewrite log_shift. unfold entails in *.
 match type of H with fderiv _ _ _ _ ?q => match goal with |- fderiv _ _ _ _ ?z => replace z with q;[exact H|] end end.
 apply ext_ltm;intros [|i];reflexivity.
Qed.
Theorem value_quantification Γ Δ Φ A p : plV A=true -> A::Γ ⨾ Δ ⊢ₗF p:LProp ->
 fderiv pair_theory Γ Δ Φ ((∀ᵥ A,p) ⇒ protect_all A p) /\ fderiv pair_theory Γ Δ Φ (protect_all A p ⇒ (∀ᵥ A,p)).
Proof. intros P T;split;apply use_surjective_pair;[apply all_from_private|apply all_to_private;assumption]. Qed.
Print Assumptions value_quantification.
