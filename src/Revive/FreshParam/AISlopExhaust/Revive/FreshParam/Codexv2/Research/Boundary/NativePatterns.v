(* The logical product-left rule. A product pattern is handled through
   ordinary universal elimination and surjective pairing. The two axiom
   schemas are native value equations and value-product induction. *)
From Stdlib Require Import List Lia Arith.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import WrapperSubst.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import
 Kernel Patterns Congruence Values Environments Positive.
Import ListNotations.
Open Scope prop_scope.
Definition observe_formula σ p := subst_ltm var_vty var_cty σ var_ltm p.
Definition under_product p := observe_formula (scons (VPair (var_vl 1) (var_vl 0)) (fun i=>var_vl(S(S i)))) p.
Inductive product_theory : axiom_family :=
| native_value_eq Γ Δ A v w : vequation Γ A v w -> product_theory Γ Δ (PEq A v w)
| binary_product_induction Γ Δ A D p : TProd A D::Γ ⨾ Δ ⊢ₗF p:LProp ->
 product_theory Γ Δ ((∀ᵥ A, ∀ᵥ D, under_product p) ⇒ (∀ᵥ TProd A D, p)).
Definition entails := fderiv product_theory.
Lemma product_eliminate Γ Δ Φ A D p v : TProd A D::Γ ⨾ Δ ⊢ₗF p:LProp ->
 Γ ⊢Fv v:TProd A D -> entails Γ Δ Φ (∀ᵥ A, ∀ᵥ D, under_product p) ->
 entails Γ Δ Φ (instP_vl p v).
Proof. intros Tp Tv H;eapply F_AllVE;[|exact Tv]. eapply F_ImpE;[apply F_Axiom,binary_product_induction,Tp|exact H]. Qed.
Definition log_ren r := ren_ltm id id r id.
Definition shift_values r (Γ Δ:list vty) := forall i A,nth_error Γ i=Some A -> nth_error Δ (r i)=Some A.
Lemma valid_term_values r Γ Δ : shift_values r Γ Δ -> forall i A,nth_error Γ i=Some A -> FPL ∣ [] ∣ Δ ⊢v var_vl(r i):A.
Proof. intros H i A E;constructor;apply H,E. Qed.
Lemma val_subst_typed Γ Δ σ v A : envtype Γ Δ σ -> Γ ⊢Fv v:A -> Δ ⊢Fv subst_vl var_vty var_cty σ v:A.
Proof. apply value_typed_instance. Qed.
Lemma lift_env Γ Δ σ A : envtype Γ Δ σ -> envtype (A::Γ) (A::Δ) (up_vl_vl σ).
Proof. intros W [|i] T Hi;cbn in Hi;[injection Hi as <-;constructor;reflexivity|apply typed_wk,W,Hi]. Qed.
Lemma env_typev Γ Δ σ : envtype Γ Δ σ -> envtype (shiftV Γ) (shiftV Δ) (up_vty_vl σ).
Proof.
 intros W i T Hi;unfold shiftV in Hi;rewrite nth_error_map in Hi;destruct (nth_error Γ i) as [X|] eqn:E;try discriminate;injection Hi as <-;exact (typed_shiftV FPL [] Δ (σ i) X (W i X E)).
Qed.
Lemma env_typec Γ Δ σ : envtype Γ Δ σ -> envtype (shiftC Γ) (shiftC Δ) (up_cty_vl σ).
Proof.
 intros W i T Hi;unfold shiftC in Hi;rewrite nth_error_map in Hi;destruct (nth_error Γ i) as [X|] eqn:E;try discriminate;injection Hi as <-;exact (typed_shiftC FPL [] Δ (σ i) X (W i X E)).
Qed.
Lemma inst_typed_l Γ Δ p T : Γ ⨾ Δ ⊢ₗF p:T -> forall Ξ σ,envtype Γ Ξ σ -> Ξ ⨾ Δ ⊢ₗF observe_formula σ p:T.
Proof.
 induction 1;intros Ξ σ' Venv;cbn [observe_formula subst_ltm];unfold observe_formula in *.
 all:rewrite ?instId'_vty ?instId'_cty ?instId'_lty.
 - apply FL_Var,H.
 - apply FL_LamV. match goal with |- fltyped _ _ ?p _ => replace p with (subst_ltm var_vty var_cty (up_vl_vl σ') var_ltm e);[apply IHfltyped,lift_env,Venv|] end.
   apply ext_ltm;intros i;unfold_ups;cbn;reflexivity.
 - eapply FL_AppV;[apply IHfltyped,Venv|eapply val_subst_typed;eassumption].
 - apply FL_LamL. match goal with |- fltyped _ _ ?p _ => replace p with (subst_ltm var_vty var_cty σ' var_ltm e);[apply IHfltyped,Venv|] end.
   apply ext_ltm;intros [|i];unfold_ups;cbn;asimpl;reflexivity.
 - eapply FL_AppL;[apply IHfltyped1,Venv|apply IHfltyped2,Venv].
 - apply FL_Eq;eapply val_subst_typed;eassumption.
 - apply FL_Imp;[apply IHfltyped1,Venv|apply IHfltyped2,Venv].
 - apply FL_AllV. match goal with |- fltyped _ _ ?p _ => replace p with (subst_ltm var_vty var_cty (up_vl_vl σ') var_ltm φ);[apply IHfltyped,lift_env,Venv|] end.
   apply ext_ltm;intros i;unfold_ups;cbn;reflexivity.
 - apply FL_AllL. match goal with |- fltyped _ _ ?p _ => replace p with (subst_ltm var_vty var_cty σ' var_ltm φ);[apply IHfltyped,Venv|] end.
   apply ext_ltm;intros [|i];unfold_ups;cbn;asimpl;reflexivity.
 - apply FL_AllTV. match goal with |- fltyped _ _ ?p _ => replace p with (subst_ltm var_vty var_cty (up_vty_vl σ') var_ltm φ);[apply IHfltyped,env_typev,Venv|] end.
   apply ext_ltm;intros [|i];unfold_ups;cbn;reflexivity.
 - apply FL_AllTC. match goal with |- fltyped _ _ ?p _ => replace p with (subst_ltm var_vty var_cty (up_cty_vl σ') var_ltm φ);[apply IHfltyped,env_typec,Venv|] end.
   apply ext_ltm;intros [|i];unfold_ups;cbn;reflexivity.
 - eapply FL_Adm,IHfltyped,Venv.
Qed.

Definition expand_pair := scons (VPair (var_vl 1) (var_vl 0)) (fun i=>var_vl(S(S i))).
Lemma observe_comp g h p : observe_formula h (observe_formula g p) =
 observe_formula (fun i=>subst_vl var_vty var_cty h (g i)) p.
Proof. unfold observe_formula;rewrite substSubst_ltm;apply ext_ltm;reflexivity. Qed.
Lemma observe_exposed σ p : observe_formula σ (under_product p) =
 observe_formula (scons (VPair (σ 1) (σ 0)) (fun i=>σ(S(S i)))) p.
Proof. unfold under_product;rewrite observe_comp;apply ext_ltm;intros [|i];reflexivity. Qed.
Lemma observe_all σ A p : observe_formula σ (PAllV A p) = PAllV A (observe_formula (up_vl_vl σ) p).
Proof. unfold observe_formula;cbn [subst_ltm];rewrite instId'_vty;f_equal;apply ext_ltm;intros i;unfold_ups;cbn;reflexivity. Qed.
Lemma observe_specialize σ p x : instP_vl (observe_formula (up_vl_vl σ) p) x = observe_formula (scons x σ) p.
Proof. change (observe_formula (scons x var_vl) (observe_formula (up_vl_vl σ) p)=observe_formula (scons x σ) p);rewrite observe_comp;apply ext_ltm;intros [|i];unfold_ups;cbn;try reflexivity;apply subst_vl_shift. Qed.
Lemma observe_open_pair σ p : under_product (observe_formula (up_vl_vl σ) p) =
 observe_formula (up_vl_vl (up_vl_vl σ)) (under_product p).
Proof.
 change (observe_formula expand_pair (observe_formula (up_vl_vl σ) p)=observe_formula (up_vl_vl (up_vl_vl σ)) (under_product p)).
 rewrite observe_comp observe_exposed;apply ext_ltm;intros [|i];unfold_ups;cbn;try reflexivity.
 rewrite renSubst_vl !renRen_vl rinstInst'_vl;apply ext_vl;intros;reflexivity.
Qed.
Lemma typed_expansion A D Γ : envtype (TProd A D::Γ) (D::A::Γ) expand_pair.
Proof. intros [|i] T E;cbn in E;[injection E as <-;repeat constructor;reflexivity|constructor;exact E]. Qed.
Fixpoint nodes A := match A with TProd X Y=>S(nodes X+nodes Y) | _=>1 end.
Definition work Γ := fold_right (fun A n=>nodes A+n) 0 Γ.
Lemma atomic_or_pair T : (forall v, shaped T v) \/ exists A D,T=TProd A D.
Proof. destruct T;try solve [left;intros;exact I]. right;do 2 eexists;reflexivity. Qed.
Lemma nodes_positive T : 0<nodes T.
Proof. destruct T;cbn [nodes];lia. Qed.
Lemma reconstruction Γ : forall Δ p, Γ ⨾ Δ ⊢ₗF p:LProp ->
 (forall Ξ σ, envtype Γ Ξ σ -> envshape Γ σ -> entails Ξ Δ [] (observe_formula σ p)) ->
 forall Ξ σ,envtype Γ Ξ σ -> entails Ξ Δ [] (observe_formula σ p).
Proof.
 remember (work Γ) as k eqn:K;revert Γ K;induction k as [k IH] using lt_wf_ind.
 intros [|T Γ] K Δ p Tp H Ξ σ V.
 - apply H;[exact V|intros [|i] C E;discriminate].
 - destruct (atomic_or_pair T) as [Atomic|(A & D & ->)].
   + assert (W:work Γ<k) by (subst k;change (work Γ < nodes T + work Γ);pose proof (nodes_positive T);lia).
     specialize (IH (work Γ) W Γ eq_refl Δ (PAllV T p) (FL_AllV _ _ _ _ Tp)).
     assert (L:forall Υ δ, envtype Γ Υ δ -> envshape Γ δ -> entails Υ Δ [] (observe_formula δ (PAllV T p))).
     { intros Υ δ U R;rewrite observe_all;apply F_AllVI;cbn [map];apply H;[apply lift_env,U|].
       intros [|j] Y E;cbn in E;[injection E as <-;apply Atomic|apply shaped_ren;apply (R j Y E)]. }
     specialize (IH L Ξ (fun j=>σ(S j)) ltac:(intros j Y E;apply (V (S j) Y E)));rewrite observe_all in IH.
     pose proof (F_AllVE _ _ _ _ _ _ _ IH (V 0 T eq_refl)) as R;rewrite observe_specialize in R.
     replace (observe_formula σ p) with (observe_formula (scons (σ 0) (fun j=>σ(S j))) p);[exact R|apply ext_ltm;intros [|j];reflexivity].
   + assert (W:work (D::A::Γ)<k) by (subst k;change (nodes D + (nodes A + work Γ) < S (nodes A + nodes D) + work Γ);lia).
   pose proof (inst_typed_l _ _ _ _ Tp _ _ (typed_expansion A D Γ)) as Tsplit.
   change (D::A::Γ ⨾ Δ ⊢ₗF under_product p:LProp) in Tsplit.
   specialize (IH _ W _ eq_refl _ _ Tsplit).
   assert (Pair:forall Υ δ,envtype (D::A::Γ) Υ δ -> envshape (D::A::Γ) δ -> entails Υ Δ [] (observe_formula δ (under_product p))).
   { intros Υ δ U R;rewrite observe_exposed;apply H.
     - intros [|j] Y E;cbn in E;[injection E as <-;constructor;[apply (U 1 A eq_refl)|apply (U 0 D eq_refl)]|apply (U (S(S j)) Y E)].
     - intros [|j] Y E;cbn in E;[injection E as <-;split;[apply (R 1 A eq_refl)|apply (R 0 D eq_refl)]|apply (R (S(S j)) Y E)]. }
   set (δ:=fun i=>σ(S i));assert (Tail:envtype Γ Ξ δ) by (intros j Y E;apply (V (S j) Y E)).
   replace (observe_formula σ p) with (instP_vl (observe_formula (up_vl_vl δ) p) (σ 0)).
   2:{ rewrite observe_specialize;apply ext_ltm;intros [|j];reflexivity. }
   eapply product_eliminate;[eapply inst_typed_l;[exact Tp|apply lift_env,Tail]|exact (V 0 (TProd A D) eq_refl)|].
   apply F_AllVI,F_AllVI;cbn [map];rewrite observe_open_pair;apply IH;[exact Pair|apply lift_env,lift_env,Tail].
Qed.
Print Assumptions reconstruction.

Lemma exists_intro ax Γ Δ Φ A p v : Γ ⊢Fv v:A -> fderiv ax Γ Δ Φ (instP_vl p v) -> fderiv ax Γ Δ Φ (∃ᵥ A,p).
Proof.
 intros V H;assert (L:fderiv ax Γ Δ Φ ((instP_vl p v) ⇒ (∃ᵥ A,p))).
 { apply F_ImpI,F_AllLI,F_ImpI. eapply F_ImpE;[|apply F_Hyp;right;left;reflexivity].
   rewrite -inst_vl_lift_ltm. eapply (F_AllVE ax _ _ _ A (lift_ltm p ⇒ var_ltm 0) v);[apply F_Hyp;left;reflexivity|exact V]. }
 exact (F_ImpE _ _ _ _ _ _ L H).
Qed.
Lemma exists_elim ax Γ Δ Φ A p q : fderiv ax Γ Δ Φ (∃ᵥ A,p) ->
 fderiv ax (A::Γ) Δ (p::map lift_vl Φ) (lift_vl q) -> Γ ⨾ Δ ⊢ₗF q:LProp -> fderiv ax Γ Δ Φ q.
Proof.
 intros E H T;pose proof (F_AllLE _ _ _ _ _ _ _ E T) as D;rewrite inst_ExV in D.
 eapply F_ImpE;[exact D|apply F_AllVI,F_ImpI,H].
Qed.
Lemma typed_observe_weak Γ Δ A p : Γ ⨾ Δ ⊢ₗF p:LProp -> A::Γ ⨾ Δ ⊢ₗF lift_vl p:LProp.
Proof.
 intro T. unfold lift_vl;rewrite rinstInst'_ltm. eapply (inst_typed_l _ _ _ _ T);intros i D E;constructor;exact E.
Qed.
Lemma derive_identity_context Γ Δ p : Γ ⨾ Δ ⊢ₗF p:LProp ->
 (forall Ξ σ, envtype Γ Ξ σ -> envshape Γ σ -> entails Ξ Δ [] (observe_formula σ p)) -> entails Γ Δ [] p.
Proof.
 intros T H;pose proof (reconstruction _ _ _ T H Γ var_vl ltac:(intros i A E;constructor;exact E)) as D.
 unfold observe_formula in D;now rewrite instId'_ltm in D.
Qed.

(* Equivalently one may take surjective pairing, exactly in the form
   D_SurjPair asserts for PL values. Product induction is derived below. *)
Inductive pair_theory : axiom_family :=
| computational_value_eq Γ Δ A v w : vequation Γ A v w -> pair_theory Γ Δ (PEq A v w)
| surjective_pair Γ Δ v A D : Γ ⊢Fv v:TProd A D -> pair_theory Γ Δ
   (∃ᵥ A, ∃ᵥ D, (ren_vl id id sh2 v =[TProd A D] VPair (var_vl 1) (var_vl 0))).
Lemma symmetric_equality ax Γ Δ Φ A v w : Γ ⊢Fv v:A -> fderiv ax Γ Δ Φ (v =[A] w) -> fderiv ax Γ Δ Φ (w =[A] v).
Proof.
 intros V E;pose proof (F_Subst ax Γ Δ Φ A v w (PEq A (var_vl 0) (ren_vl id id unscoped.shift v))
   ltac:(constructor;[constructor;reflexivity|apply typed_wk,V]) E) as R.
 unfold instP_vl in R;cbn [subst_ltm subst_vl] in R;rewrite !instId'_vty !subst_vl_shift in R;apply R,F_Refl,V.
Qed.
Definition repeat_weak n p := ren_ltm id id (fun i=>n+i) id p.
Lemma weak_weak n p : lift_vl (repeat_weak n p)=repeat_weak (S n) p.
Proof. unfold lift_vl,repeat_weak;rewrite renRen_ltm;apply extRen_ltm;reflexivity. Qed.
Lemma two_arguments ax Γ Δ Φ A D p v w : fderiv ax Γ Δ Φ (∀ᵥ A,∀ᵥ D,p) -> Γ ⊢Fv v:A -> Γ ⊢Fv w:D ->
 fderiv ax Γ Δ Φ (observe_formula (scons w (scons v var_vl)) p).
Proof.
 intros H V W;pose proof (F_AllVE _ _ _ _ _ _ _ H V) as One.
 unfold instP_vl in One;cbn [subst_ltm] in One;rewrite instId'_vty in One.
 pose proof (F_AllVE _ _ _ _ _ _ _ One W) as Two;unfold instP_vl in Two;rewrite substSubst_ltm in Two.
 match type of Two with fderiv _ _ _ _ ?q => replace (observe_formula (scons w (scons v var_vl)) p) with q;[exact Two|] end.
 apply ext_ltm;intros [|i];unfold_ups;cbn;unfold funcomp;cbn;try reflexivity;apply subst_vl_shift.
Qed.
Lemma triple_close p :
 observe_formula (scons (var_vl 0) (scons (var_vl 1) var_vl)) (ren_ltm id id (up_ren (up_ren (fun i=>3+i))) id (under_product p)) =
 observe_formula (scons (VPair (var_vl 1) (var_vl 0)) (fun i=>var_vl(3+i))) p.
Proof. unfold under_product,observe_formula;rewrite renSubst_ltm substSubst_ltm;apply ext_ltm;intros [|i];reflexivity. Qed.
Lemma close_probe p x :
 instP_vl (observe_formula (scons (var_vl 0) (fun i=>var_vl(4+i))) p) x =
 observe_formula (scons x (fun i=>var_vl(3+i))) p.
Proof. unfold instP_vl,observe_formula;rewrite substSubst_ltm;apply ext_ltm;intros [|i];reflexivity. Qed.
Lemma product_induction_from_pair Γ Δ A D p : TProd A D::Γ ⨾ Δ ⊢ₗF p:LProp ->
 forall Φ, fderiv pair_theory Γ Δ Φ ((∀ᵥ A, ∀ᵥ D, under_product p) ⇒ (∀ᵥ TProd A D,p)).
Proof.
 intros Tp Φ;apply F_ImpI,F_AllVI. set (K:=TProd A D). set (Q:=PAllV A (PAllV D (under_product p))).
 set (P:=PEq K (var_vl 2) (VPair (var_vl 1) (var_vl 0))).
 assert (Pair:fderiv pair_theory (K::Γ) Δ (map lift_vl (Q::Φ)) (PExV A (PExV D P))).
 { apply F_Axiom;exact (surjective_pair (K::Γ) Δ (var_vl 0) A D ltac:(constructor;reflexivity)). }
 eapply exists_elim;[exact Pair| |exact Tp].
 eapply exists_elim;[apply F_Hyp;left;reflexivity| |apply typed_observe_weak,Tp].
 set (T:=D::A::K::Γ).
 set (Hs:=P::map lift_vl (PExV D P::map lift_vl (map lift_vl (Q::Φ)))).
 assert (Prem:fderiv pair_theory T Δ Hs (PAllV A (PAllV D (ren_ltm id id (up_ren (up_ren (fun i=>3+i))) id (under_product p))))).
 { apply F_Hyp;right;right;left. unfold Q,lift_vl;cbn [ren_ltm]. rewrite !rinstId'_vty !renRen_ltm;f_equal;f_equal;apply extRen_ltm;intros [|[|i]];reflexivity. }
 pose proof (two_arguments _ _ _ _ _ _ _ (var_vl 1) (var_vl 0) Prem ltac:(constructor;reflexivity) ltac:(constructor;reflexivity)) as Two;rewrite triple_close in Two.
 set (body:=observe_formula (scons (var_vl 0) (fun i=>var_vl(4+i))) p).
 assert (Tbody:K::T ⨾ Δ ⊢ₗF body:LProp).
 { eapply (inst_typed_l _ _ _ _ Tp);intros [|i] Y E;cbn in E;[injection E as <-;constructor;reflexivity|constructor;exact E]. }
 assert (E:fderiv pair_theory T Δ Hs ((VPair (var_vl 1) (var_vl 0)) =[K] (var_vl 2))).
 { apply symmetric_equality;[constructor;reflexivity|apply F_Hyp;left;reflexivity]. }
 pose proof (F_Subst _ _ _ _ _ _ _ _ Tbody E) as S;unfold body in S;rewrite !close_probe in S;specialize (S Two).
 replace (lift_vl (lift_vl p)) with (observe_formula (scons (var_vl 2) (fun i=>var_vl(3+i))) p);[exact S|].
 unfold lift_vl,observe_formula;rewrite renRen_ltm rinstInst'_ltm;apply ext_ltm;intros [|i];reflexivity.
Qed.
Theorem use_surjective_pair Γ Δ Φ p : entails Γ Δ Φ p -> fderiv pair_theory Γ Δ Φ p.
Proof. induction 1;try solve [econstructor;eassumption]. inversion H;subst.
 - apply F_Axiom,computational_value_eq;assumption.
 - apply product_induction_from_pair;assumption.
Qed.
Print Assumptions use_surjective_pair.
