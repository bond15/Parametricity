(* Agreement on admissible argument pairs at every finite logical sort.
   At the named representative the two observations have identical syntax;
   the diagonal proof requires no beta rule for predicate abstraction. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived Translate.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Reindex Marked TypedDisplay Predicates.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Native Presentation.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import PositiveGraph LogicalGraph PredicateQuantification ProductQuantification.
Import ListNotations.

Fixpoint comparison τ F H := match τ with
 | LProp => PIff F H
 | LArrV A t => PAllV (trV A) (PAllV A (PImp (graph A (var_vl 1) (var_vl 0)) (comparison t (hvv F) (hvv H))))
 | LArrL s t => PAllL (public_sort s) (PAllL s (PImp
   (comparison s (var_ltm 1) (representative s (var_ltm 0))) (comparison t (hll F) (hll H))))
 end.
Definition graph_predicate τ := comparison τ (var_ltm 0) (lift_ltm (representative τ (var_ltm 0))).
Definition extensional_guard τ p := PAllL τ (PAllL (public_sort τ) (PImp (graph_predicate τ) (lift_ltm p))).

Lemma compare_typed τ : source_sort τ -> forall G D F H,
 G ⨾ D ⊢ₗF F:public_sort τ -> G ⨾ D ⊢ₗF H:public_sort τ -> G ⨾ D ⊢ₗF comparison τ F H:LProp.
Proof.
 induction τ;intros S G D F H T U;cbn [comparison].
 - apply and_formed;apply FL_Imp;assumption.
 - destruct S as [A S];apply FL_AllV,FL_AllV,FL_Imp.
   + apply graph_formed;[exact A|constructor;reflexivity|constructor;reflexivity].
   + eapply IHτ;[exact S|apply typed_hvv,T|apply typed_hvv,U].
 - destruct S as [A S];apply FL_AllL,FL_AllL,FL_Imp.
   + eapply IHτ1;[exact A|apply FL_Var;reflexivity|apply representative_typed,FL_Var;reflexivity].
   + eapply IHτ2;[exact S|apply typed_hll,T|apply typed_hll,U].
Qed.

(* Observing a predicate variable only applies it to variables. In these
   logical expressions there is no operation with an implicit result type
   at which the generic program elaborator could choose annotations. *)
Inductive spine : ltm -> Prop :=
| sp_var i : spine (var_ltm i)
| sp_lam A t : spine t -> spine (LLamV A t)
| sp_pred T t : spine t -> spine (LLamL T t)
| sp_app t i : spine t -> spine (LAppV t (var_vl i))
| sp_apply t u : spine t -> spine u -> spine (LAppL t u)
| sp_imp t u : spine t -> spine u -> spine (PImp t u)
| sp_all T t : spine t -> spine (PAllL T t).
Fixpoint spine_code e p := match p with
 | var_ltm i => var_ltm i | LLamV A p=>LLamV (hV e A) (spine_code e p)
 | LLamL T p=>LLamL (hL e T) (spine_code e p)
 | LAppV t v=>LAppV (spine_code e t) v | LAppL t u=>LAppL (spine_code e t) (spine_code e u)
 | PImp t u=>PImp (spine_code e t) (spine_code e u) | PAllL T t=>PAllL (hL e T) (spine_code e t)
 | _=>p end.
Lemma spine_ren p : spine p -> forall r l,spine (ren_ltm id id r l p).
Proof. induction 1;intros;cbn [ren_ltm ren_vl];constructor;auto. Qed.
Lemma spine_read_ren p : spine p -> forall e r l,spine_code e (ren_ltm id id r l p) = ren_ltm id id r l (spine_code e p).
Proof. induction 1;intros;cbn [spine_code ren_ltm ren_vl];rewrite ?rinstId'_vty,?rinstId'_lty;f_equal;auto. Qed.
Lemma spine_mark e G p q : formula e G p q -> spine p -> q=spine_code e p.
Proof.
 induction 1;intro S;inversion S;subst;cbn [spine_code];f_equal;auto.
 match goal with R:vi _ _ (var_vl _) _ |- _=>destruct R as [L _];inversion L;reflexivity end.
Qed.
Lemma sp_hv t : spine t -> spine (hv t).
Proof. intro S;constructor;apply spine_ren,S. Qed.
Lemma sp_hl t : spine t -> spine (hl t).
Proof. intro S;constructor;[apply spine_ren,S|constructor]. Qed.
Lemma sp_hvv t : spine t -> spine (hvv t).
Proof. intro S;constructor;constructor;apply spine_ren,S. Qed.
Lemma sp_hll t : spine t -> spine (hll t).
Proof. intro S;constructor;[constructor;[apply spine_ren,S|constructor]|constructor]. Qed.
Lemma sp_canonical τ : forall f,spine f -> spine (representative τ f).
Proof. induction τ;intros;cbn [representative];try assumption;repeat constructor;eauto using sp_hv,sp_hl. Qed.
Lemma sp_iff F H : spine F -> spine H -> spine (PIff F H).
Proof. intros S T;unfold PIff,PAnd;repeat constructor. all:apply spine_ren;assumption. Qed.
Lemma read_iff e F H : spine F -> spine H -> spine_code e (PIff F H)=PIff (spine_code e F) (spine_code e H).
Proof.
 intros S T;unfold PIff,PAnd,lift_ltm;cbn [spine_code]. rewrite !(spine_read_ren _ (sp_imp _ _ S T)),!(spine_read_ren _ (sp_imp _ _ T S));reflexivity.
Qed.
Lemma read_hvv e F : spine F -> spine_code e (hvv F)=hvv (spine_code e F).
Proof. intro S;unfold hvv,raisev;cbn [spine_code];now rewrite (spine_read_ren _ S). Qed.
Lemma read_hll e F : spine F -> spine_code e (hll F)=hll (spine_code e F).
Proof. intro S;unfold hll,raisel;cbn [spine_code];now rewrite (spine_read_ren _ S). Qed.

(* A proof can compare a pair at any set of admissible probes. *)
Inductive tests : ltm -> ltm -> ltm -> Prop :=
| base f g : tests f g (PIff f g)
| probe_value A T guard h f g : tests (hvv f) (hvv g) h ->
    tests f g (PAllV T (PAllV A (PImp guard h)))
| probe_predicate U T guard h f g : tests (hll f) (hll g) h ->
    tests f g (PAllL T (PAllL U (PImp guard h))).

Lemma extracted_tests τ : forall e G f g h,spine f -> spine g -> formula e G (comparison τ f g) h ->
 tests (spine_code e f) (spine_code e g) h.
Proof.
 induction τ;intros e G f g h F K M.
 - pose proof (spine_mark _ _ _ _ M (sp_iff _ _ F K)) as ->;rewrite read_iff by assumption;constructor.
 - cbn [comparison] in M. inversion M;subst.
   match goal with L:formula _ _ (PAllV _ _) _ |- _=>inversion L;subst end.
   match goal with L:formula _ _ (PImp _ _) _ |- _=>inversion L;subst end.
   apply probe_value;rewrite <-!read_hvv by assumption;eapply IHτ;eauto using sp_hvv.
 - cbn [comparison] in M;inversion M;subst.
   match goal with L:formula _ _ (PAllL _ _) _ |- _=>inversion L;subst end.
   match goal with L:formula _ _ (PImp _ _) _ |- _=>inversion L;subst end.
   apply probe_predicate;rewrite <-!read_hll by assumption;eapply IHτ2;eauto using sp_hll.
Qed.
Lemma diagonal_tests f g p : tests f g p -> f=g -> forall G D H,G ⨾ D ⨾ H ⊩ p.
Proof. induction 1;intros E G D Hy;subst.
 - apply D_AndI;apply D_ImpI,D_Hyp;left;reflexivity.
 - apply D_AllVI,D_AllVI,D_ImpI;apply IHtests;reflexivity.
 - apply D_AllLI,D_AllLI,D_ImpI;apply IHtests;reflexivity.
Qed.
Lemma sub_liftl s p :
 logical_sub (underL s) (lift_ltm p)=lift_ltm (logical_sub s p).
Proof.
 unfold lift_ltm;rewrite !logical_substitution,renSubst_ltm,substRen_ltm;apply ext_ltm;reflexivity.
Qed.
Lemma sub_raisev s p : logical_sub (fun i=>lift_vl (lift_vl (s i))) (raisev p) = raisev (logical_sub s p).
Proof.
 unfold raisev,lift_vl;rewrite !logical_substitution,renSubst_ltm,substRen_ltm;apply ext_ltm;try reflexivity.
 intro i;unfold funcomp;rewrite renRen_ltm;apply extRen_ltm;reflexivity.
Qed.
Lemma sub_raisel s p : logical_sub (underL (underL s)) (raisel p)=raisel (logical_sub s p).
Proof.
 unfold raisel;rewrite !logical_substitution,renSubst_ltm,substRen_ltm;apply ext_ltm;try reflexivity.
 intro i;unfold funcomp,underL,scons,lift_ltm;rewrite renRen_ltm;apply extRen_ltm;reflexivity.
Qed.
Lemma sub_iff s f g : logical_sub s (PIff f g)=PIff (logical_sub s f) (logical_sub s g).
Proof. unfold PIff,PAnd;cbn [logical_sub];rewrite !sub_liftl;reflexivity. Qed.
Lemma sub_hvv s p : logical_sub (fun i=>lift_vl (lift_vl (s i))) (hvv p)=hvv (logical_sub s p).
Proof. unfold hvv;cbn [logical_sub];now rewrite sub_raisev. Qed.
Lemma sub_hll s p : logical_sub (underL (underL s)) (hll p)=hll (logical_sub s p).
Proof. unfold hll;cbn [logical_sub];now rewrite sub_raisel. Qed.
Lemma change_probes f g p : tests f g p -> forall s,tests (logical_sub s f) (logical_sub s g) (logical_sub s p).
Proof.
 induction 1;intro s;cbn [logical_sub].
 - rewrite sub_iff;constructor.
 - apply probe_value;rewrite <-!sub_hvv;apply IHtests.
 - apply probe_predicate;rewrite <-!sub_hll;apply IHtests.
Qed.
Lemma witness_probe p w : tests (var_ltm 0) (lift_ltm w) p -> forall G D H,G ⨾ D ⨾ H ⊩ instP_ltm p w.
Proof.
 intros T G D H;pose proof (change_probes _ _ _ T (scons w var_ltm)) as U.
 rewrite !logical_substitution in U;change (tests w (instP_ltm (lift_ltm w) w) (instP_ltm p w)) in U;
 rewrite inst_lift_ltm in U;apply (diagonal_tests _ _ _ U eq_refl).
Qed.

Definition guard_l ρ τ g p := PAllL ρ (PAllL τ (PImp g (lift_ltm p))).
Lemma enter_guard G D H ρ τ g p : G ⨾ D ⨾ H ⊩ PImp (PAllL ρ p) (guard_l ρ τ g p).
Proof.
 apply D_ImpI,D_AllLI,D_AllLI,D_ImpI.
 rewrite <-(twice_pred p);eapply D_AllLE;[|constructor;reflexivity].
 apply D_Hyp;right;left;unfold lift_ltm;cbn [ren_ltm];now rewrite !rinstId'_lty.
Qed.
Lemma leave_guard G D H ρ τ g p w : G ⨾ ρ::D ⊢ₗ w:τ -> tests (var_ltm 0) (lift_ltm w) g ->
 G ⨾ D ⨾ H ⊩ PImp (guard_l ρ τ g p) (PAllL ρ p).
Proof.
 intros W R;apply D_ImpI,D_AllLI;set (H':=map lift_ltm (guard_l ρ τ g p::H)).
 assert (A:G ⨾ ρ::D ⨾ H' ⊩ PAllL τ (PImp g (lift_ltm p))).
 { eapply open_pred_assumption;[apply D_Hyp;left;reflexivity|apply L_Var;reflexivity]. }
 pose proof (D_AllLE _ _ _ _ _ _ A W) as I.
 change (G ⨾ ρ::D ⨾ H' ⊩ PImp (instP_ltm g w) (instP_ltm (lift_ltm p) w)) in I.
 rewrite inst_lift_ltm in I;eapply D_ImpE;[exact I|apply witness_probe,R].
Qed.

Definition faithful {e G D t} (p:Marked.expression id e G D t) : Native.expression e G D t :=
 {|display:=surface p;interpretation:=p;exhibits:=identities _ Native.reflexive _ _ _ _ (native_formation p)|}.
Definition guarded_predicate {e G D τ} (P:plenv e)
 (g:Native.assertion e G (public_sort τ::τ::D)) (p:Native.assertion e G (τ::D)) : Native.assertion e G D :=
 TypedDisplay.allL τ P (TypedDisplay.allL (public_sort τ) P
    (TypedDisplay.implication g (TypedDisplay.wkL Native.reindex (public_sort τ) p))).
Lemma form_open_test G D τ : source_sort τ -> G ⨾ public_sort τ::τ::D ⊢ₗF graph_predicate τ:LProp.
Proof.
 intro S;apply compare_typed;[exact S|apply FL_Var;reflexivity|].
 apply move_native_l,representative_typed,FL_Var;reflexivity.
Qed.
Theorem pointwise_mark e G D τ (P:plenv e) (p:Native.assertion e G (τ::D)) : source_sort τ ->
 exists q:Native.assertion e G D,display q=extensional_guard τ (display p) /\
 equivalent (hG e G) (map (hL e) D) (PAllL (hL e τ) (code (interpretation p))) (code (interpretation q)).
Proof.
 intro S;set (j:=representative τ (var_ltm 0)).
 assert (F:G ⨾ τ::D ⊢ₗF j:public_sort τ) by (apply representative_typed,FL_Var;reflexivity).
 destruct (Marked.all_expressions id e _ _ _ _ (fun _ _ _ V=>V) P F) as (w & W).
 destruct (Marked.all_expressions id e _ _ _ _ (fun _ _ _ V=>V) P (form_open_test G D τ S)) as (g & V).
 assert (T:tests (var_ltm 0) (lift_ltm (code w)) (code g)).
 { pose proof (elaborates g) as R;rewrite Presentation.leaves_identity,V in R.
   assert (Sp:spine j) by (apply sp_canonical,sp_var).
   pose proof (elaborates w) as Rw;rewrite Presentation.leaves_identity,W in Rw.
   pose proof (spine_mark _ _ _ _ Rw Sp) as Wr;rewrite Wr.
   pose proof (extracted_tests τ e _ _ _ _ (sp_var 0) (spine_ren _ Sp id shift) R) as U.
   unfold lift_ltm;rewrite (spine_read_ren _ Sp) in U;exact U. }
 exists (guarded_predicate P (faithful g) p);split.
 - change (guard_l τ (public_sort τ) (surface g) (display p)=extensional_guard τ (display p));rewrite V;reflexivity.
 - intro H;split;[apply enter_guard|eapply leave_guard;[exact (code_formation w)|exact T]].
Qed.
Theorem all_higher_order e G D τ (P:plenv e) (p:Native.assertion e G (τ::D)) : source_sort τ ->
 exists q:Native.assertion e G D,display q=extensional_guard τ (display p) /\
 forall H,Native.sequent H (TypedDisplay.implication (TypedDisplay.allL τ P p) q) /\
          Native.sequent H (TypedDisplay.implication q (TypedDisplay.allL τ P p)).
Proof.
 intro S;destruct (pointwise_mark e G D τ P p S) as (q & Q & E).
 exists q;split;[exact Q|intro H;apply E].
Qed.
Print Assumptions all_higher_order.
