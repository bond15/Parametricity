(* A CBPV value cannot project an unknown product. Logical elimination
   patterns the product before applying the value section at its leaves. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived Translate Safety.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Reindex Marked TypedDisplay.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Native Equality Presentation DisplayedValues.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import
 Values Positive NativePatterns PositiveGraph ProgramTemplates ValueInstantiation GuardedQuantification.
Import ListNotations.

Lemma pair_environment L G A B : typed_values L (TProd A B::G) (B::A::G) expand_pair.
Proof. intros [|i] U E;[injection E as <-;apply T_Pair;apply T_Var;reflexivity|apply T_Var,E]. Qed.
Lemma assigned_pair G A B : assignment (TProd A B::G) (B::A::G) expand_pair expand_pair.
Proof. constructor;[constructor;[intros [|i];[constructor;constructor|constructor]|reflexivity|intro;reflexivity]|apply pair_environment]. Qed.
Definition patterned_mark {e G D A B} (m:Marked.assertion id e (TProd A B::G) D) : Marked.assertion id e (B::A::G) D.
Proof.
 refine {|surface:=under_product (surface m);code:=under_product (code m)|}.
   - apply (native_action _ _ _ _ (native_formation m)),pair_environment.
   - rewrite Presentation.leaves_identity.
     pose proof (elaborates m) as E;rewrite Presentation.leaves_identity in E.
     eapply (formula_substitution _ _ _ _ E);[apply assigned_pair|intros [|i];reflexivity].
   - apply (code_action _ _ _ _ (code_formation m)),pair_environment.
Defined.
Definition patterned {e G D A B} (p:Native.assertion e (TProd A B::G) D) : Native.assertion e (B::A::G) D.
Proof.
 refine {|display:=under_product (display p);interpretation:=patterned_mark (interpretation p)|}.
 change (shown vequation (B::A::G) D LProp (under_product (display p)) (under_product (surface (interpretation p)))).
 eapply (DisplayedValues.shown_programs _ Native.reflexive Native.reindex Native.substitute _ _ _ _ _ (exhibits p)).
 intros i T I;apply value_refl;eapply pair_environment,I.
Defined.

Lemma two_values G D H A B p v w :
 G ⨾ D ⨾ H ⊩ PAllV A (PAllV B p) -> G ⊢PLv v:A -> G ⊢PLv w:B ->
 G ⨾ D ⨾ H ⊩ observe_formula (scons w (scons v var_vl)) p.
Proof.
 intros U V W;pose proof (D_AllVE _ _ _ _ _ _ U V) as One.
 unfold instP_vl in One;cbn [subst_ltm] in One;rewrite instId'_vty in One.
 pose proof (D_AllVE _ _ _ _ _ _ One W) as Two;unfold instP_vl in Two;rewrite substSubst_ltm in Two.
 match type of Two with deriv _ _ _ ?q => replace (observe_formula (scons w (scons v var_vl)) p) with q;[exact Two|] end.
 apply ext_ltm;intros [|i];unfold_ups;cbn;unfold funcomp;cbn;try reflexivity;apply subst_vl_shift.
Qed.
Lemma weak_code G D p A : G ⨾ D ⊢ₗ p:LProp -> A::G ⨾ D ⊢ₗ lift_vl p:LProp.
Proof. intros T;apply (retype_code _ _ _ _ T id id shift id);[apply same_scope|apply lscope_id]. Qed.

Lemma from_pair G D A B p H : G ⨾ D ⨾ H ⊩ PImp (PAllV (TProd A B) p) (PAllV A (PAllV B (under_product p))).
Proof.
 apply D_ImpI,D_AllVI,D_AllVI.
 replace (under_product p) with (instP_vl (ren_ltm id id (up_ren shift) id (ren_ltm id id (up_ren shift) id p))
     (VPair (var_vl 1) (var_vl 0))).
 - eapply D_AllVE;[|apply T_Pair;apply T_Var;reflexivity].
   apply D_Hyp;left;unfold lift_vl;cbn [ren_ltm];now rewrite !rinstId'_vty.
 - unfold under_product,instP_vl,observe_formula;rewrite renRen_ltm,renSubst_ltm;apply ext_ltm;intros [|i];reflexivity.
Qed.
Lemma to_pair G D A B p : TProd A B::G ⨾ D ⊢ₗ p:LProp -> forall H,
 G ⨾ D ⨾ H ⊩ PImp (PAllV A (PAllV B (under_product p))) (PAllV (TProd A B) p).
Proof.
 intros Tp H;apply D_ImpI,D_AllVI. set (K:=TProd A B). set (Q:=PAllV A (PAllV B (under_product p))).
 set (P:=PEq K (var_vl 2) (VPair (var_vl 1) (var_vl 0))).
 assert (Pair:K::G ⨾ D ⨾ map lift_vl (Q::H) ⊩ PExV A (PExV B P)).
 { exact (D_SurjPair (K::G) D _ (var_vl 0) A B ltac:(constructor;reflexivity)). }
 eapply D_ExVE;[exact Pair| |exact Tp].
 eapply D_ExVE;[apply D_Hyp;left;reflexivity| |apply weak_code,Tp].
 set (T:=B::A::K::G).
 set (Hs:=P::map lift_vl (PExV B P::map lift_vl (map lift_vl (Q::H)))).
 assert (Prem:T ⨾ D ⨾ Hs ⊩ PAllV A (PAllV B (ren_ltm id id (up_ren (up_ren (fun i=>3+i))) id (under_product p)))).
 { apply D_Hyp;right;right;left. unfold Q,lift_vl;cbn [ren_ltm];rewrite !rinstId'_vty,!renRen_ltm;
 f_equal;f_equal;apply extRen_ltm;intros [|[|i]];reflexivity. }
 pose proof (two_values _ _ _ _ _ _ (var_vl 1) (var_vl 0) Prem ltac:(constructor;reflexivity) ltac:(constructor;reflexivity)) as Both;
 rewrite triple_close in Both.
 set (body:=observe_formula (scons (var_vl 0) (fun i=>var_vl(4+i))) p).
 assert (Tb:K::T ⨾ D ⊢ₗ body:LProp).
 { eapply (code_action _ _ _ _ Tp);intros [|i] U E;cbn in E;[injection E as <-;constructor;reflexivity|constructor;exact E]. }
 assert (E:T ⨾ D ⨾ Hs ⊩ PEq K (VPair (var_vl 1) (var_vl 0)) (var_vl 2)).
 { apply eq_sym;[constructor;reflexivity|apply D_Hyp;left;reflexivity]. }
 pose proof (D_Subst _ _ _ _ _ _ _ Tb E) as R;unfold body in R;rewrite !close_probe in R;specialize (R Both).
 replace (lift_vl (lift_vl p)) with (observe_formula (scons (var_vl 2) (fun i=>var_vl(3+i))) p);[exact R|].
 unfold lift_vl,observe_formula;rewrite renRen_ltm,rinstInst'_ltm;apply ext_ltm;intros [|i];reflexivity.
Qed.

Definition equivalent G D p q := forall H,
 (G ⨾ D ⨾ H ⊩ PImp p q) /\ (G ⨾ D ⨾ H ⊩ PImp q p).
Lemma compose_imp G D H x y z :
 G ⨾ D ⨾ x::H ⊩ PImp x y -> G ⨾ D ⨾ x::H ⊩ PImp y z -> G ⨾ D ⨾ H ⊩ PImp x z.
Proof. intros X Y;apply D_ImpI;eapply D_ImpE;[exact Y|eapply D_ImpE;[exact X|apply D_Hyp;left;reflexivity]]. Qed.
Lemma compose_equiv G D x y z : equivalent G D x y -> equivalent G D y z -> equivalent G D x z.
Proof. intros X Y H;split;apply compose_imp with (y:=y);first [apply X|apply Y]. Qed.
Lemma forall_extends G D A p q : equivalent (A::G) D p q -> equivalent G D (PAllV A p) (PAllV A q).
Proof.
 intros F H;split;apply D_ImpI,D_AllVI.
 - eapply D_ImpE;[apply (proj1 (F _))|];eapply instantiate_assumption;[apply D_Hyp;left;reflexivity|apply T_Var;reflexivity].
 - eapply D_ImpE;[apply (proj2 (F _))|];eapply instantiate_assumption;[apply D_Hyp;left;reflexivity|apply T_Var;reflexivity].
Qed.
Fixpoint positive_guard A p := match A with
 | TProd L R => positive_guard L (positive_guard R (under_product p))
 | _=>paper_guard A p end.
Lemma mark_leaf e G D A (P:plenv e) (p:Native.assertion e (A::G) D) : plV A=true -> atom A ->
 exists q:Native.assertion e G D,display q=paper_guard A (display p) /\
 equivalent (hG e G) (map (hL e) D) (PAllV (hV e A) (code (interpretation p))) (code (interpretation q)).
Proof.
 intros Pl K;destruct (adapter_section e G A P Pl K) as (S & Eq & W). exists (protect P S p);split.
 - change (guarded A (trV A) (display (@graph_mark _ _ D _ _ _ S)) (display p)=paper_guard A (display p)). now rewrite Eq.
 - rewrite protection_reading;intro H;split;[apply from_ordinary|apply to_ordinary;[exact (value_typing (op S))|exact (value_typing (witness S))]].
Qed.
Theorem guard_positive A : plV A=true -> forall e G D (P:plenv e) (p:Native.assertion e (A::G) D),
 exists q:Native.assertion e G D,display q=positive_guard A (display p) /\
 equivalent (hG e G) (map (hL e) D) (PAllV (hV e A) (code (interpretation p))) (code (interpretation q)).
Proof.
 induction A;intros Pl e G D P p;try solve [cbn [positive_guard];eapply (mark_leaf e G D _ P p);[exact Pl|exact I]].
 apply Bool.andb_true_iff in Pl as [PL PR].
 destruct (IHA2 PR e (A1::G) D P (patterned p)) as (b & B & R).
 destruct (IHA1 PL e G D P b) as (a & A & L).
 exists a;split;[cbn [positive_guard];rewrite A,B;reflexivity|].
 eapply compose_equiv with (y:=PAllV (hV e A1) (PAllV (hV e A2) (under_product (code (interpretation p))))).
 - intro H;split;[apply from_pair|apply to_pair;exact (code_formation (interpretation p))].
 - eapply compose_equiv;[apply forall_extends;exact R|exact L].
Qed.
Theorem all_positive_quantification e G D A P (p:Native.assertion e (A::G) D) : plV A=true ->
 exists q:Native.assertion e G D,display q=positive_guard A (display p) /\
 forall H, Native.sequent H (TypedDisplay.implication (TypedDisplay.allV A P p) q) /\
           Native.sequent H (TypedDisplay.implication q (TypedDisplay.allV A P p)).
Proof. intro N;destruct (guard_positive _ N e G D P p) as (q & Q & E);exists q;split;[exact Q|intros H;apply E]. Qed.
Print Assumptions all_positive_quantification.
