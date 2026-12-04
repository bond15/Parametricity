(* Computation relations for the ordinary public presentation. Function
   and universal types preserve subalgebras. Arguments may be tuples of
   arbitrary higher-order native values in the current program context. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv IrisLang Translate.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import Subalgebras Strict Eliminations.
Import ListNotations.

Definition value_family (I:Type) := list vty -> (I -> vl) -> Prop.
Definition weakening {I} (D:value_family I) := forall Γ u A, D Γ u ->
 D (TCase A::Γ) (fun i=>ren_vl id id unscoped.shift (u i)).
Definition arguments {I} (A:I -> vty) Γ (u:I -> vl) := forall i, FPL ∣ [] ∣ Γ ⊢v u i : A i.
Definition arrow {I} (A:I -> vty) (D:value_family I) (P:relation I) : relation I :=
 fun Γ m => forall u, arguments A Γ u -> D Γ u -> P Γ (fun i=>App (m i) (u i)).

Lemma arrow_subalgebra {I} (A:I->vty) B D P :
 weakening D -> subalgebra B P ->
 subalgebra (fun i => TArr (A i) (B i)) (arrow A D P).
Proof.
 intros W S. constructor.
 - intros Γ m n E H u T U. eapply (respects S Γ _ _ _ (H u T U)).
   Unshelve.
   intro i. eapply (ctx_equiv_cong _ _ _ _ _ (CAppL CHole (u i)) _ _ (E i)).
   eapply CT_AppL;[constructor|apply T].
 - intros Γ X m T H u V U.
   set (w:=fun i=>ren_vl id id unscoped.shift (u i)).
   assert (Tw:arguments A (TCase X::Γ) w) by (intro i;apply typed_wk,V).
   pose proof (H w Tw (W Γ u X U)) as H1.
   assert (Ta:typed_tuple B (TCase X::Γ) (fun i=>App (m i) (w i)))
     by (intro i;eapply T_App;[apply T|apply Tw]).
   pose proof (allocate_together S _ X _ Ta H1) as H2.
   eapply (respects S _ _ _ _ H2).
   Unshelve.
   intros i. apply ctx_equiv_sym,lockstep_equation.
   + eapply T_App;[apply T_New;[reflexivity|apply T]|apply V].
   + apply T_New;[reflexivity|apply Ta].
   + exact (new_scope_square X (m i) (AppCtx (u i))).
 - intros Γ xs x Xt T L H u V U. eapply (limits S Γ (fun n i=>App (xs n i) (u i))).
   + intro i;eapply T_App;[apply Xt|apply V].
   + intros n i;eapply T_App;[apply T|apply V].
   + intro i. eapply (map_limit [] _ _ (fun m=>App m (u i)));[|apply L].
     intros s m n E. constructor; [exact E|apply (proj1 (ap_refl _))].
   + intro n;apply H;assumption.
Qed.

Lemma value_instance {I} (B:I->cty) (A:I->vty) P :
 subalgebra (fun i=>vinst (B i) (A i)) P ->
 subalgebra (fun i=>TAllV (B i)) (fun Γ m=>P Γ (fun i=>TAppV (m i) (A i))).
Proof.
 apply (inverse_image _ _ (fun i Γ m=>fill_citem (TAppVCtx (A i)) m)).
 intro i. apply (strict_morphism _ _ (fun _=>TAppVCtx (A i))).
 - intro Γ. eapply CT_TAppV;[exact Logic.I|constructor].
 - reflexivity.
Qed.
Lemma comp_instance {I} (B:I->cty) (A:I->cty) P :
 subalgebra (fun i=>cinst (B i) (A i)) P ->
 subalgebra (fun i=>TAllC (B i)) (fun Γ m=>P Γ (fun i=>TAppC (m i) (A i))).
Proof.
 apply (inverse_image _ _ (fun i Γ m=>fill_citem (TAppCCtx (A i)) m)).
 intro i. apply (strict_morphism _ _ (fun _=>TAppCCtx (A i))).
 - intro Γ. eapply CT_TAppC;[exact Logic.I|constructor].
 - reflexivity.
Qed.

(* K can index all left and right instantiation types, endpoint relations
   and mixed relations admitted at this binder. It is chosen independently
   of the programs under test. *)
Theorem all_values {I K} (B:I->cty) (A:K->I->vty) (P:K->relation I) :
 (forall k, subalgebra (fun i=>vinst (B i) (A k i)) (P k)) ->
 subalgebra (fun i=>TAllV (B i))
   (fun Γ m=>forall k, P k Γ (fun i=>TAppV (m i) (A k i))).
Proof. intro S. apply intersection_subalgebra;intro k;apply value_instance,S. Qed.
Theorem all_computations {I K} (B:I->cty) (A:K->I->cty) (P:K->relation I) :
 (forall k, subalgebra (fun i=>cinst (B i) (A k i)) (P k)) ->
 subalgebra (fun i=>TAllC (B i))
   (fun Γ m=>forall k, P k Γ (fun i=>TAppC (m i) (A k i))).
Proof. intro S. apply intersection_subalgebra;intro k;apply comp_instance,S. Qed.
Print Assumptions arrow_subalgebra.
Print Assumptions all_values.
Print Assumptions all_computations.
