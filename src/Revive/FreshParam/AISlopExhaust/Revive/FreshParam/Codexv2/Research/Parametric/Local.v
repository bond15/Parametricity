(* A fresh universal with the ordinary native universal as public type.
   Inside its introduction, the body may use a scoped Case X. Elimination
   is ordinary type application, including for arbitrary native clients. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Stacks CloseApply WrapperSubst Adapters.
From Revive.FreshParam.Codexv2.Research.Boundary Require Kernel.
Import ListNotations.

Definition abstract (m:cm) := TLamV (New (var_vty 0) m).
Definition local_case := TCase (var_vty 0).
Local Notation wk := (ren_cm id id unscoped.shift).

Lemma introduce S Γ B m :
 FPL ∣ shiftV S ∣ local_case :: shiftV Γ ⊢c m : B ->
 FPL ∣ S ∣ Γ ⊢c abstract m : TAllV B.
Proof. intro H;apply T_TLamV,T_New;[reflexivity|exact H]. Qed.

(* Substitution keeps the freshly bound variable and substitutes for every
   free variable of the body. This holds for arbitrary native substitutions. *)
Theorem abstract_substitution m tv tc vs :
 subst_cm tv tc vs (abstract m) =
 abstract (subst_cm (up_vl_vty (up_vty_vty tv)) (up_vl_cty (up_vty_cty tc))
                    (up_vl_vl (up_vty_vl vs)) m).
Proof. reflexivity. Qed.

Lemma beta_step h A m :
 step h (TAppV (abstract m) A) h (New A (tsubstV m A)).
Proof.
 unfold abstract.
 replace (New A (tsubstV m A)) with (tsubstV (New (var_vty 0) m) A).
 - apply S_BetaV.
 - unfold tsubstV;cbn [subst_cm subst_vty]. f_equal.
   apply ext_cm; intros [|i]; unfold up_vl_vty,up_vl_cty,up_vl_vl,funcomp;
     cbn; rewrite ?rinstId'_vty ?rinstId'_cty;try reflexivity.
Qed.

Lemma beta Γ A B m : FPL ∣ [] ∣ local_case::shiftV Γ ⊢c m : B ->
 Kernel.equation Γ (vinst B A) (TAppV (abstract m) A) (New A (tsubstV m A)).
Proof.
 intro M.
 assert (T:FPL ∣ [] ∣ Γ ⊢c TAppV (abstract m) A : vinst B A)
   by (apply T_TAppV;[exact I|apply introduce,M]).
 apply Kernel.equation_rule; [exact T|eapply preservation; [apply beta_step|exact T]|].
 apply Kernel.internal. eapply PS_cons;[intro h;apply beta_step|constructor].
Qed.

(* The eta term binds a fresh private key, then applies the native program f
   to the abstract type. The clients of f use ordinary FPL type application. *)
Theorem eta Γ B f : FPL ∣ [] ∣ Γ ⊢c f : TAllV B ->
 Kernel.equation Γ (TAllV B) (abstract (wk (atV f))) f.
Proof.
 intro F.
 assert (T:FPL ∣ [] ∣ shiftV Γ ⊢c atV f : B).
 { unfold atV. rewrite <-(vinst_ren_up B).
   apply T_TAppV;[exact I|].
   apply (proj2 (typed_ren FPL) _ _ _ _ F unscoped.shift id id).
   intro i;unfold shiftV;rewrite nth_error_map;reflexivity. }
 eapply Kernel.transitivity_rule with (n:=TLamV (atV f)).
 - eapply (Kernel.context_rule _ _ _ _ (CTLamV CHole)).
   + apply Kernel.equation_rule;[apply T_New;[reflexivity|apply typed_cwk,T]|exact T|apply Kernel.drop].
   + constructor;constructor.
 - apply Kernel.equation_rule;[constructor;exact T|exact F|apply Kernel.eta_value].
Qed.

(* Convert just one explicitly keyed universal. Its result type B is
   arbitrary; this operation performs no recursive traversal of B or f. *)
Definition seal f := abstract (App (TAppV (ren_cm unscoped.shift id unscoped.shift f)
 (var_vty 0)) (var_vl 0)).
Lemma seal_typed S Γ B f :
 FPL ∣ S ∣ Γ ⊢c f : TAllV (TArr local_case B) ->
 FPL ∣ S ∣ Γ ⊢c seal f : TAllV B.
Proof.
 intros F. apply introduce. eapply T_App; [|apply T_Var;reflexivity].
 change (FPL ∣ shiftV S ∣ local_case::shiftV Γ ⊢c
   TAppV (ren_cm unscoped.shift id unscoped.shift f) (var_vty 0) : TArr local_case B).
 rewrite <-(vinst_ren_up (TArr local_case B)).
 apply T_TAppV;[exact I|]. apply (proj2 (typed_ren FPL) _ _ _ _ F unscoped.shift id unscoped.shift).
 intro i;unfold shiftV;cbn;rewrite nth_error_map;reflexivity.
Qed.

Lemma seal_beta h f A :
 step h (TAppV (seal f) A) h (fresh_app f A).
Proof.
 unfold seal,fresh_app. specialize (beta_step h A
  (App (TAppV (ren_cm unscoped.shift id unscoped.shift f) (var_vty 0)) (var_vl 0))) as S.
 unfold tsubstV in S;cbn [subst_cm subst_vty subst_vl] in S.
 rewrite renSubst_cm in S.
 replace (subst_cm _ _ _ f) with (wk f) in S;[exact S|].
 rewrite rinstInst'_cm. apply ext_cm;reflexivity.
Qed.

Theorem seal_application Γ B f A :
 FPL ∣ [] ∣ Γ ⊢c f : TAllV (TArr local_case B) ->
 Kernel.equation Γ (vinst B A) (TAppV (seal f) A) (fresh_app f A).
Proof.
 intro F. pose proof (T_TAppV FPL [] Γ (seal f) B A I (seal_typed _ _ _ _ F)) as T.
 apply Kernel.equation_rule;[exact T|eapply preservation;[apply seal_beta|exact T]|].
 apply Kernel.internal. eapply PS_cons;[intro h;apply seal_beta|constructor].
Qed.
Print Assumptions beta.
Print Assumptions eta.
Print Assumptions seal_application.
