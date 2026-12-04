(* Quantifier transport for a split representation in the native object
   logic. An arrow below is a single FPL value expression with one valued
   free variable. Thus an adapter on computations can be represented by
   thunking a computation that receives its argument as a thunk. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Safety.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions Require Import LogicalEvidence.
Import ListNotations.
Open Scope prop_scope.

Definition runmap (h v : vl) := subst_vl var_vty var_cty (fun _=>v) h.
Definition arrow A B h := [A] ⊢Fv h:B.

Lemma runmap_typed Γ A B h v :
  arrow A B h -> Γ ⊢Fv v:A -> Γ ⊢Fv runmap h v:B.
Proof.
  intros H V. pose proof (proj1 (typed_subst FPL) _ _ _ _ H
    var_vty var_cty (fun _=>v) Γ (okS_id FPL)) as S.
  rewrite instId'_vty in S. apply S. intros [|i] T; cbn; intros E.
  - injection E as <-. now rewrite instId'_vty.
  - destruct i; discriminate.
Qed.

Lemma runmap_sub h v g :
  subst_vl var_vty var_cty g (runmap h v) = runmap h (subst_vl var_vty var_cty g v).
Proof.
  unfold runmap; rewrite substSubst_vl; apply ext_vl; intros i;reflexivity.
Qed.
Lemma runmap_ren h v r :
  ren_vl id id r (runmap h v) = runmap h (ren_vl id id r v).
Proof. unfold runmap;rewrite substRen_vl;apply ext_vl;intros i;reflexivity. Qed.

Definition section B e r := PAllV B
  (PEq B (runmap r (runmap e (var_vl 0))) (var_vl 0)).
Definition all_at A P := PAllV A (LAppV (lift_vl P) (var_vl 0)).
Definition all_after A r P := PAllV A (LAppV (lift_vl P) (runmap r (var_vl 0))).
Definition precompose A r P := LLamV A (LAppV (lift_vl P) (runmap r (var_vl 0))).
Definition ker A B r := LLamV A (LLamV A
  (PEq B (runmap r (var_vl 1)) (runmap r (var_vl 0)))).

Lemma lifted_logic_sub P v : instP_vl (lift_vl P) v = P.
Proof. unfold instP_vl,lift_vl; rewrite renSubst_ltm;apply idSubst_ltm;intros i;reflexivity. Qed.

Lemma precompose_beta A r P v :
  lconv (LAppV (precompose A r P) v) (LAppV P (runmap r v)).
Proof.
  unfold precompose. eapply LC_Trans;[apply LC_Step,LS_BetaV|].
  unfold instP_vl, lift_vl. cbn [subst_ltm]. rewrite runmap_sub, renSubst_ltm.
  match goal with |- lconv (LAppV ?e _) _ =>
   replace e with P;[apply LC_Refl|symmetry;apply idSubst_ltm;intros;reflexivity] end.
Qed.

Lemma section_elim Γ Δ Φ B r e v :
  Γ ⨾ Δ ⨾ Φ ⊩₀ section B e r -> Γ ⊢Fv v:B ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ runmap r (runmap e v) =[B] v.
Proof.
  intros E V. pose proof (F_AllVE _ _ _ _ _ _ _ E V) as H.
  unfold instP_vl in H. cbn [subst_ltm] in H.
  rewrite !runmap_sub,instId'_vty in H. exact H.
Qed.
Lemma all_at_elim Γ Δ Φ A P v :
  Γ ⨾ Δ ⨾ Φ ⊩₀ all_at A P -> Γ ⊢Fv v:A -> Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV P v.
Proof.
  intros E V. pose proof (F_AllVE _ _ _ _ _ _ _ E V) as H.
  change (Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV (instP_vl (lift_vl P) v) v) in H.
  now rewrite lifted_logic_sub in H.
Qed.
Lemma all_after_elim Γ Δ Φ A r P v :
  Γ ⨾ Δ ⨾ Φ ⊩₀ all_after A r P -> Γ ⊢Fv v:A -> Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV P (runmap r v).
Proof.
  intros E V. pose proof (F_AllVE _ _ _ _ _ _ _ E V) as H.
  change (Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV (instP_vl (lift_vl P) v) (subst_vl var_vty var_cty (scons v var_vl) (runmap r (var_vl 0)))) in H.
  rewrite lifted_logic_sub,runmap_sub in H. exact H.
Qed.

Lemma lift_all_at A P : lift_vl (all_at A P) = all_at A (lift_vl P).
Proof.
  unfold all_at,lift_vl. cbn. rewrite rinstId'_vty,!renRen_ltm. reflexivity.
Qed.
Lemma lift_all_after A r P : lift_vl (all_after A r P) = all_after A r (lift_vl P).
Proof.
  unfold all_after,lift_vl. cbn [ren_ltm]. rewrite rinstId'_vty,!renRen_ltm,runmap_ren. reflexivity.
Qed.
Lemma lift_section B e r : lift_vl (section B e r) = section B e r.
Proof. unfold lift_vl,section;cbn [ren_ltm]. rewrite !rinstId'_vty,!runmap_ren; reflexivity. Qed.

(* A direct proof-rule translation for value-universal quantification.
   Source predicates live on B. In the public interface they are evaluated
   after r:A -> B. Both directions below are native object derivations. *)
Lemma universal_to_public Γ Δ Φ A B r P :
  arrow A B r ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ all_at B P ⇒ all_after A r P.
Proof.
  intros R. apply F_ImpI, F_AllVI.
  eapply (all_at_elim _ _ _ B (lift_vl P)).
  - apply F_Hyp;left;apply lift_all_at.
  - eapply runmap_typed;[exact R|apply T_Var; reflexivity].
Qed.

Lemma predicate_congruence Γ Δ Φ A P u v :
  A::Γ ⨾ Δ ⊢ₗF LAppV (lift_vl P) (var_vl 0) : LProp ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ u =[A] v ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV P u -> Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV P v.
Proof.
  intros T E H.
  pose proof (F_Subst _ _ _ _ _ _ _ _ T E) as S.
  change ((Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV (instP_vl (lift_vl P) u) u) ->
          (Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV (instP_vl (lift_vl P) v) v)) in S.
  rewrite !lifted_logic_sub in S. exact (S H).
Qed.

(* Checking the universal proof at a generic predicate variable suffices
   for arbitrary higher-order propositions by logical instantiation. *)
Lemma universal_to_ordinary Φ A B r e :
  arrow B A e ->
  [] ⨾ [pred B] ⨾ Φ ⊩₀ section B e r ⇒ all_after A r (var_ltm 0) ⇒ all_at B (var_ltm 0).
Proof.
  intros E. apply F_ImpI,F_ImpI,F_AllVI.
  eapply (predicate_congruence _ _ _ B (var_ltm 0) (runmap r (runmap e (var_vl 0)))).
  - eapply FL_AppV;[apply FL_Var;reflexivity|apply T_Var;reflexivity].
  - eapply section_elim;[apply F_Hyp;right;left;apply lift_section|apply T_Var;reflexivity].
  - eapply all_after_elim.
    + apply F_Hyp;left;apply lift_all_after.
    + eapply runmap_typed;[exact E|apply T_Var;reflexivity].
Qed.

Print Assumptions universal_to_public.
Print Assumptions universal_to_ordinary.

Lemma ker_beta A B r v w :
  lconv (app2 (ker A B r) v w) (PEq B (runmap r v) (runmap r w)).
Proof.
  unfold app2,ker. eapply LC_Trans;[apply LC_Step,LS_AppV,LS_BetaV|].
  eapply LC_Trans;[apply LC_Step,LS_BetaV|].
  assert (from_eq:forall p q,p=q -> lconv p q) by (intros p q ->;apply LC_Refl).
  apply from_eq. unfold instP_vl.
  cbn [subst_ltm]. rewrite !instId'_vty.
  repeat rewrite substSubst_vl. unfold runmap.
  repeat rewrite substSubst_vl.
  f_equal;apply ext_vl;intros i;try reflexivity;apply subst_vl_shift.
Qed.
Lemma lift_ker A B r : lift_vl (ker A B r) = ker A B r.
Proof. unfold lift_vl,ker;cbn [ren_ltm]. rewrite !rinstId'_vty,!runmap_ren. reflexivity. Qed.
Lemma lift_precompose A r p : lift_vl (precompose A r p) = precompose A r (lift_vl p).
Proof. unfold precompose,lift_vl;cbn [ren_ltm]. rewrite rinstId'_vty,!renRen_ltm,runmap_ren;reflexivity. Qed.

Definition round A B r e P := precompose A r (precompose B e P).
Lemma round_to A B r e P v :
  lconv (LAppV (round A B r e P) v) (LAppV P (runmap e (runmap r v))).
Proof. eapply LC_Trans;apply precompose_beta. Qed.

Definition pred_entails A R P Q := PAllV A (PAllV A
  (app2 (lift_vl (lift_vl R)) (var_vl 1) (var_vl 0) ⇒
   LAppV (lift_vl (lift_vl P)) (var_vl 1) ⇒ LAppV (lift_vl (lift_vl Q)) (var_vl 0))).
Lemma pred_entails_apply Γ Δ Φ A R P Q x y :
  Γ ⨾ Δ ⨾ Φ ⊩₀ pred_entails A R P Q -> Γ ⊢Fv x:A -> Γ ⊢Fv y:A ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ app2 R x y -> Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV P x -> Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV Q y.
Proof.
  intros D X Y E H. pose proof (two_elimination _ _ _ _ _ _ _ _ D X Y) as I.
  change (Γ ⨾ Δ ⨾ Φ ⊩₀ app2 (sub2 (lift_vl (lift_vl R)) x y) x y ⇒
    LAppV (sub2 (lift_vl (lift_vl P)) x y) x ⇒ LAppV (sub2 (lift_vl (lift_vl Q)) x y) y) in I.
  rewrite !sub2_weak in I. eapply F_ImpE; [eapply F_ImpE;[exact I|exact E]|exact H].
Qed.

(* Every predicate respecting the kernel of r is invariant under e(r x).
   We prove the stronger cross-argument claim needed to quantify over such
   predicates at higher logical types. *)
Lemma round_forward Γ Δ Φ A B r e P x y :
  arrow A B r -> arrow B A e -> Γ ⊢Fv x:A -> Γ ⊢Fv y:A ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ section B e r -> Γ ⨾ Δ ⨾ Φ ⊩₀ respects A (ker A B r) P ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ app2 (ker A B r) x y ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV (round A B r e P) x -> Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV P y.
Proof.
  intros R E X Y S Res XY Q.
  assert (rx : Γ ⊢Fv runmap r x:B) by (eapply runmap_typed;eassumption).
  assert (erx : Γ ⊢Fv runmap e (runmap r x):A) by (eapply runmap_typed;eassumption).
  eapply respects_apply;[exact Res|exact erx|exact Y| |eapply F_Conv;[exact Q|apply round_to]].
  eapply F_Conv;[|apply LC_Sym,ker_beta].
  eapply native_transitivity.
  - eapply runmap_typed;eassumption.
  - eapply section_elim;[exact S|exact rx].
  - eapply F_Conv;[exact XY|apply ker_beta].
Qed.

Lemma round_reverse Γ Δ Φ A B r e P x y :
  arrow A B r -> arrow B A e -> Γ ⊢Fv x:A -> Γ ⊢Fv y:A ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ section B e r -> Γ ⨾ Δ ⨾ Φ ⊩₀ respects A (ker A B r) P ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ app2 (ker A B r) x y ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV P x -> Γ ⨾ Δ ⨾ Φ ⊩₀ LAppV (round A B r e P) y.
Proof.
  intros R E X Y S Res XY Q.
  assert (ry : Γ ⊢Fv runmap r y:B) by (eapply runmap_typed;eassumption).
  assert (ery : Γ ⊢Fv runmap e (runmap r y):A) by (eapply runmap_typed;eassumption).
  eapply F_Conv; [|apply LC_Sym,round_to].
  eapply respects_apply;[exact Res|exact X|exact ery| |exact Q].
  eapply F_Conv;[|apply LC_Sym,ker_beta].
  eapply native_transitivity.
  - eapply runmap_typed;eassumption.
  - eapply F_Conv;[exact XY|apply ker_beta].
  - eapply native_symmetry;[eapply runmap_typed;eassumption|].
    eapply section_elim;[exact S|exact ry].
Qed.
Print Assumptions round_forward.
Print Assumptions round_reverse.

Lemma lift_respects A R P :
  lift_vl (respects A R P) = respects A (lift_vl R) (lift_vl P).
Proof.
  unfold respects,lift_vl,app2;cbn [ren_ltm]. rewrite rinstId'_vty,!renRen_ltm. repeat first [reflexivity|solve [apply extRen_ltm;intros;reflexivity]|progress f_equal].
  apply rinstId'_vty.
Qed.
Lemma lift_round A B r e P : lift_vl (round A B r e P) = round A B r e (lift_vl P).
Proof. unfold round;rewrite !lift_precompose;reflexivity. Qed.

Ltac old_hyp := apply F_Hyp; cbn [map];
  repeat first [left; rewrite ?lift_respects,?lift_ker,?lift_section; reflexivity |right].

Theorem round_factors Γ Δ Φ A B r e P :
  arrow A B r -> arrow B A e ->
  (Γ ⨾ Δ ⨾ Φ ⊩₀ section B e r ⇒ respects A (ker A B r) P ⇒
    pred_entails A (ker A B r) (round A B r e P) P) /\
  (Γ ⨾ Δ ⨾ Φ ⊩₀ section B e r ⇒ respects A (ker A B r) P ⇒
    pred_entails A (ker A B r) P (round A B r e P)).
Proof.
  intros R E. split; apply F_ImpI,F_ImpI,F_AllVI,F_AllVI,F_ImpI,F_ImpI.
  - rewrite !lift_round,!lift_ker. eapply (round_forward _ _ _ A B r e _ (var_vl 1) (var_vl 0));
      [exact R|exact E|apply T_Var;reflexivity|apply T_Var;reflexivity|old_hyp|old_hyp|old_hyp|old_hyp].
  - rewrite !lift_round,!lift_ker. eapply (round_reverse _ _ _ A B r e _ (var_vl 1) (var_vl 0));
      [exact R|exact E|apply T_Var;reflexivity|apply T_Var;reflexivity|old_hyp|old_hyp|old_hyp|old_hyp].
Qed.

Definition predicates_agree A R H :=
  PAllL (pred A) (PAllL (pred A)
    (pred_entails A (lift_ltm (lift_ltm R)) (var_ltm 1) (var_ltm 0) ⇒
     pred_entails A (lift_ltm (lift_ltm R)) (var_ltm 0) (var_ltm 1) ⇒
     LAppL (lift_ltm (lift_ltm H)) (var_ltm 1) ⇒ LAppL (lift_ltm (lift_ltm H)) (var_ltm 0))).

Definition private_predicates A B r H :=
  PAllL (pred B) (LAppL (lift_ltm H) (precompose A r (var_ltm 0))).
Definition public_predicates A B r H :=
  all_predicates A (ker A B r) (LAppL (lift_ltm H) (var_ltm 0)).

Lemma map_pred_typed Γ Δ A B r P :
  arrow A B r -> A::Γ ⨾ Δ ⊢ₗF lift_vl P : pred B ->
  Γ ⨾ Δ ⊢ₗF precompose A r P : pred A.
Proof.
  intros R Typed. apply FL_LamV; eapply FL_AppV.
  - exact Typed.
  - eapply runmap_typed;[exact R|apply T_Var;reflexivity].
Qed.

Definition logsub l := subst_ltm var_vty var_cty var_vl l.
Lemma logsub_1 p q : logsub (scons p var_ltm) (lift_ltm q) = q.
Proof. apply inst_lift_ltm. Qed.
Lemma logsub_l2 p q t : logsub (scons q (scons p var_ltm)) (lift_ltm (lift_ltm t)) = t.
Proof. unfold logsub,lift_ltm;rewrite !renSubst_ltm;apply idSubst_ltm;intros;reflexivity. Qed.

Lemma logsub_entails l A R P Q :
  logsub l (pred_entails A R P Q) =
  pred_entails A (logsub l R) (logsub l P) (logsub l Q).
Proof.
  unfold logsub,pred_entails,lift_vl,app2. cbn [subst_ltm ren_ltm].
  rewrite !instId'_vty,!renSubst_ltm,!substRen_ltm.
  repeat first [reflexivity | solve [apply ext_ltm; intros i; cbn;unfold_ups;unfold funcomp;
    cbn;rewrite ?renRen_ltm;reflexivity] | progress f_equal].
Qed.

Lemma logsub_ker l A B r : logsub l (ker A B r) = ker A B r.
Proof.
  unfold logsub,ker;cbn [subst_ltm]. rewrite !instId'_vty.
  repeat first [reflexivity|solve [apply idSubst_vl;intros [|[|i]];reflexivity]|progress f_equal].
Qed.
Lemma logsub_precompose l A r P :
  logsub l (precompose A r P) = precompose A r (logsub l P).
Proof.
  unfold logsub,precompose,lift_vl. cbn [subst_ltm]. rewrite instId'_vty,renSubst_ltm,substRen_ltm.
  repeat first [reflexivity|solve [apply ext_ltm;intros i;reflexivity]
    |solve [apply idSubst_vl;intros [|i];reflexivity]|progress f_equal].
Qed.

Lemma double_logical_elim Γ Δ Φ S T body p q :
  Γ ⨾ Δ ⨾ Φ ⊩₀ PAllL S (PAllL T body) ->
  Γ ⨾ Δ ⊢ₗF p:S -> Γ ⨾ Δ ⊢ₗF q:T ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ logsub (scons q (scons p var_ltm)) body.
Proof.
  intros E PT QT. pose proof (F_AllLE _ _ _ _ _ _ _ E PT) as U.
  unfold instP_ltm in U. cbn [subst_ltm] in U. rewrite instId'_lty in U.
  pose proof (F_AllLE _ _ _ _ _ _ _ U QT) as D.
  unfold instP_ltm in D. rewrite substSubst_ltm in D. unfold logsub.
  match type of D with fderiv _ _ _ _ ?k =>
   replace (subst_ltm var_vty var_cty var_vl (scons q (scons p var_ltm)) body) with k;[exact D|] end.
  apply ext_ltm;intros [|i];cbn;unfold_ups;unfold funcomp;cbn;try reflexivity.
  apply inst_lift_ltm.
Qed.

Lemma higher_extensionality Γ Δ Φ A R H P Q :
  Γ ⨾ Δ ⨾ Φ ⊩₀ predicates_agree A R H ->
  Γ ⨾ Δ ⊢ₗF P:pred A -> Γ ⨾ Δ ⊢ₗF Q:pred A ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ pred_entails A R P Q ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ pred_entails A R Q P ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ LAppL H P ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ LAppL H Q.
Proof.
  intros D TP TQ PQ QP HP. pose proof (double_logical_elim _ _ _ _ _ _ _ _ D TP TQ) as U.
  set (s := scons Q (scons P var_ltm)).
  change (Γ ⨾ Δ ⨾ Φ ⊩₀ logsub s (pred_entails A (lift_ltm (lift_ltm R)) (var_ltm 1) (var_ltm 0)) ⇒
    logsub s (pred_entails A (lift_ltm (lift_ltm R)) (var_ltm 0) (var_ltm 1)) ⇒
    LAppL (logsub s (lift_ltm (lift_ltm H))) P ⇒ LAppL (logsub s (lift_ltm (lift_ltm H))) Q) in U.
  unfold s in U. rewrite !logsub_entails,!logsub_l2 in U.
  eapply F_ImpE;[eapply F_ImpE; [eapply F_ImpE;[exact U|exact PQ]|exact QP]|exact HP].
Qed.

Lemma private_predicate_elim Γ Δ Φ A B r H P :
  Γ ⨾ Δ ⨾ Φ ⊩₀ private_predicates A B r H ->
  Γ ⨾ Δ ⊢ₗF P : pred B ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ LAppL H (precompose A r P).
Proof.
  intros D Tp. pose proof (F_AllLE _ _ _ _ _ _ _ D Tp) as U.
  change (Γ ⨾ Δ ⨾ Φ ⊩₀ LAppL (logsub (scons P var_ltm) (lift_ltm H))
    (logsub (scons P var_ltm) (precompose A r (var_ltm 0)))) in U.
  rewrite logsub_1, logsub_precompose in U. exact U.
Qed.

Lemma quantified_representative A B r e Γ Δ Φ H P :
  arrow A B r -> arrow B A e ->
  Γ ⨾ Δ ⊢ₗF P : pred A ->
  B::Γ ⨾ Δ ⊢ₗF lift_vl P:pred A ->
  B::A::Γ ⨾ Δ ⊢ₗF lift_vl (lift_vl P):pred A ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ section B e r ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ respects A (ker A B r) P ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ predicates_agree A (ker A B r) H ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ private_predicates A B r H ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ LAppL H P.
Proof.
  intros R E T0 T1 T2 S Res Higher All.
  assert (Tpriv : Γ ⨾ Δ ⊢ₗF precompose B e P:pred B) by
    (eapply map_pred_typed;eassumption).
  assert (Tpub : Γ ⨾ Δ ⊢ₗF round A B r e P:pred A).
  { eapply map_pred_typed; [exact R|]. rewrite lift_precompose.
    eapply map_pred_typed;eassumption. }
  eapply higher_extensionality;[exact Higher|exact Tpub|exact T0| | |].
  - eapply F_ImpE;[eapply F_ImpE;[apply (proj1 (round_factors _ _ _ _ _ _ _ _ R E))|exact S]|exact Res].
  - eapply F_ImpE;[eapply F_ImpE;[apply (proj2 (round_factors _ _ _ _ _ _ _ _ R E))|exact S]|exact Res].
  - eapply private_predicate_elim;[exact All|exact Tpriv].
Qed.

(* The assumption of extensionality is a hypothesis about the variable
   H:(A -> Prop) -> Prop, the higher-order analogue of a respectful P. *)
Lemma public_predicate_intro A B r e Φ :
  arrow A B r -> arrow B A e ->
  [] ⨾ [LArrL (pred A) LProp] ⨾ Φ ⊩₀
    section B e r ⇒ predicates_agree A (ker A B r) (var_ltm 0) ⇒
    private_predicates A B r (var_ltm 0) ⇒ public_predicates A B r (var_ltm 0).
Proof.
  intros R E. apply F_ImpI,F_ImpI,F_ImpI,F_AllLI,F_ImpI.
  eapply (quantified_representative A B r e _ _ _ (var_ltm 1) (var_ltm 0));
    [exact R|exact E|apply FL_Var;reflexivity|apply FL_Var;reflexivity|apply FL_Var;reflexivity| | | |].
  all: apply F_Hyp; cbn [map].
  - right;right;right;left. unfold section,lift_ltm;cbn [ren_ltm].
    rewrite !rinstId'_vty,!runmap_ren;reflexivity.
  - left. unfold ker,lift_ltm;cbn [ren_ltm];rewrite !rinstId'_vty,!runmap_ren;reflexivity.
  - right;right;left.
    unfold predicates_agree,pred_entails,ker,app2,lift_vl,lift_ltm,lift_vln,pred.
    cbn [ren_ltm ren_lty ren_vl]. repeat rewrite ?rinstId'_vty,?runmap_ren.
    reflexivity.
  - right;left. unfold private_predicates,precompose,lift_ltm,lift_vl,pred.
    cbn [ren_ltm ren_lty ren_vl]. rewrite !rinstId'_vty,runmap_ren;reflexivity.
Qed.
Print Assumptions public_predicate_intro.

Lemma any_private_predicate_respects Γ Δ Φ A B r P :
  B::A::A::Γ ⨾ Δ ⊢ₗF lift_vl (lift_vl (lift_vl P)) : pred B ->
  Γ ⨾ Δ ⨾ Φ ⊩₀ respects A (ker A B r) (precompose A r P).
Proof.
  intro typed. unfold respects. rewrite !lift_ker,!lift_precompose.
  apply F_AllVI,F_AllVI,F_ImpI,F_ImpI. eapply F_Conv;[|apply LC_Sym,precompose_beta].
  eapply predicate_congruence.
  - eapply FL_AppV;[exact typed|apply T_Var;reflexivity].
  - eapply F_Conv;[apply F_Hyp;right;left;reflexivity|apply ker_beta].
  - eapply F_Conv;[apply F_Hyp;left;reflexivity|apply precompose_beta].
Qed.

Lemma private_predicate_intro A B r Φ :
  arrow A B r ->
  [] ⨾ [LArrL (pred A) LProp] ⨾ Φ ⊩₀
    public_predicates A B r (var_ltm 0) ⇒ private_predicates A B r (var_ltm 0).
Proof.
  intros R. apply F_ImpI,F_AllLI.
  set (P:=precompose A r (var_ltm 0)).
  set (hs:=map lift_ltm (public_predicates A B r (var_ltm 0)::Φ)).
  assert (D : [] ⨾ [pred B;LArrL (pred A) LProp] ⨾ hs ⊩₀ public_predicates A B r (var_ltm 1)).
  { apply F_Hyp;left. unfold public_predicates,all_predicates,respects,ker,app2,lift_ltm,lift_vl,pred.
    cbn [ren_ltm ren_lty ren_vl]. repeat rewrite ?rinstId'_vty,?runmap_ren. reflexivity. }
  assert (T : [] ⨾ [pred B;LArrL (pred A) LProp] ⊢ₗF P:pred A).
  { eapply map_pred_typed; [exact R|apply FL_Var;reflexivity]. }
  pose proof (all_predicates_elim _ _ _ _ _ _ P D T (any_private_predicate_respects [] [pred B;LArrL (pred A) LProp] hs A B r (var_ltm 0) ltac:(apply FL_Var;reflexivity))) as E.
  exact E.
Qed.
Print Assumptions private_predicate_intro.
