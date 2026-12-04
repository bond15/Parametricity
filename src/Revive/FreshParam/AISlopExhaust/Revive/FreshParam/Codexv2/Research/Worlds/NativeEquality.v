(* For typed closing observers, ordinary FPL contextual equivalence lifts
   back INTO the native Iris observational relation OE. This does not require
   finite worlds, saved-predicate approximants, or a backtranslation. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import TTSound.
From Revive.FreshParam.Codex.Operational Require Import Approximants FreshStacks.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Observation.
Import ListNotations.

Lemma transfer_witness h p q:
 (forall o,reached h p o ->reached h q o)->forall x,witnesses h p x->witnesses h q x.
Proof.
 intros H x (h' & y & T & [[-> ->]|(b & -> & -> & [-> | ->])]).
 - destruct (H error (ex_intro _ _ T)) as [u E];exists u,TVErr;split;[exact E|left;auto].
 - destruct (H (boolean true) (ex_intro _ _ T)) as [u E];exists u,(TVHalt VTru);split;[exact E|right;exists VTru;auto].
 - destruct (H (boolean false) (ex_intro _ _ T)) as [u E];exists u,(TVHalt VFls);split;[exact E|right;exists VFls;auto].
Qed.
Lemma OE_mono_right `{fplG Σ} p q r :
 (forall h o,reached h q o->reached h r o)->OE p q ⊢ OE p r.
Proof.
 intros Inclusion;iIntros "Q" (ρ s E) "Hs".
 iApply (wp_wand with "[Q Hs]");[iApply ("Q" with "[%] Hs");exact E|].
 iIntros (x) "%O";iPureIntro;exact (transfer_witness s q r (Inclusion s) x O).
Qed.

Lemma contextual_closing_heap Γ B m n C :
 ctx_equiv FPL Γ m n B ->ctx_typed FPL C Γ B ->
 forall h o,reached h (cplug C m) o <->reached h (cplug C n) o.
Proof.
 intros Eq T h o.
 assert (K:FPL ∣ h ∣ [TU TObs] ⊢c Force (var_vl 0):TObs) by (apply T_Force,T_Var;reflexivity).
 pose proof (contextual_at_heap _ _ _ _ h TObs C (Force(var_vl 0)) Eq (conj T K) o) as H.
 pose proof (fun p=>head_prefix h (test (Force (var_vl 0)) p) h p
   (St_step _ _ _ _ _ _ (S_Force h p) (St_refl h p)) o) as P.
 now rewrite !P in H.
Qed.
Lemma lift_contextual `{fplG Σ} Γ B m n C :
 ctx_equiv FPL Γ m n B ->ctx_typed FPL C Γ B -> ⊢ OE (cplug C m) (cplug C n).
Proof.
 intros E T;iApply OE_mono_right;[intros h o;apply (contextual_closing_heap _ _ _ _ _ E T)|].
 iApply (TTSound.observation Γ m m B C);[apply ttfund_c,(proj1 E)|exact T].
Qed.

Theorem contextual_iff_native_observers Γ B m n:
 FPL ∣ [] ∣ Γ ⊢c m:B->FPL ∣ [] ∣ Γ ⊢c n:B->
 (ctx_equiv FPL Γ m n B <->
  forall C,ctx_typed FPL C Γ B -> forall Σ (HG:fplG Σ),
  (⊢ @OE Σ HG (cplug C m) (cplug C n)) /\ (⊢ @OE Σ HG (cplug C n) (cplug C m))).
Proof.
 intros M N;split.
 - intros E C T Σ HG;split;apply (lift_contextual Γ B);try exact T;[exact E|apply ctx_equiv_sym,E].
 - intro H;split;[exact M|split;[exact N|]];intros C T.
   pose proof (OE_outcome _ _ (fun Σ HG=>proj1 (H C T Σ HG))) as [L Le].
   pose proof (OE_outcome _ _ (fun Σ HG=>proj2 (H C T Σ HG))) as [R Re].
   split;[intro b;split;[apply L|apply R]|split;[apply Le|apply Re]].
Qed.
Print Assumptions contextual_iff_native_observers.

(* The two observers may also have different interfaces, different closing
   contexts, and unrelated initial stores. Reify each heap test at its own
   endpoint and use the same native OE, in each direction. *)
From Stdlib Require Import Lia.
From Revive.FreshParam.Codex.Logic.Worlds Require Import Testing Staging Support.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import AnswerRelations.

Lemma closed_ground_store p :
 FPL ∣ [] ∣ [] ⊢c p:TObs->forall h o,reached [] p o <-> reached h p o.
Proof.
 intro T.
 pose proof (proj2 fpl_support _ _ _ _ T [] var_vty var_cty var_vl ltac:(lia)
    ltac:(intros i Hi;cbn in Hi;lia)) as Sup.
 rewrite (idSubst_cm _ _ _ (fun i=>eq_refl) (fun i=>eq_refl) (fun i=>eq_refl)) in Sup.
 intros h o;pose proof (garbage [] h p (Nat.le_0_l _) Sup) as G;
 destruct o as [[|]|];[apply (G yes)|apply (G no)|apply (G Replay.error)].
Qed.
Definition proof_observation p q:=forall Σ (HG:fplG Σ),⊢ @OE Σ HG p q.
Lemma directed_ground p q :
 FPL ∣ [] ∣ [] ⊢c p:TObs ->FPL ∣ [] ∣ [] ⊢c q:TObs ->
 (proof_observation p q <-> forall o,reached [] p o->reached [] q o).
Proof.
 intros P Q;split.
 - intro E;destruct (OE_outcome p q E) as [B X];intros [[|]|];[apply B|apply B|exact X].
 - intros H Σ HG;iApply (OE_mono_right p p q).
   + intros h o E;apply (closed_ground_store _ Q),H;apply (closed_ground_store _ P h o),E.
   + iApply (TTSound.observation [] p p TObs CHole);[apply ttfund_c,P|constructor].
Qed.
Definition realize {P:interface}(k:observer P)(m:cm) :=
 cplug (install (closed_result P k) (store k) (body k)) (cplug (closure k) m).
Lemma realize_typed P (k:observer P) m :typed P m->FPL ∣ [] ∣ [] ⊢c realize k m:TObs.
Proof.
 intro M;destruct (well_typed P k) as [T K].
 apply (proj1 (plug_typed _ _ _ _ (proj1 (plug_typed _ _ _ _ M) _ _ _ T))),install_typed,K.
Qed.
Lemma realize_observes P (k:observer P) m o :reached [] (realize k m) o <-> sees k m o.
Proof. apply head_prefix,install_steps. Qed.

Theorem paired_native_observers P Q (k:observer P)(l:observer Q) m n:
 typed P m->typed Q n->
 (passes k l m n <-> proof_observation (realize k m) (realize l n) /\
                       proof_observation (realize l n) (realize k m)).
Proof.
 intros M N.
 rewrite (directed_ground _ _ (realize_typed _ k _ M) (realize_typed _ l _ N)).
 rewrite (directed_ground _ _ (realize_typed _ l _ N) (realize_typed _ k _ M)).
 unfold passes;split.
 - intros E;split;intros o;rewrite !realize_observes;apply E.
 - intros [L R] o;specialize (L o);specialize (R o);rewrite !realize_observes in L,R;tauto.
Qed.
Print Assumptions paired_native_observers.
