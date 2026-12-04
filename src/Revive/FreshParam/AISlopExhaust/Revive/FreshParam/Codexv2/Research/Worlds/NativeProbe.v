(* Exact agreement between the actual native TT relation and contextual
   equivalence at an ordinary polymorphic interface. The quantified programs
   are arbitrary native inhabitants, including ones using fresh allocation.
   Native logical probes at this interface may carry arbitrary raw values. *)
From Stdlib Require Import List Lia.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre adequacy.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import TTSound WrapperSubst.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import NativeEquality.
Import ListNotations.

(* An unconditional native observation starts in arbitrary heaps. The ghost
   correspondence can start empty since the entailment has no premises. *)
Lemma operational_OE m n :proof_observation m n ->forall s t o,reached s m o ->reached t n o.
Proof.
 intros O s t.
 assert (Had:adequate NotStuck m s (fun x _=>witnesses t n x)).
 { apply (wp_adequacy_gen HasLc fplΣ fpl_lang NotStuck m s (witnesses t n)).
   intros Hinv κs.
   iMod (ghost_var_alloc ([]:list vty)) as (γS) "[S T]".
   iMod (gset_bij_own_alloc_empty (A:=nat)(B:=nat)) as (γB) "B".
   iMod (ghost_map_alloc_empty (K:=nat*nat)(V:=gname)) as (γM) "M".
   pose (HG:=FplG fplΣ Hinv _ _ _ _ γS γB γM).
   iModIntro;iExists (fun h _=>@sinterp fplΣ HG h),(fun _=>True%I).
   iSplitL "T B M".
   - iExists [],∅,∅;iFrame;iPureIntro;split;[set_solver|].
     intros nm [g E];rewrite lookup_empty in E;discriminate.
   - iApply (O fplΣ HG $! [] t with "[%] S");apply Nat.le_0_l. }
 intros [[|]|] [h End].
 - destruct (adequate_result _ _ _ _ Had [] h (TVHalt VTru) (steps_erased _ _ _ _ End))
      as (h' & y & P & [[E _]|(b & E & -> & _)]);[discriminate|].
   injection E as <-;exists h';exact P.
 - destruct (adequate_result _ _ _ _ Had [] h (TVHalt VFls) (steps_erased _ _ _ _ End))
      as (h' & y & P & [[E _]|(b & E & -> & _)]);[discriminate|].
   injection E as <-;exists h';exact P.
 - destruct (adequate_result _ _ _ _ Had [] h TVErr (steps_erased _ _ _ _ End))
      as (h' & y & P & [[_ ->]|(b & E & _)]);[exists h';exact P|discriminate].
Qed.

Definition poly:=TAllV(TArr(var_vty 0)TObs).
Definition call m A v:=App(TAppV m A)v.
Definition ident:=Close var_vty var_cty var_vl.
Lemma identical m:comp ident m=m.
Proof. unfold ident,comp;apply instId'_cm. Qed.

Lemma sample m :FPL ∣ [] ∣ [] ⊢c m:poly ->
 forall ζ ξ A B v w,proof_observation (call(comp ζ m)A v) (call(comp ξ m)B w).
Proof.
 intros T ζ ξ A B v w Σ HG.
 iPoseProof (ttfund_c [] m poly T) as "F".
 set (δ:=@KEnv Σ (fun _ _=>False%I) (fun _ _=>False%I)).
 iSpecialize ("F" $! δ ζ ξ with "[]");[iIntros "!>" ([|i] ? E);discriminate|].
 iEval (rewrite tC_allV_raw) in "F".
 iSpecialize ("F" $! A B (fun _=>True%I)).
 iEval (rewrite tC_arr) in "F".
 iSpecialize ("F" $! v w with "[]");[done|].
 iApply ("F" $! [] [] with "[]");done.
Qed.

Definition probe_context:= CAppL (CTAppV CHole TBool) VTru.
Lemma probe_context_typed:ctx_typed FPL probe_context [] poly.
Proof.
 apply CT_AppL with (A:=TBool);[|apply T_True].
 apply (CT_TAppV _ _ _ _ TBool _ (TArr (var_vty 0) TObs));[exact I|constructor].
Qed.

Lemma probe_inclusion m n :FPL ∣ [] ∣ [] ⊢c m:poly ->FPL ∣ [] ∣ [] ⊢c n:poly ->
 (forall s o,reached s (call m TBool VTru) o->reached s (call n TBool VTru) o)->
 forall Σ (HG:fplG Σ),⊢qC true [] m n poly.
Proof.
 intros M N Include Σ HG;iIntros "!>" (δ ζ ξ) "_";rewrite tC_allV_raw.
 iIntros "!>" (A B R);rewrite tC_arr.
 iIntros "!>" (v w) "_". iIntros "!>" (l r) "%E". change ((l,r)=([],[])) in E;injection E as -> ->.
 iApply (OE_mono_right _ (call (comp ident m) TBool VTru) _).
 - intros h o E;rewrite identical in E.
   apply (operational_OE _ _ (sample n N ident ξ TBool B VTru w) h h o).
   rewrite identical;apply Include,E.
 - iApply (sample m M ζ ident A TBool v VTru).
Qed.
Theorem polymorphic_identity_extension m n:
 FPL ∣ [] ∣ [] ⊢c m:poly ->FPL ∣ [] ∣ [] ⊢c n:poly ->
 (ctx_equiv FPL [] m n poly <->
 (forall Σ (HG:fplG Σ),⊢qC true [] m n poly) /\ (forall Σ (HG:fplG Σ),⊢qC true [] n m poly)).
Proof.
 intros M N;split.
 - intro Eq;split;apply probe_inclusion;try assumption.
   + intros s o;apply (contextual_closing_heap [] poly m n probe_context Eq probe_context_typed).
   + intros s o;apply (contextual_closing_heap [] poly n m probe_context (ctx_equiv_sym _ _ _ _ _ Eq) probe_context_typed).
 - intros [L R];apply native_sound;assumption.
Qed.
Print Assumptions polymorphic_identity_extension.
