(* A public Boolean key, then a polymorphic program which may allocate or
   compare keys.  The term language and its native observations are FPL's. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv OblTests.
From Revive.FreshParam.Codex.Bridge Require Import TTSound WrapperSubst.
Import ListNotations.

Definition X := var_vty 0.
Definition read_type := TAllV (TArr (TCase X) (TArr X TObs)).
Definition generate_type := TAllV (TArr (TU (TArr (TCase X) TObs)) TObs).
Definition public := [TCase TBool].
Definition reader := TLamV (Lam (TCase X) (Lam X
  (RecOSum (var_vl 2) (VInj (var_vl 1) (var_vl 0)) (Halt (var_vl 0)) (Halt VFls)))).
Definition generator := TLamV (Lam (TU (TArr (TCase X) TObs))
  (New X (App (Force (var_vl 1)) (var_vl 0)))).

Lemma reader_typed : FPL ∣ [] ∣ public ⊢c reader : read_type.
Proof.
  apply T_TLamV,T_Lam; [done|]. apply T_Lam; [done|].
  eapply T_RecOSum with (A:=TBool); [done|apply T_Var;done| |apply T_Halt,T_Var;done|apply T_Halt,T_False].
  eapply T_Inj with (A:=X); [done|apply T_Var;done|apply T_Var;done].
Qed.
Lemma generator_typed : FPL ∣ [] ∣ public ⊢c generator : generate_type.
Proof.
  apply T_TLamV,T_Lam; [done|]. apply T_New; [done|].
  eapply T_App with (A:=TCase X); [apply T_Force,T_Var;done|apply T_Var;done].
Qed.

Section model.
Context `{fplG Σ}.
Definition boolean : @VR Σ := iV TBool δ0.
Definition total : @VR Σ := λ _, True%I.
Definition boxed (R : @VR Σ) : @VR Σ := λ p, (□ R p)%I.

(* Both appearances of a captured source variable occupy the same syntactic
   position, but their closures must supply a pair related at its declared type. *)
Lemma public_environment δ ζ ξ a b :
  val ζ 0 = VName a → val ξ 0 = VName b →
  named a b boolean ⊢ G true public δ (val ζ) (val ξ).
Proof.
  intros Hz Hx. iIntros "#ab !>" ([|[|i]] A HA); try discriminate.
  injection HA as <-. iExists a,b. rewrite Hz Hx. by iFrame "#".
Qed.

Definition call_read M A c x := App (App (TAppV M A) (VName c)) x.
Lemma reader_at_public (δ : @kenv Σ) ζ ξ a b :
  val ζ 0 = VName a → val ξ 0 = VName b →
  named a b boolean -∗
  □ ∀ A A' (R : @VR Σ) c d x y, named c d (boxed R) -∗ □ R (x,y) -∗
    OE (call_read (comp ζ reader) A c x) (call_read (comp ξ reader) A' d y).
Proof.
  intros Hz Hx. iIntros "#ab !>" (A A' R c d x y) "#cd #xy".
  iPoseProof (ttfund_c _ _ _ reader_typed $! δ ζ ξ with "[]") as "#H".
  { by iApply (public_environment _ _ _ _ _ Hz Hx with "ab"). }
  iApply ("H" $! [TAppVCtx A;AppCtx (VName c);AppCtx x]
                 [TAppVCtx A';AppCtx (VName d);AppCtx y] with "[]").
  iExists A,A',R,[AppCtx (VName c);AppCtx x],[AppCtx (VName d);AppCtx y].
  iSplit; [done|]. iExists (VName c),(VName d),[AppCtx x],[AppCtx y].
  iSplit; [done|]. iSplit. { iExists c,d. by iFrame "#". }
  iExists x,y,[],[]. iSplit; [done|]. iSplit. { iModIntro. iExact "xy". } done.
Qed.

(* A continuation is quantified over every pair certified for its declared
   input relation.  In particular it must accept a newly allocated pair. *)
Lemma generator_at_public (δ : @kenv Σ) ζ ξ a b :
  val ζ 0 = VName a → val ξ 0 = VName b →
  named a b boolean -∗
  □ ∀ A A' (R : @VR Σ) k l,
    (□ ∀ c d, named c d (boxed R) -∗
       □ OE (App k (VName c)) (App l (VName d))) -∗
    OE (App (TAppV (comp ζ generator) A) (VThunk k))
       (App (TAppV (comp ξ generator) A') (VThunk l)).
Proof.
  intros Hz Hx. iIntros "#ab !>" (A A' R k l) "#kl".
  iPoseProof (ttfund_c _ _ _ generator_typed $! δ ζ ξ with "[]") as "#H".
  { by iApply (public_environment _ _ _ _ _ Hz Hx with "ab"). }
  iApply ("H" $! [TAppVCtx A;AppCtx (VThunk k)] [TAppVCtx A';AppCtx (VThunk l)] with "[]").
  iExists A,A',R,[AppCtx (VThunk k)],[AppCtx (VThunk l)]. iSplit; [done|].
  iExists (VThunk k),(VThunk l),[],[]. iSplit; [done|]. iSplit; [|done].
  iExists k,l. iSplit; [done|]. iIntros "!>" (s t) "Hst".
  iDestruct "Hst" as (v w u u' Eq) "[Hvw %Hu]".
  iDestruct "Hvw" as (c d He) "#cd". injection He as -> ->.
  injection Hu as -> ->. injection Eq as -> ->. iApply ("kl" with "cd").
Qed.

(* Relabelling a key preserves the world only for equivalent payload
   predicates.  This is checked by agreement at the saved predicate. *)
Lemma incompatible_capture c d b :
  named c d total -∗ named c b boolean -∗ ▷ False.
Proof.
  iDestruct 1 as (g) "(#B1 & #P1 & #S1)".
  iDestruct 1 as (h) "(#B2 & #P2 & #S2)".
  iDestruct (gset_bij_own_elem_agree with "B1 B2") as %Hag.
  assert (d=b) as <- by (apply Hag;reflexivity).
  iDestruct (ghost_map_elem_agree with "P1 P2") as %<-.
  iDestruct (saved_pred_agree _ _ _ total boolean (VTru,VFls) with "S1 S2") as "#He".
  iNext. iAssert (boolean (VTru,VFls)) as "%Hb". { iRewrite -"He". done. }
  destruct Hb as [[_ Hb]|[Hb _]]; discriminate.
Qed.
End model.

(* A universal substitution rule cannot choose a fresh abstract left key
   as a captured public Boolean key, even when it may choose any right key.
   Establish actual consistency of the needed two allocations by adequacy. *)
Theorem no_unilateral_public_substitution :
  ¬ (∀ Σ (HG : fplG Σ) a b c d,
      @named Σ HG a b boolean -∗ named c d total -∗ ∃ e, named c e boolean).
Proof.
  intros H.
  set (yes := New TBool (New TBool (Force (VThunk (Halt VTru))))).
  set (no := New TBool (New TBool (Halt VFls))).
  assert (Hbad : ∀ Σ (HG : fplG Σ), ⊢ @OE Σ HG yes no).
  { intros Σ HG. iApply (OE_new_spine [] [] boolean). iIntros (a b) "#old".
    iApply (OE_new_spine [] [] total). iIntros (c d) "#fresh".
    iDestruct (H _ _ _ _ _ _ with "old fresh") as (e) "#rebinding".
    iPoseProof (incompatible_capture with "fresh rebinding") as "Hlater".
    iApply (OE_expand_step _ (Halt VTru)); [intros;apply S_Force|].
    iNext. by iExFalso. }
  assert (Hy : halts yes VTru) by (eexists; unfold yes; run).
  assert (Hn : halts no VFls) by (eexists; unfold no; run).
  pose proof (proj1 (OE_outcome _ _ Hbad) _ Hy) as Ht.
  discriminate (halts_det _ _ _ Ht Hn).
Qed.

Print Assumptions reader_at_public.
Print Assumptions generator_at_public.
Print Assumptions no_unilateral_public_substitution.
