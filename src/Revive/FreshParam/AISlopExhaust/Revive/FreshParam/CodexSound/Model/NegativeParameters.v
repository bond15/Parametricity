(* Ground observations include errors and divergence through ordinary native
   contextual equivalence. A function with an abstract argument cannot be
   called when that argument's relation is empty. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codex.Bridge Require Import TTSound WrapperSubst.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import NativeProbe NativeEquality.
Import ListNotations.

Inductive guard :=
| parameter
| left_field (g:guard) (other:vty)
| right_field (other:vty) (g:guard).
Fixpoint argument g :=
  match g with
  | parameter => var_vty 0
  | left_field g other => TProd (argument g) other
  | right_field other g => TProd other (argument g)
  end.
Inductive shape :=
| bit
| callback (g:guard) (result:cty)
| both (left right:shape).
Fixpoint domain s :=
  match s with
  | bit => TBool
  | callback g B => TU (TArr (argument g) B)
  | both l r => TProd (domain l) (domain r)
  end.
Definition interface s := TAllV (TArr (domain s) TObs).

(* A representative keeps the observable Booleans; the callback body can
   be arbitrary. Instantiate the polymorphic type at Bool in a public test. *)
Inductive profile : shape -> vl -> vl -> Prop :=
| prof_true : profile bit VTru VTru
| prof_false : profile bit VFls VFls
| prof_thunk g B m : profile (callback g B) (VThunk m)
    (VThunk (Lam (subst_vty (scons TBool var_vty) var_cty (argument g)) Err))
| prof_pair l r u v x y : profile l u x -> profile r v y ->
    profile (both l r) (VPair u v) (VPair x y).

Lemma representative_typed s v z : profile s v z ->
 FPL ∣ [] ∣ [] ⊢v z : subst_vty (scons TBool var_vty) var_cty (domain s).
Proof.
 induction 1;subst;simpl.
 - constructor.
 - constructor.
 - apply T_Thunk,T_Lam;[exact I|apply T_Err;exact I].
 - constructor;assumption.
Qed.

Section relation.
Context `{fplG Σ}.
Definition empty : @VR Σ := fun _ => False%I.
Lemma requires_argument g δ v w :
 tV true (argument g) (kconsV empty δ) (v,w) ⊢ False.
Proof.
 revert v w;induction g as [|g IH A|A g IH];intros v w;simpl.
 - iIntros "#F";iExact "F".
 - iDestruct 1 as (a b c d E) "[H _]";iApply (IH with "H").
 - iDestruct 1 as (a b c d E) "[_ H]";iApply (IH with "H").
Qed.

Lemma read_profile s δ v w : tV true (domain s) δ (v,w) ⊢
 ⌜exists z,profile s v z /\ profile s w z⌝.
Proof.
 revert v w;induction s as [|g B|l IHl r IHr];intros v w;simpl.
 - iDestruct 1 as %[[-> ->]|[-> ->]];iPureIntro;[exists VTru|exists VFls];split;constructor;reflexivity.
 - iDestruct 1 as (m n E) "_";injection E as -> ->;iPureIntro.
   eexists;split;apply prof_thunk;reflexivity.
 - iDestruct 1 as (a b c d E) "[Hl Hr]";injection E as -> ->.
   iDestruct (IHl with "Hl") as %(x & X & X').
   iDestruct (IHr with "Hr") as %(y & Y & Y').
   iPureIntro;exists (VPair x y);split;eapply prof_pair;eauto.
Qed.

Lemma common_profile s v w z δ : profile s v z -> profile s w z ->
 ⊢ tV true (domain s) (kconsV empty δ) (v,w).
Proof.
 intros V;revert w. induction V;subst;intros w W;inversion W;subst;try discriminate.
 - iPureIntro;cbn;auto.
 - iPureIntro;cbn;auto.
 - iExists _,_;iSplit;[done|]. iIntros "!>" (l r) "K".
   iDestruct "K" as (v1 v2 l' r' E) "[H _]".
   iExFalso;iApply (requires_argument with "H").
 - iExists _,_,_,_;iSplit;[done|];iSplit;[iApply IHV1|iApply IHV2];done.
Qed.
End relation.

Lemma representative_refl s v z : profile s v z -> profile s z z.
Proof. induction 1;subst;[constructor|constructor|eapply prof_thunk|eapply prof_pair];eauto. Qed.

Lemma sample s m : FPL ∣ [] ∣ [] ⊢c m:interface s ->
 forall ζ ξ A B v w z, profile s v z -> profile s w z ->
 proof_observation (call(comp ζ m)A v) (call(comp ξ m)B w).
Proof.
 intros T ζ ξ A B v w z V W Σ HG.
 iPoseProof (ttfund_c [] m (interface s) T) as "F".
 set (δ:=@KEnv Σ (fun _ _=>False%I) (fun _ _=>False%I)).
 iSpecialize ("F" $! δ ζ ξ with "[]");[iIntros "!>" ([|i] ? E);discriminate|].
 iEval (rewrite tC_allV_raw) in "F".
 iSpecialize ("F" $! A B empty). iEval (rewrite tC_arr) in "F".
 iSpecialize ("F" $! v w with "[]");[iApply (common_profile s v w z δ V W)|].
 iApply ("F" $! [] [] with "[]");done.
Qed.

Definition probe z := CAppL (CTAppV CHole TBool) z.
Lemma probe_typed s v z : profile s v z -> ctx_typed FPL (probe z) [] (interface s).
Proof.
 intro P;eapply CT_AppL;[|exact (representative_typed s v z P)].
 apply (CT_TAppV _ _ _ _ TBool _ (TArr (domain s) TObs));[exact I|constructor].
Qed.

Theorem probe_inclusion s m n :
 FPL ∣ [] ∣ [] ⊢c m:interface s -> FPL ∣ [] ∣ [] ⊢c n:interface s ->
 (forall v z, profile s v z -> forall h o,
    reached h (call m TBool z) o -> reached h (call n TBool z) o) ->
 forall Σ (HG:fplG Σ), ⊢ qC true [] m n (interface s).
Proof.
 intros M N Include Σ HG;iIntros "!>" (δ ζ ξ) "_";rewrite tC_allV_raw.
 iIntros "!>" (A B R);rewrite tC_arr;iIntros "!>" (v w) "#V".
 iDestruct (read_profile with "V") as %(z & V & W).
 pose proof (representative_refl _ _ _ V) as Z.
 iIntros "!>" (l r) "%E";change ((l,r)=([],[])) in E;injection E as -> ->.
 iApply (OE_mono_right _ (call (comp ident m) TBool z) _).
 - intros h o E;rewrite identical in E.
   apply (operational_OE _ _ (sample s n N ident ξ TBool B z w z Z W) h h o).
   rewrite identical;apply (Include v z V),E.
 - iApply (sample s m M ζ ident A TBool v z z V Z).
Qed.

Theorem polymorphic_identity_extension s m n :
 FPL ∣ [] ∣ [] ⊢c m:interface s -> FPL ∣ [] ∣ [] ⊢c n:interface s ->
 (ctx_equiv FPL [] m n (interface s) <->
  (forall Σ (HG:fplG Σ),⊢ qC true [] m n (interface s)) /\
  (forall Σ (HG:fplG Σ),⊢ qC true [] n m (interface s))).
Proof.
 intros M N;split.
 - intro E;split;apply probe_inclusion;try assumption;intros v z P h o.
   + apply (contextual_closing_heap _ _ _ _ _ E (probe_typed s v z P)).
   + apply (contextual_closing_heap _ _ _ _ _ (ctx_equiv_sym _ _ _ _ _ E) (probe_typed s v z P)).
 - intros [L R];apply native_sound;assumption.
Qed.
Print Assumptions polymorphic_identity_extension.

(* An ordinary mathematical reading of the paper's forall/arrow/U clauses.
   The relations supplied at the other fields and callback results may be
   arbitrary. No closure properties of those relations enter the proof. *)
Definition value_relation := vl -> vl -> Prop.
Definition computation_relation := cm -> cm -> Prop.
Definition observes m n :=
 forall h o, reached h m o <-> reached h n o.

Fixpoint guarded_relation g (R:value_relation) (extra:vty->value_relation) (u v:vl) : Prop :=
 match g with
 | parameter => R u v
 | left_field g A => exists x a y b,
      u=VPair x a /\ v=VPair y b /\ guarded_relation g R extra x y /\ extra A a b
 | right_field A g => exists a x b y,
      u=VPair a x /\ v=VPair b y /\ extra A a b /\ guarded_relation g R extra x y
 end.

Fixpoint values s (R:value_relation) extra (result:cty->computation_relation) (u v:vl) : Prop :=
 match s with
 | bit => (u=VTru /\ v=VTru) \/ (u=VFls /\ v=VFls)
 | callback g B => exists f k, u=VThunk f /\ v=VThunk k /\
     forall x y, guarded_relation g R extra x y -> result B (App f x) (App k y)
 | both l r => exists a b c d, u=VPair a b /\ v=VPair c d /\
     values l R extra result a c /\ values r R extra result b d
 end.

Lemma no_guard g extra u v : ~guarded_relation g (fun _ _=>False) extra u v.
Proof.
 revert u v;induction g;intros u v;cbn.
 - tauto.
 - intros (?&?&?&?&_&_&H&_);eapply IHg;eassumption.
 - intros (?&?&?&?&_&_&_&H);eapply IHg;eassumption.
Qed.
Lemma values_profile s R extra result v w : values s R extra result v w ->
 exists z,profile s v z /\ profile s w z.
Proof.
 revert v w;induction s as [|g B|l IHl r IHr];intros v w E;cbn in E.
 - destruct E as [[-> ->]|[-> ->]];[exists VTru|exists VFls];split;constructor.
 - destruct E as (m & n & -> & -> & _);eexists;split;eapply prof_thunk.
 - destruct E as (a & b & c & d & -> & -> & L & K).
   destruct (IHl a c L) as (x & X & X');destruct (IHr b d K) as (y & Y & Y').
   exists (VPair x y);split;constructor;assumption.
Qed.
Lemma profiles_empty s v z : profile s v z -> forall w,
 profile s w z -> forall extra result,values s (fun _ _=>False) extra result v w.
Proof.
 induction 1;intros w W extra result;inversion W;subst;cbn.
 - left;auto.
 - right;auto.
 - do 2 eexists;split;[reflexivity|];split;[reflexivity|].
   intros a b K;exfalso;exact (no_guard _ _ _ _ K).
 - do 4 eexists;repeat split;[eapply IHprofile1|eapply IHprofile2];eassumption.
Qed.

Definition forall_formula s
 (extra:vty->vty->value_relation->vty->value_relation)
 (result:vty->vty->value_relation->cty->computation_relation) m n :=
 forall A C R v w, values s R (extra A C R) (result A C R) v w ->
 observes (call m A v) (call n C w).

Theorem reading_identity_extension s extra result m n :
 FPL ∣ [] ∣ [] ⊢c m:interface s -> FPL ∣ [] ∣ [] ⊢c n:interface s ->
 (ctx_equiv FPL [] m n (interface s) <-> forall_formula s extra result m n).
Proof.
 intros M N;split.
 - intros E A C R v w H.
   destruct (values_profile _ _ _ _ _ _ H) as (z & V & W).
   pose proof (representative_refl _ _ _ V) as Z.
   pose proof (contextual_closing_heap _ _ _ _ _ E (probe_typed s v z V)) as I.
   intros h o;specialize (I h o);change (reached h (call m TBool z) o <-> reached h (call n TBool z) o) in I.
   split;intro O.
   + pose proof (operational_OE _ _ (sample s m M ident ident A TBool v z z V Z) h h o) as L.
     pose proof (operational_OE _ _ (sample s n N ident ident TBool C z w z Z W) h h o) as T.
     rewrite !identical in L,T;apply T,I,L,O.
   + pose proof (operational_OE _ _ (sample s n N ident ident C TBool w z z W Z) h h o) as L.
     pose proof (operational_OE _ _ (sample s m M ident ident TBool A z v z Z V) h h o) as T.
     rewrite !identical in L,T;apply T,I,L,O.
 - intro F;apply (proj2 (polymorphic_identity_extension s m n M N)).
   split;apply probe_inclusion;try assumption;intros v z V h o.
   all: pose proof (representative_refl _ _ _ V) as Z;
     apply (F TBool TBool (fun _ _=>False) z z (profiles_empty s z z Z z Z _ _) h o).
Qed.

(* Fully expanded case with no uninterpreted type constructors. *)
Definition single := callback parameter TObs.
Theorem callback_identity_extension m n :
 FPL ∣ [] ∣ [] ⊢c m:interface single -> FPL ∣ [] ∣ [] ⊢c n:interface single ->
 (ctx_equiv FPL [] m n (interface single) <->
   forall A C (R:value_relation) f k,
     (forall x y,R x y -> observes (App f x) (App k y)) ->
     observes (call m A (VThunk f)) (call n C (VThunk k))).
Proof.
 intros M N;rewrite (reading_identity_extension single
    (fun _ _ _ _ _ _=>False) (fun _ _ _ _=>observes) m n M N).
 split.
 - intros F A C R f k H;apply (F A C R);exists f,k;auto.
 - intros F A C R v w (f&k&->&->&H);apply (F A C R),H.
Qed.
Print Assumptions reading_identity_extension.
Print Assumptions callback_identity_extension.
