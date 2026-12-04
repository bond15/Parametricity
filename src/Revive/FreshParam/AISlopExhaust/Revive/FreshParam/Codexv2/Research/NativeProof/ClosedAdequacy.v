(* Reduction of open transfer to literal equations with no free program
   variables. A closing observer can bind type variables over its hole,
   so its closure quantifies exactly those binders before crossing it. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate PLLogic CtxEquiv.
From Revive.FreshParam.Codex Require Import Roadmap.
From Revive.FreshParam.Codex.Bridge Require Import RealizerTest ContextPath
  PathAbstraction MixedConversion OpenAdapters OpenCharacterization Reentry.
From Revive.FreshParam.Codexv2.Research.Consequence Require ModuleBoundary.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Literal.
Import ListNotations.

Definition closed_literal_adequacy : Prop :=
  forall B m n, plC B = true -> [] ⊢PLc m : B -> [] ⊢PLc n : B ->
    [] ⨾ [] ⨾ [] ⊩ PEqC B m n -> [] ⊢FPL m ≅ n : B.

Local Definition typed_equation G B m n : Prop :=
  G ⊢PLc m : B /\ G ⊢PLc n : B /\ G ⨾ [] ⨾ [] ⊩ PEqC B m n.

Local Lemma curry_equation G : forall B m n,
  Forall (fun A => plV A = true) G -> typed_equation G B m n ->
  typed_equation [] (abstract_type G B) (abstract G m) (abstract G n).
Proof.
  induction G as [|A G IH]; intros B m n pure eq; [exact eq|].
  inversion pure; subst. destruct eq as (M & N & E).
  apply IH; [assumption|]. repeat split; try (apply T_Lam; assumption).
  apply D_XiLam; [apply L_Eq; apply T_Thunk; assumption|exact E].
Qed.

Local Lemma quantify_equation bs B m n :
  typed_equation [] B m n ->
  typed_equation [] (quantify bs B) (type_close bs m) (type_close bs n).
Proof.
  intro eq. induction bs as [|[] bs IH]; [exact eq|exact IH| |];
  destruct IH as (M & N & E); cbn [quantify type_close]; repeat split.
  - apply T_TLamV, M.
  - apply T_TLamV, N.
  - apply D_XiTLamV; [apply L_Eq; apply T_Thunk; assumption|exact E].
  - apply T_TLamC, M.
  - apply T_TLamC, N.
  - apply D_XiTLamC; [apply L_Eq; apply T_Thunk; assumption|exact E].
Qed.

Local Lemma closure_type_pure G B bs :
  Forall (fun A => plV A = true) G -> plC B = true ->
  plC (quantify bs (abstract_type G B)) = true.
Proof.
  intros PG PB. enough (H : plC (abstract_type G B) = true)
    by (induction bs as [|[] bs IH]; assumption).
  revert B PB. induction PG; intros; [assumption|].
  apply IHPG. cbn. now rewrite H, PB.
Qed.

(* The same body as the native hoisted context, with its argument supplied
   as an already-closed polymorphic computation. *)
Local Definition closed_client C G B :=
  CAppR (Lam (closure_kind (cpath C) G B) (cplug C (test_body C false true G B)))
        (VCThunk CHole).

Local Lemma closed_client_typed C G B :
  Forall (fun A => plV A = true) G -> plC B = true ->
  ctx_typed FPL C (map trV G) (trC B) ->
  ctx_typed FPL (closed_client C G B) [] (quantify (cpath C) (abstract_type G B)).
Proof.
  intros PG PB CT. pose proof (hoisted_typed C false true G B PG PB CT) as H.
  unfold ctx_typed, hoisted in H. rewrite plain_map in H. inversion H; subst.
  match goal with T : FPL ∣ [] ∣ [] ⊢c Lam _ _ : _ |- _ => inversion T; subst end.
  unfold closed_client, ctx_typed. eapply CT_AppR; [eassumption|constructor;constructor].
Qed.

Local Lemma closed_client_plug C G B m :
  cplug (closed_client C G B) (close_term (cpath C) G m) =
  cplug (hoisted C false true G B) m.
Proof.
  unfold closed_client,hoisted. rewrite plain_map. cbn [cplug vplug].
  now rewrite close_hole_plug.
Qed.

Local Lemma observes_wrapper C G B m :
  Forall (fun A => plV A = true) G -> plC B = true -> G ⊢PLc m : B ->
  ctx_typed FPL C (map trV G) (trC B) ->
  same_outcome (cplug (closed_client C G B) (close_term (cpath C) G m))
               (cplug C (WG G B (trc m))).
Proof.
  intros PG PB M CT. rewrite closed_client_plug.
  pose proof (reopened_client C false true G B m PG PB) as R. rewrite plain_map in R.
  pose proof (wrapped_is_open_boundary G B m PG PB M) as W.
  eapply outcome_trans; [apply R; [exact (proj2 AlgebraAdequacy.embed_typed _ _ _ _ M)|exact CT] |
                         exact (proj2 (proj2 W) C CT)].
Qed.

Theorem wrapped_iff_closed_literal : wrapped_transfer <-> closed_literal_adequacy.
Proof.
  split.
  - intros transfer B m n PB M N E.
    exact (proj1 roadmap_iff_conservativity transfer [] B m n (Forall_nil _) PB M N E).
  - intros closed G B m n PG PB M N E.
    split; [apply trW_typed, M|split; [apply trW_typed, N|]]. intros C CT.
    pose proof (quantify_equation (cpath C) _ _ _
      (curry_equation G B m n PG (conj M (conj N E)))) as (cm & cn & ce).
    pose proof (closed _ _ _ (closure_type_pure G B (cpath C) PG PB) cm cn ce) as comparison.
    eapply outcome_trans; [apply outcome_sym; exact (observes_wrapper C G B m PG PB M CT)|].
    eapply outcome_trans; [apply (proj2 (proj2 comparison)); exact (closed_client_typed C G B PG PB CT) |
                            exact (observes_wrapper C G B n PG PB N CT)].
Qed.
Print Assumptions wrapped_iff_closed_literal.

Definition published_equation_adequacy : Prop :=
  forall G B m n, Forall (fun A => plV A = true) G -> plC B = true ->
    G ⊢PLc m : B -> G ⊢PLc n : B -> G ⨾ [] ⨾ [] ⊩ PEqC B m n ->
    map trV G ⊢FPL ModuleBoundary.publish G B m ≅ ModuleBoundary.publish G B n : trC B.

Theorem published_iff_closed_literal :
  published_equation_adequacy <-> closed_literal_adequacy.
Proof.
  rewrite <- wrapped_iff_closed_literal.
  split; intros adequate G B m n PG PB M N E;
    assert (pure : Literal.pureG G)
      by (intros i A I; apply (proj1 (Forall_forall _ _) PG), nth_error_In with (n:=i), I);
    pose proof (ModuleBoundary.paper G B m pure M) as left;
    pose proof (ModuleBoundary.paper G B n pure N) as right;
    pose proof (adequate G B m n PG PB M N E) as compared.
  - eapply ctx_equiv_trans; [apply ctx_equiv_sym, left|].
    eapply ctx_equiv_trans; [exact compared|exact right].
  - eapply ctx_equiv_trans; [exact left|].
    eapply ctx_equiv_trans; [exact compared|apply ctx_equiv_sym, right].
Qed.
Print Assumptions published_iff_closed_literal.
