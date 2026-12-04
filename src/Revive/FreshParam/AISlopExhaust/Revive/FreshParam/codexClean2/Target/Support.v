(* An installed key is a closed value. Replacing the name table away from
   the labels of a term preserves its interpretation, including under binders. *)
From Stdlib Require Import List Lia PeanoNat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Erase.
From Revive.FreshParam.codexClean.Logic.State Require Export Occurrences.
From Revive.FreshParam.codexClean2.Target Require Export Encoding.
Import ListNotations.

Definition agree_on (keys : list nat) (f g : nat -> uv) :=
  forall p, In p keys -> f p = g p.
Lemma agree_left l r f g : agree_on (l ++ r) f g -> agree_on l f g.
Proof. intros H p Hp. apply H, in_or_app. auto. Qed.
Lemma agree_right l r f g : agree_on (l ++ r) f g -> agree_on r f g.
Proof. intros H p Hp. apply H, in_or_app. auto. Qed.

Lemma names_ext alloc f g :
  (forall v, agree_on (labelsV v) f g -> value alloc f v = value alloc g v) /\
  (forall m, agree_on (labelsC m) f g -> computation alloc f m = computation alloc g m).
Proof.
  apply vl_cm_ind; cbn [value computation indexed_value indexed_computation labelsV labelsC]; intros;
    first [reflexivity|solve [auto]|solve [f_equal; eauto 5 using agree_left, agree_right]
           |apply H; now left].
Qed.

Lemma no_surface_names :
  (forall H G v A, FPL ∣ H ∣ G ⊢v v : A -> H = [] -> labelsV v = []) /\
  (forall H G m B, FPL ∣ H ∣ G ⊢c m : B -> H = [] -> labelsC m = []).
Proof.
  apply typed_ind; intros; subst; cbn [labelsV labelsC];
    repeat match goal with H : [] = [] -> _ = [] |- _ => rewrite (H eq_refl) end;
    try reflexivity; try (destruct n; discriminate).
  all: auto.
Qed.
Fixpoint scopedV d x := match x with
 | var_vl i => i<d | VPair v w | VInj v w => scopedV d v /\ scopedV d w
 | VThunk m => scopedC d m | _ => True end
with scopedC d m := match m with
 | Force v | Halt v => scopedV d v | Lam _ m | New _ m | Fix _ m => scopedC (S d) m
 | TLamV m | TLamC m | TAppV m _ | TAppC m _ => scopedC d m
 | App m v => scopedC d m /\ scopedV d v | RecB v m n => scopedV d v /\ scopedC d m /\ scopedC d n
 | RecProd v m => scopedV d v /\ scopedC (S(S d)) m
 | RecOSum a p m n => scopedV d a /\ scopedV d p /\ scopedC (S d) m /\ scopedC d n | Err => True end.
Lemma typed_support L :
 (forall S G v A, L ∣ S ∣ G ⊢v v:A -> scopedV (length G) v) /\
 (forall S G m B, L ∣ S ∣ G ⊢c m:B -> scopedC (length G) m).
Proof. apply typed_ind;cbn;intros;unfold shiftV,shiftC in *;rewrite ?length_map in *;try tauto. apply nth_error_Some;congruence. Qed.
Definition fixes d (e:nat->uv) := forall i, i<d -> e i=var_uv i.
Lemma fixes_up d e : fixes d e -> fixes (S d) (up_uv_uv e).
Proof. intros H [|i] I;[reflexivity|];unfold up_uv_uv,funcomp,scons;cbn;rewrite H by lia;reflexivity. Qed.

Lemma scope_interpretation alloc f : closedV alloc -> (forall i, closedV (f i)) ->
  (forall v d σ, scopedV d v -> fixes d σ -> subst_uv σ (value alloc f v) = value alloc f v) /\
  (forall m d σ, scopedC d m -> fixes d σ ->
     subst_uc σ (computation alloc f m) = computation alloc f m).
Proof.
  intros A F. apply vl_cm_ind; intros; cbn [scopedV scopedC] in *;
    cbn [value computation indexed_value indexed_computation subst_uv subst_uc]; rewrite ?packet_sub, ?request_sub, ?(fresh_sub _ A);
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    first [reflexivity|apply F|solve [auto]|f_equal; solve [eauto using fixes_up]].
Qed.

Lemma closed_value alloc f v : closedV alloc -> (forall i, closedV (f i)) ->
  scopedV 0 v -> closedV (value alloc f v).
Proof. intros A F V σ. apply (proj1 (scope_interpretation _ _ A F) _ 0); [exact V|intros i H; lia]. Qed.
Lemma closed_comp alloc f m : closedV alloc -> (forall i, closedV (f i)) ->
  scopedC 0 m -> closedC (computation alloc f m).
Proof. intros A F M σ. apply (proj2 (scope_interpretation _ _ A F) _ 0); [exact M|intros i H; lia]. Qed.

From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Logic.State Require Import Coordinates.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Machine Traces.

Lemma fixes_labels_v f v : same_on f id (labelsV v) -> atomsV f v = v.
Proof. intro H; rewrite <- (proj1 atoms_id v) at 2. apply (proj1 (atoms_on f id)), H. Qed.
Lemma fixes_labels_c f m : same_on f id (labelsC m) -> atomsC f m = m.
Proof. intro H; rewrite <- (proj2 atoms_id m) at 2. apply (proj2 (atoms_on f id)), H. Qed.

Lemma support_by_renaming ks m :
  (forall f, same_on f id ks -> atomsC f m = m) -> incl (labelsC m) ks.
Proof.
  intros H i Hi. destruct (in_dec Nat.eq_dec i ks) as [E|E]; [exact E|].
  set (f := update id i (S i)).
  assert (F : same_on f id ks) by (intros j Hj; apply update_other; congruence).
  pose proof (proj1 (in_labelsC m i) Hi f (H f F)) as changed.
  unfold f in changed. rewrite update_same in changed. lia.
Qed.

Lemma labels_subst_one m v : incl (labelsC (vsubst1 m v)) (labelsC m ++ labelsV v).
Proof.
  apply support_by_renaming. intros f F. rewrite atoms_vsubst1.
  rewrite (fixes_labels_c f m) by (eapply same_on_left; exact F).
  rewrite (fixes_labels_v f v) by (eapply same_on_right; exact F). reflexivity.
Qed.

Lemma labels_ordinary m n : ordinary m n -> incl (labelsC n) (labelsC m).
Proof.
  intro step. apply support_by_renaming. intros f F.
  pose proof (ordinary_under f _ _ step []) as renamed.
  rewrite (fixes_labels_c _ _ F) in renamed.
  exact (proj2 (step_det _ _ _ _ renamed _ _ (proj1 step))).
Qed.

Lemma scope_atoms f :
  (forall v d, scopedV d (atomsV f v) <-> scopedV d v) /\
  (forall m d, scopedC d (atomsC f m) <-> scopedC d m).
Proof. apply vl_cm_ind; cbn [scopedV scopedC atomsV atomsC]; firstorder. Qed.

Lemma closed_client alloc f b : closedV alloc -> (forall i, closedV (f i)) ->
  scopedC 1 b -> closedV (UThunk (ULam (computation alloc f b))).
Proof. intros A F B. exact (closed_value alloc f (VThunk (Lam TBool b)) A F B). Qed.
