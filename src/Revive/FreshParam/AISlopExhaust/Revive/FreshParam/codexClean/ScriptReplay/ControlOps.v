(* Undelimited control in the semantic realizer language. A captured
   continuation accepts a thunk, discards the caller's entire stack and
   forces that thunk under the captured stack. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam.codexClean.ScriptReplay Require Export Realizers.
Import ListNotations.

Fixpoint plug (k : list uv) (m : uc) : uc :=
  match k with [] => m | v :: k => plug k (UApp m v) end.

Definition escape (k : list uv) :=
  UThunk (ULam (UAbort (plug (map (ren_uv shift) k) (UForce (var_uv 0))))).

Inductive transfer : list uv -> uc -> uc -> Prop :=
| take_stack k m : transfer k (UCatch m) (plug k (usubst1 m (escape k)))
| discard_stack k m : transfer k (UAbort m) m
| under_app k m v n : transfer (v::k) m n -> transfer k (UApp m v) n.

Lemma transfer_deterministic k m n : transfer k m n -> forall n', transfer k m n' -> n=n'.
Proof. induction 1; intros n' E; inversion E; subst; auto. Qed.

Lemma transfer_excludes_pure k m n : transfer k m n -> forall n', ~ m ⤳ n'.
Proof.
  induction 1; intros n' E; inversion E; subst; eauto.
  all: try solve [match goal with H : transfer _ (ULam _) _ |- _ => inversion H end | match goal with H : transfer _ UErr _ |- _ => inversion H end].
  exact (IHtransfer _ H3).
Qed.

Lemma terminal_no_transfer k m : uterm m -> forall n, ~ transfer k m n.
Proof. intros H n E; inversion H; subst; inversion E. Qed.

Lemma transfer_plug k h m n : transfer (k++h) m n -> transfer h (plug k m) n.
Proof. revert m; induction k; intros m E; cbn in *; auto using under_app. Qed.

Lemma transfer_at k m n : transfer k m n -> transfer [] (plug k m) n.
Proof. rewrite <- (app_nil_r k) at 1. apply transfer_plug. Qed.

(* A finite external script chooses branches throughout a run, including
   across continuation transfers. An exhausted script takes the left branch. *)
Definition advance (s : list bool) := tl s.
Definition select {A : Type} (s : list bool) (l r : A) := if hd false s then r else l.
Inductive choose (s : list bool) : list uv -> uc -> uc -> Prop :=
| choose_head k l r : choose s k (UChoose l r) (plug k (select s l r))
| choose_under k m v n : choose s (v::k) m n -> choose s k (UApp m v) n.

Lemma choose_deterministic s k m n : choose s k m n -> forall p, choose s k m p -> n=p.
Proof. induction 1; intros p D; inversion D; subst; auto. Qed.
Lemma choose_excludes_pure s k m n : choose s k m n -> forall p, ~ m ⤳ p.
Proof.
  induction 1; intros p E; inversion E; subst; eauto.
  all: try solve [match goal with H : choose _ _ (ULam _) _ |- _ => inversion H end | match goal with H : choose _ _ UErr _ |- _ => inversion H end].
  exact (IHchoose _ H3).
Qed.
Lemma choose_excludes_transfer s k m n : choose s k m n -> forall h p, ~ transfer h m p.
Proof. induction 1; intros h p E; inversion E; subst. eapply IHchoose; eassumption. Qed.
Lemma terminal_no_choice s k m : uterm m -> forall n, ~ choose s k m n.
Proof. intros H n E; inversion H; subst; inversion E. Qed.
Lemma choice_plug s k h m n : choose s (k++h) m n -> choose s h (plug k m) n.
Proof. revert m; induction k; intros m E; cbn in *; auto using choose_under. Qed.
Lemma choice_at s k m n : choose s k m n -> choose s [] (plug k m) n.
Proof. rewrite <- (app_nil_r k) at 1. apply choice_plug. Qed.

Inductive execution : nat -> list bool -> uc -> uc -> Prop :=
| done s m : uterm m -> execution 0 s m m
| pure t s m n o : m ⤳ n -> execution t s n o -> execution (S t) s m o
| jump t s m n o : transfer [] m n -> execution t s n o -> execution (S t) s m o
| consume t s m n o : choose s [] m n -> execution t (advance s) n o -> execution (S t) s m o.
Definition observes s m o := exists t, execution t s m o.
Definition outcome m (o : list bool * uc) := observes (fst o) m (snd o).

Lemma pure_prefix m n : m ⤳ n -> forall o, outcome m o <-> outcome n o.
Proof.
  intros E [s o]. split.
  - intros [t H]; inversion H; subst.
    + exfalso; eapply uterm_no_step; eassumption.
    + match goal with A : m ⤳ ?m' |- _ => replace n with m' by (eapply ustep_det; eassumption) end; eexists; eassumption.
    + exfalso; eapply transfer_excludes_pure; eassumption.
    + exfalso; eapply choose_excludes_pure; eassumption.
  - intros [t H]; exists (S t); eapply pure; eassumption.
Qed.
Lemma pure_prefixes m n : m ⤳* n -> forall o, outcome m o <-> outcome n o.
Proof. induction 1; intro o; [reflexivity|rewrite (pure_prefix _ _ H); auto]. Qed.
Lemma jump_prefix m n : transfer [] m n -> forall o, outcome m o <-> outcome n o.
Proof.
  intros E [s o]. split.
  - intros [t H]; inversion H; subst.
    + exfalso; eapply terminal_no_transfer; eassumption.
    + exfalso; eapply transfer_excludes_pure; eassumption.
    + match goal with A : transfer [] m ?m' |- _ => replace n with m' by (eapply transfer_deterministic; eassumption) end; eexists; eassumption.
    + exfalso; eapply choose_excludes_transfer; eassumption.
  - intros [t H]; exists (S t); eapply jump; eassumption.
Qed.
Lemma choose_prefix s m n : choose s [] m n -> forall o, observes s m o <-> observes (advance s) n o.
Proof.
  intros E o. split.
  - intros [t H]; inversion H; subst.
    + exfalso; eapply terminal_no_choice; eassumption.
    + exfalso; eapply choose_excludes_pure; eassumption.
    + exfalso; eapply choose_excludes_transfer; eassumption.
    + match goal with A : choose s [] m ?m' |- _ => replace n with m' by (eapply choose_deterministic; eassumption) end; eexists; eassumption.
  - intros [t H]; exists (S t); eapply consume; eassumption.
Qed.
Lemma no_divergent_outcome m o : udiv m -> ~ outcome m o.
Proof.
  intros D [t E]. induction E.
  - destruct (D _ (USt_refl _)) as [? step]. eapply uterm_no_step; eassumption.
  - apply IHE. apply (udiv_step _ _ H), D.
  - destruct (D _ (USt_refl _)) as [? step]. eapply transfer_excludes_pure; eassumption.
  - destruct (D _ (USt_refl _)) as [? step]. eapply choose_excludes_pure; eassumption.
Qed.
Lemma outcome_unique s m o : observes s m o -> forall o', observes s m o' -> o=o'.
Proof.
  intros [t E]. induction E; intros o' F.
  - destruct F as [r F]; inversion F; subst; [reflexivity|exfalso; eapply uterm_no_step|exfalso; eapply terminal_no_transfer|exfalso; eapply terminal_no_choice]; eassumption.
  - apply IHE, (pure_prefix _ _ H (s,o')), F.
  - apply IHE, (jump_prefix _ _ H (s,o')), F.
  - apply IHE, (choose_prefix _ _ _ H), F.
Qed.

Lemma subst_plug σ k m : subst_uc σ (plug k m) = plug (map (subst_uv σ) k) (subst_uc σ m).
Proof. revert m. induction k; intros m; cbn; auto. Qed.

Lemma escape_beta k m : usubst1 (UAbort (plug (map (ren_uv shift) k) (UForce (var_uv 0)))) (UThunk m) =
  UAbort (plug k (UForce (UThunk m))).
Proof.
  unfold usubst1. cbn. rewrite subst_plug, map_map. f_equal. f_equal.
  rewrite <- (map_id k) at 2. apply map_ext. intro v.
  asimpl. reflexivity.
Qed.
