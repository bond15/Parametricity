(* A world-indexed double orthogonal on typed native strict stacks.
   Higher-type elimination is quantified pullback along a strict spine.
   In the presence of future worlds a private binder uses a new branch
   at every future heap, where its two freshly allocated addresses live. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests Safety.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Operational Require Import Approximants FreshStacks.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import Private.
Import ListNotations.
Section model.
Context {label:Type}.
Local Notation W := (world label).
Local Notation rel := (family label).
Local Notation later := (future label).
Local Notation L := (left_heap label).
Local Notation R := (right_heap label).
Lemma compose w u z : later w u -> later u z -> later w z.
Proof. intros H Z;revert w H;induction Z;intros v E;[exact E|apply grow,IHZ,E]. Qed.
Lemma stores w u : later w u ->
 (exists suffix,L u=L w++suffix) /\ (exists suffix,R u=R w++suffix).
Proof.
 induction 1;[split;exists [];now rewrite app_nil_r|].
 destruct IHfuture as [[l Hl] [k Hr]].
 split;[exists (l++[A])|exists (k++[B])];cbn;rewrite ?Hl,?Hr,app_assoc;reflexivity.
Qed.
Lemma stack_grows h k B : stack_at h B k -> forall tail,stack_at (h++tail) B k.
Proof. induction 1;intros;econstructor;eauto;apply (proj1 (typed_store FPL));assumption. Qed.
Lemma dual_grows P w u k l : later w u -> dual label P w k l -> dual label P u k l.
Proof. intros U H z Z;apply H,(compose w u z U Z). Qed.
Definition persistent (P:rel) := forall w u,later w u -> forall m n,P w m n -> P u m n.
Definition closure B C (P:rel) : rel := fun w m n=>
 forall u,later w u -> forall k l,stack_at (L u) B k -> stack_at (R u) C l ->
 dual label P u k l -> agrees label u k l m n.
Definition admissible B C (P:rel) := persistent P /\ forall w m n,closure B C P w m n -> P w m n.
Lemma closure_persists B C P : persistent (closure B C P).
Proof. intros w u U m n H z Z;apply H,(compose w u z U Z). Qed.
Lemma embeds B C P : persistent P -> forall w m n,P w m n -> closure B C P w m n.
Proof. intros H w m n M u U k l K J D;apply (D u (now label u) m n (H w u U m n M)). Qed.
Theorem idempotent B C P : admissible B C (closure B C P).
Proof.
 split;[apply closure_persists|]. intros w m n H u U k l K J V.
 apply (H u U k l K J). intros z Z p q X. destruct (stores u z Z) as [[i I][j Jj]].
 apply (X z (now label z) k l);[rewrite I;apply stack_grows,K|rewrite Jj;apply stack_grows,J|apply (dual_grows _ _ _ _ _ Z V)].
Qed.
Theorem fresh_bind B C P : admissible B C P -> forall w A A' r m n,
 (forall u,later w u -> P (push label u A A' r) (branch m (L u)) (branch n (R u))) ->
 P w (New A m) (New A' n).
Proof.
 intros [_ H] w A A' r m n T;apply H;intros u U k l K J V o.
 rewrite (head_prefix _ _ _ _ (stack_steps k _ _ _ _ (St_step _ _ _ _ _ _ (S_New (L u) A m) (St_refl _ _))) o),
 (head_prefix _ _ _ _ (stack_steps l _ _ _ _ (St_step _ _ _ _ _ _ (S_New (R u) A' n) (St_refl _ _))) o).
 apply (V _ (grow label u u A A' r (now label u)) _ _ (T u U) o).
Qed.
Theorem church B C P : admissible B C P -> forall w A A' r k l,
 (forall u,later w u -> forall i j, registered label u A A' r i j ->
    P u (apply_callback k (VName i)) (apply_callback l (VName j))) ->
 P w (invoke (generator A) B k) (invoke (generator A') C l).
Proof.
 intros [_ H] w A A' r k l T;apply H;intros u U s t S Tt V o.
 rewrite (head_prefix _ _ _ _ (stack_steps s _ _ _ _ (generator_run (L u) A B k)) o),
         (head_prefix _ _ _ _ (stack_steps t _ _ _ _ (generator_run (R u) A' C l)) o).
 apply (V _ (grow label u u A A' r (now label u)) _ _
  (T _ (grow label _ _ A A' r U) _ _ (push_registers label u A A' r)) o).
Qed.
Lemma stack_compatible k : compatible (apply_stack k).
Proof.
 induction k as [|f k IH];intros b p q H;[exact H|apply IH];destruct f;cbn;constructor;auto;apply (proj1 (ap_refl b)).
Qed.
Theorem limits B C P : admissible B C P -> forall w xs ys m n,
 (forall u,later w u -> limit (L u) xs m) -> (forall u,later w u -> limit (R u) ys n) ->
 (forall i,P w (xs i) (ys i)) -> P w m n.
Proof.
 intros [G A] w xs ys m n X Y T;apply A;intros u U k l K J V o.
 rewrite (X u U _ (stack_compatible k) o),(Y u U _ (stack_compatible l) o).
 split;intros [i E];exists i;apply (V u (now label u) _ _ (G w u U _ _ (T i)) o),E.
Qed.
Lemma stack_err k w : steps w (apply_stack k Err) w Err.
Proof.
 induction k as [|f k IH];[constructor|].
 destruct f;cbn;eapply St_step;[apply stack_step;constructor|exact IH|apply stack_step;constructor|exact IH|apply stack_step;constructor|exact IH].
Qed.
Theorem error B C P : admissible B C P -> forall w,P w Err Err.
Proof.
 intros [_ A] w;apply A;intros u U k l K J D o.
 rewrite (head_prefix _ _ _ _ (stack_err k (L u)) o),(head_prefix _ _ _ _ (stack_err l (R u)) o).
 split;intros [h E];destruct (to_path _ _ _ _ E) as [i T];
   pose proof (terminal_path_eq _ _ _ _ _ Te_Err T) as X;
   [exists (R u)|exists (L u)];rewrite <-X;constructor.
Qed.
Lemma loop_missing h B k o : ~reached h (apply_stack k (loop B)) o.
Proof.
 set (x:=apply_stack k (loop B));set (y:=apply_stack k (Force (VThunk (loop B)))).
 assert (S:step h x h y) by (apply stack_step;exact (S_Fix h B (Force (var_vl 0)))).
 assert (T:step h y h x) by (apply stack_step,S_Force).
 assert (D:terminal (final o)) by (destruct o as [[|]|];constructor).
 intros [z E];destruct (closed_cycle _ _ _ S T _ _ _ _ E eq_refl (or_introl eq_refl)) as [H|H].
 - rewrite H in D;exact (terminal_no_step _ _ _ _ D S).
 - rewrite H in D;exact (terminal_no_step _ _ _ _ D T).
Qed.
Theorem bottom B C P : admissible B C P -> forall w,P w (loop B) (loop C).
Proof.
 intros [_ A] w;apply A;intros u U k l K J H o;split;intros X;exfalso;eapply loop_missing;exact X.
Qed.
Theorem fixed_points B C P : admissible B C P -> forall w p q,
 (forall m n,P w m n -> P w (vsubst1 p (VThunk m)) (vsubst1 q (VThunk n))) ->
 P w (Fix B p) (Fix C q).
Proof.
 intros Adm w p q Step. eapply (limits _ _ _ Adm);[intros;apply finite_fix|intros;apply finite_fix|].
 intro i;induction i as [|i IH];[exact (bottom B C P Adm w)|].
 destruct Adm as [G H];apply H;intros u U k l K J V o. cbn [approximate].
 rewrite (head_prefix _ _ _ _ (stack_steps k _ _ _ _ (St_step _ _ _ _ _ _ (S_Force _ _) (St_refl _ _))) o),
         (head_prefix _ _ _ _ (stack_steps l _ _ _ _ (St_step _ _ _ _ _ _ (S_Force _ _) (St_refl _ _))) o).
 apply (V u (now label u) _ _ (G w u U _ _ (Step _ _ IH)) o).
Qed.
(* A typed finite spine can be prepended to any typed result test. *)
Inductive path h : cty -> list frame -> cty -> Prop :=
| done B : path h B [] B
| arg A B v k C : FPL ∣ h ∣ [] ⊢v v:A -> path h B k C -> path h (TArr A B) (argument v::k) C
| tv A B k C : path h (vinst B A) k C -> path h (TAllV B) (value_type A::k) C
| tc B D k C : path h (cinst B D) k C -> path h (TAllC B) (comp_type D::k) C.
Lemma prepend h B f C : path h B f C -> forall k,stack_at h C k -> stack_at h B (f++k).
Proof. induction 1;intros;cbn;[assumption|econstructor|econstructor|econstructor];auto. Qed.
Lemma apply_join f k m : apply_stack (f++k) m=apply_stack k (apply_stack f m).
Proof. revert m;induction f;intros;cbn;auto. Qed.
Section eliminations.
Context {I:Type} (guard:W->I->Prop) (ls rs:I->list frame)
 (resultL resultR:I->cty) (predicate:I->rel) (B C:cty).
Definition quantified : rel := fun w m n=> forall u,later w u -> forall i,guard u i ->
 predicate i u (apply_stack (ls i) m) (apply_stack (rs i) n).
Theorem quantified_closed :
 (forall w u,later w u -> forall i,guard w i -> guard u i) ->
 (forall w i,guard w i -> path (L w) B (ls i) (resultL i) /\ path (R w) C (rs i) (resultR i)) ->
 (forall i,admissible (resultL i) (resultR i) (predicate i)) ->
 admissible B C quantified.
Proof.
 intros Guard Path Adm. split.
 - intros w u U m n Q z Z;apply Q,(compose w u z U Z).
 - intros w m n H u U i G. apply (proj2 (Adm i));intros z Z k l K J V o.
   pose proof (Guard u z Z i G) as Gz. destruct (Path z i Gz) as [P Q].
   rewrite <-!apply_join.
   apply (H z (compose w u z U Z) _ _ (prepend _ _ _ _ P k K) (prepend _ _ _ _ Q l J)).
   intros t T x y F o'. rewrite !apply_join.
   apply (V t T _ _ (F t (now label t) i (Guard z t T i Gz)) o').
Qed.
End eliminations.
End model.
Print Assumptions fresh_bind.
Print Assumptions fixed_points.
Print Assumptions quantified_closed.
