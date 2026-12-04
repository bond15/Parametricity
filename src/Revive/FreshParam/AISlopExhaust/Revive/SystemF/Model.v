(* The PER model of System F. *)

From Stdlib Require Import List.
Require Import Revive.gen.unscoped.
From Revive.SystemF Require Export Erasure.

(* Def 3: a PER is a symmetric, transitive relation on untyped terms.
   Only its values matter: E(R) in Def 4 applies R to results of evaluation. *)
Record PER : Type := {
  per_rel :> utm -> utm -> Prop;
  per_sym : forall v w, per_rel v w -> per_rel w v;
  per_trans : forall u v w, per_rel u v -> per_rel v w -> per_rel u w
}.

(* dom R = { v | v R v }: the members of the type R stands for *)
Definition dom (R : PER) (v : utm) : Prop := R v v.

(* Def 4: t E(R) t' when both terminate with values related by R.
   R is any relation, so Def 5 can apply E before knowing its argument is a PER. *)
Definition E (R : utm -> utm -> Prop) (t t' : utm) : Prop :=
  exists v v', t ⇓ v /\ t' ⇓ v' /\ R v v'.

(* Lemma 2: if R is symmetric and transitive, so is E(R).
   Stated for any relation, because Lemma 3 uses it on ⟦τ⟧η before packaging a PER. *)
Lemma E_sym (R : utm -> utm -> Prop) :
  (forall v w, R v w -> R w v) ->
  forall t t', E R t t' -> E R t' t.
Proof.
  intros Hsym t t' [v [v' [Ht [Ht' Hr]]]].
  exists v', v. split; [exact Ht' | split; [exact Ht | exact (Hsym _ _ Hr)]].
Qed.

(* transitivity: the middle term t' evaluates once, so its two values agree *)
Lemma E_trans (R : utm -> utm -> Prop) :
  (forall u v w, R u v -> R v w -> R u w) ->
  forall t t' t'', E R t t' -> E R t' t'' -> E R t t''.
Proof.
  intros Htrans t t' t'' [v [v1 [Ht [Ht1 Hr1]]]] [v2 [v' [Ht2 [Ht' Hr2]]]].
  rewrite (eval_det _ _ _ Ht1 Ht2) in Hr1.
  exists v, v'. split; [exact Ht | split; [exact Ht' | exact (Htrans _ _ _ Hr1 Hr2)]].
Qed.

(* related values are related computations *)
Lemma E_val (R : utm -> utm -> Prop) v w : R v w -> uvalue v -> uvalue w -> E R v w.
Proof.
  intros Hr Hv Hw. exists v, w.
  split; [split; [apply USt_refl | exact Hv] | split; [split; [apply USt_refl | exact Hw] | exact Hr]].
Qed.

(* E is closed under running both sides forward first *)
Lemma E_expand (R : utm -> utm -> Prop) t t' u u' :
  t ↦ᵤ* t' -> u ↦ᵤ* u' -> E R t' u' -> E R t u.
Proof.
  intros Ht Hu [v [v' [[Hs Hv] [[Hs' Hv'] Hr]]]]. exists v, v'.
  split; [split; [exact (usteps_trans _ _ _ Ht Hs) | exact Hv] |
          split; [split; [exact (usteps_trans _ _ _ Hu Hs') | exact Hv'] | exact Hr]].
Qed.

(* Def 5: ⟦τ⟧η relates two untyped terms that behave alike at type τ.
   η gives a PER for each type variable; scons R η puts R in front for a new ∀-bound one.
     ⟦X⟧η     = η X
     ⟦Bool⟧η  = { (true, true), (false, false) }
     ⟦τ → σ⟧η : related input values give related outputs
     ⟦∀τ⟧η    : forcing the thunks gives related results, at every PER R for X *)
Fixpoint interp (a : ty) (η : nat -> PER) : utm -> utm -> Prop :=
  match a with
  | var_ty n => η n
  | TBool => fun v w => (v = UTru /\ w = UTru) \/ (v = UFls /\ w = UFls)
  | TArr a b => fun f g =>
      forall v w, uvalue v -> uvalue w -> interp a η v w ->
      E (interp b η) (UApp f v) (UApp g w)
  | TAll a => fun f g =>
      forall R : PER, E (interp a (scons R η)) (UApp f UTru) (UApp g UTru)
  end.

Notation "⟦ a ⟧" := (interp a).

(* Lemma 3a: ⟦τ⟧η is symmetric.
   By induction on τ, for every η, since the ∀ case extends η. *)
Lemma interp_sym a : forall η v w, ⟦ a ⟧ η v w -> ⟦ a ⟧ η w v.
Proof.
  induction a as [n | | a IHa b IHb | a IH]; intros η; cbn.
  - (* X: η X is a PER *)
    exact (per_sym (η n)).
  - (* Bool *)
    intros v w [[-> ->] | [-> ->]]; [left | right]; split; reflexivity.
  - (* τ → σ: flip the inputs, then flip the outputs *)
    intros f g H v w Hv Hw Hvw.
    exact (E_sym _ (IHb η) _ _ (H w v Hw Hv (IHa η _ _ Hvw))).
  - (* ∀τ: pointwise in the chosen PER R *)
    intros f g H R.
    exact (E_sym _ (IH (scons R η)) _ _ (H R)).
Qed.

(* Lemma 3b: ⟦τ⟧η is transitive. *)
Lemma interp_trans a : forall η u v w, ⟦ a ⟧ η u v -> ⟦ a ⟧ η v w -> ⟦ a ⟧ η u w.
Proof.
  induction a as [n | | a IHa b IHb | a IH]; intros η; cbn.
  - (* X: η X is a PER *)
    exact (per_trans (η n)).
  - (* Bool: the middle term matches on both sides *)
    intros u v w [[-> ->] | [-> ->]] [[Hv ->] | [Hv ->]];
      solve [ left; split; reflexivity | right; split; reflexivity | discriminate Hv ].
  - (* τ → σ: inputs v ~ w also give v ~ v, by Lemma 3a then transitivity *)
    intros f g h Hfg Hgh v w Hv Hw Hvw.
    pose proof (IHa η _ _ _ Hvw (interp_sym a η _ _ Hvw)) as Hvv.
    exact (E_trans _ (IHb η) _ _ _ (Hfg v v Hv Hv Hvv) (Hgh v w Hv Hw Hvw)).
  - (* ∀τ: pointwise in the chosen PER R *)
    intros f g h Hfg Hgh R.
    exact (E_trans _ (IH (scons R η)) _ _ _ (Hfg R) (Hgh R)).
Qed.

(* ⟦τ⟧η as a PER: the fundamental lemma picks R := ⟦s⟧η at a type application e [s] *)
Definition interpPER (a : ty) (η : nat -> PER) : PER := {|
  per_rel := ⟦ a ⟧ η;
  per_sym := interp_sym a η;
  per_trans := interp_trans a η
|}.

(* Lemma 4 compares interpretations under different η, so it works with
   pointwise ↔ of relations instead of equality (no extensionality axioms). *)

(* E respects pointwise ↔ *)
Lemma E_iff (R R' : utm -> utm -> Prop) t t' :
  (forall v w, R v w <-> R' v w) -> (E R t t' <-> E R' t t').
Proof.
  intros H. split; intros [v [v' [Ht [Ht' Hr]]]]; exists v, v';
    (split; [exact Ht | split; [exact Ht' | apply H; exact Hr]]).
Qed.

(* ⟦τ⟧η only depends on η pointwise *)
Lemma interp_ext a : forall η η' : nat -> PER,
  (forall n v w, η n v w <-> η' n v w) ->
  forall v w, ⟦ a ⟧ η v w <-> ⟦ a ⟧ η' v w.
Proof.
  induction a as [n | | a IHa b IHb | a IH]; intros η η' H; cbn.
  - exact (H n).
  - intros v w. apply iff_refl.
  - intros f g. split; intros Hfg v w Hv Hw Hvw;
      apply (E_iff _ _ _ _ (IHb η η' H)); apply (Hfg v w Hv Hw); apply (IHa η η' H); exact Hvw.
  - assert (HR : forall R, forall n v w, scons R η n v w <-> scons R η' n v w).
    { intros R [|n] v w; [apply iff_refl | apply H]. }
    intros f g. split; intros Hfg R;
      apply (E_iff _ _ _ _ (IH _ _ (HR R))); exact (Hfg R).
Qed.

(* Lemma 4a: ⟦τ⟨ξ⟩⟧η = ⟦τ⟧(η ∘ ξ) *)
Lemma interp_ren a : forall ξ η v w,
  ⟦ ren_ty ξ a ⟧ η v w <-> ⟦ a ⟧ (fun n => η (ξ n)) v w.
Proof.
  induction a as [n | | a IHa b IHb | a IH]; intros ξ η; cbn.
  - intros v w. apply iff_refl.
  - intros v w. apply iff_refl.
  - intros f g. split; intros Hfg v w Hv Hw Hvw;
      apply (E_iff _ _ _ _ (IHb ξ η)); apply (Hfg v w Hv Hw); apply (IHa ξ η); exact Hvw.
  - (* under the binder: (scons R η) ∘ (upRen ξ) and scons R (η ∘ ξ) agree pointwise *)
    assert (HR : forall R v w,
      ⟦ ren_ty (upRen_ty_ty ξ) a ⟧ (scons R η) v w <-> ⟦ a ⟧ (scons R (fun n => η (ξ n))) v w).
    { intros R v w. eapply iff_trans; [apply IH |].
      apply interp_ext. intros [|n] v' w'; apply iff_refl. }
    intros f g. split; intros Hfg R;
      apply (E_iff _ _ _ _ (HR R)); exact (Hfg R).
Qed.

(* Lemma 4b: ⟦τ[σ]⟧η = ⟦τ⟧(λn. ⟦σ n⟧η) *)
Lemma interp_subst a : forall σ η v w,
  ⟦ subst_ty σ a ⟧ η v w <-> ⟦ a ⟧ (fun n => interpPER (σ n) η) v w.
Proof.
  induction a as [n | | a IHa b IHb | a IH]; intros σ η; cbn.
  - intros v w. apply iff_refl.
  - intros v w. apply iff_refl.
  - intros f g. split; intros Hfg v w Hv Hw Hvw;
      apply (E_iff _ _ _ _ (IHb σ η)); apply (Hfg v w Hv Hw); apply (IHa σ η); exact Hvw.
  - (* under the binder: variable 0 means R; variable n+1 means σ n shifted past R, which is Lemma 4a *)
    assert (HR : forall R v w,
      ⟦ subst_ty (up_ty_ty σ) a ⟧ (scons R η) v w
        <-> ⟦ a ⟧ (scons R (fun n => interpPER (σ n) η)) v w).
    { intros R v w. eapply iff_trans; [apply IH |].
      apply interp_ext. intros [|n] v' w'; [apply iff_refl | apply interp_ren]. }
    intros f g. split; intros Hfg R;
      apply (E_iff _ _ _ _ (HR R)); exact (Hfg R).
Qed.

(* the special case for type application: ⟦τ[s/0]⟧η = ⟦τ⟧(⟦s⟧η · η) *)
Lemma interp_inst a s η v w :
  ⟦ ty_inst a s ⟧ η v w <-> ⟦ a ⟧ (scons (interpPER s η) η) v w.
Proof.
  eapply iff_trans; [apply interp_subst |].
  apply interp_ext. intros [|n] v' w'; apply iff_refl.
Qed.

(* Def 6: γ ⟦Γ⟧η γ' when γ and γ' map each term variable x : τ in Γ
   to values related by ⟦τ⟧η. *)
Definition interp_ctx (Γ : list ty) (η : nat -> PER) (γ γ' : nat -> utm) : Prop :=
  forall n a, nth_error Γ n = Some a ->
  uvalue (γ n) /\ uvalue (γ' n) /\ ⟦ a ⟧ η (γ n) (γ' n).

(* ---------- Hom-PERs (setoid style) ----------
   An element of a quotient is a realizer; equality of elements is the PER. *)

(* ⟦Γ⟧η is symmetric and transitive on substitutions, pointwise by Lemma 3 *)
Lemma ctx_sym Γ η γ γ' : interp_ctx Γ η γ γ' -> interp_ctx Γ η γ' γ.
Proof.
  intros H n a Hn. destruct (H n a Hn) as [Hv [Hv' Hr]].
  exact (conj Hv' (conj Hv (interp_sym a η _ _ Hr))).
Qed.

Lemma ctx_trans Γ η γ γ' γ'' :
  interp_ctx Γ η γ γ' -> interp_ctx Γ η γ' γ'' -> interp_ctx Γ η γ γ''.
Proof.
  intros H1 H2 n a Hn.
  destruct (H1 n a Hn) as [Hv [_ Hr1]]. destruct (H2 n a Hn) as [_ [Hv'' Hr2]].
  exact (conj Hv (conj Hv'' (interp_trans a η _ _ _ Hr1 Hr2))).
Qed.

(* Def 7 (hom-PER): t Hom(Γ,τ)η t' when related environments send the open
   realizers t, t' to related computations. Applying a morphism is substitution. *)
Definition hom (Γ : list ty) (η : nat -> PER) (a : ty) (t t' : utm) : Prop :=
  forall γ γ', interp_ctx Γ η γ γ' -> E (⟦ a ⟧ η) (subst_utm γ t) (subst_utm γ' t').

Lemma hom_sym Γ η a t t' : hom Γ η a t t' -> hom Γ η a t' t.
Proof.
  intros H γ γ' Hγ.
  exact (E_sym _ (interp_sym a η) _ _ (H γ' γ (ctx_sym _ _ _ _ Hγ))).
Qed.

(* transitivity: γ ~ γ'' also gives γ ~ γ, which relates t to t' *)
Lemma hom_trans Γ η a t t' t'' : hom Γ η a t t' -> hom Γ η a t' t'' -> hom Γ η a t t''.
Proof.
  intros H1 H2 γ γ'' Hγ.
  pose proof (ctx_trans _ _ _ _ _ Hγ (ctx_sym _ _ _ _ Hγ)) as Hγγ.
  exact (E_trans _ (interp_trans a η) _ _ _ (H1 γ γ Hγγ) (H2 γ γ'' Hγ)).
Qed.

Definition homPER (Γ : list ty) (η : nat -> PER) (a : ty) : PER := {|
  per_rel := hom Γ η a;
  per_sym := hom_sym Γ η a;
  per_trans := hom_trans Γ η a
|}.

(* ---------- Semantic operations (compositionality) ----------
   One operation on realizers per typing rule, each respecting Hom. *)

Definition sapp (t s : utm) : utm := UApp t s.
Definition slam (t : utm) : utm := ULam t.
Definition stlam (t : utm) : utm := ULam (ren_utm shift t).
Definition stapp (t : utm) : utm := UApp t UTru.
Definition sif (c t1 t2 : utm) : utm := UIf c t1 t2.

(* Var: γ n and γ' n are related values *)
Lemma sem_var Γ η n a : nth_error Γ n = Some a -> hom Γ η a (var_utm n) (var_utm n).
Proof.
  intros Hn γ γ' Hγ. destruct (Hγ n a Hn) as [Hv [Hv' Hr]].
  exact (E_val _ _ _ Hr Hv Hv').
Qed.

(* Lam: a value; applied to related values v, w it β-steps to t[v·γ], t'[w·γ'] *)
Lemma sem_lam Γ η a b t t' :
  hom (a :: Γ) η b t t' -> hom Γ η (TArr a b) (slam t) (slam t').
Proof.
  intros Ht γ γ' Hγ. cbn [slam subst_utm].
  apply E_val; [| constructor | constructor].
  intros v w Hv Hw Hvw.
  apply (E_expand _ _ (usubst1 (subst_utm (up_utm_utm γ) t) v)
                  _ (usubst1 (subst_utm (up_utm_utm γ') t') w)).
  - exact (USt_step _ _ _ (US_Beta _ _ Hv) (USt_refl _)).
  - exact (USt_step _ _ _ (US_Beta _ _ Hw) (USt_refl _)).
  - rewrite !subst_beta. apply Ht.
    intros [|n] a' Hn; cbn in Hn.
    + injection Hn as <-. exact (conj Hv (conj Hw Hvw)).
    + exact (Hγ n a' Hn).
Qed.

(* App: run function and argument to related values, then use the arrow clause *)
Lemma sem_app Γ η a b t t' s s' :
  hom Γ η (TArr a b) t t' -> hom Γ η a s s' -> hom Γ η b (sapp t s) (sapp t' s').
Proof.
  intros Ht Hs γ γ' Hγ. cbn [sapp subst_utm].
  destruct (Ht γ γ' Hγ) as [f [f' [[Hfs Hfv] [[Hf's Hf'v] Hff]]]].
  destruct (Hs γ γ' Hγ) as [x [x' [[Hxs Hxv] [[Hx's Hx'v] Hxx]]]].
  apply (E_expand _ _ (UApp f x) _ (UApp f' x')).
  - exact (usteps_trans _ _ _ (usteps_appL _ _ _ Hfs) (usteps_appR _ _ _ Hfv Hxs)).
  - exact (usteps_trans _ _ _ (usteps_appL _ _ _ Hf's) (usteps_appR _ _ _ Hf'v Hx's)).
  - exact (Hff x x' Hxv Hx'v Hxx).
Qed.

(* TLam: a thunk; forcing it gives t[γ], related at η extended by any R *)
Lemma sem_tlam Γ η a t t' :
  (forall R, hom (map (ren_ty shift) Γ) (scons R η) a t t') ->
  hom Γ η (TAll a) (stlam t) (stlam t').
Proof.
  intros Ht γ γ' Hγ. cbn [stlam subst_utm].
  apply E_val; [| constructor | constructor].
  intros R.
  apply (E_expand _ _ (subst_utm γ t) _ (subst_utm γ' t')).
  - eapply USt_step; [apply US_Beta, UV_True |]. rewrite subst_thunk. apply USt_refl.
  - eapply USt_step; [apply US_Beta, UV_True |]. rewrite subst_thunk. apply USt_refl.
  - apply (Ht R).
    (* Γ shifted past X, read at R·η, is Γ at η: Lemma 4a *)
    intros n a' Hn. rewrite nth_error_map in Hn.
    destruct (nth_error Γ n) as [a0 |] eqn:H0; cbn in Hn; [| discriminate Hn].
    injection Hn as <-.
    destruct (Hγ n a0 H0) as [Hv [Hv' Hr]].
    split; [exact Hv | split; [exact Hv' |]].
    apply interp_ren. exact Hr.
Qed.

(* TApp: run t to a thunk; force it at R := ⟦s⟧η; Lemma 4b converts the type *)
Lemma sem_tapp Γ η a s t t' :
  hom Γ η (TAll a) t t' -> hom Γ η (ty_inst a s) (stapp t) (stapp t').
Proof.
  intros Ht γ γ' Hγ. cbn [stapp subst_utm].
  destruct (Ht γ γ' Hγ) as [f [f' [[Hfs Hfv] [[Hf's Hf'v] Hff]]]].
  pose proof (Hff (interpPER s η)) as Hr.
  apply (E_expand _ _ (UApp f UTru) _ (UApp f' UTru)).
  - exact (usteps_appL _ _ _ Hfs).
  - exact (usteps_appL _ _ _ Hf's).
  - apply (E_iff _ _ _ _ (fun v w => interp_inst a s η v w)). exact Hr.
Qed.

Lemma sem_true Γ η : hom Γ η TBool UTru UTru.
Proof.
  intros γ γ' Hγ. apply E_val; [left; split; reflexivity | constructor | constructor].
Qed.

Lemma sem_false Γ η : hom Γ η TBool UFls UFls.
Proof.
  intros γ γ' Hγ. apply E_val; [right; split; reflexivity | constructor | constructor].
Qed.

(* If: the conditions reach the same boolean, then take the same branch *)
Lemma sem_if Γ η a c c' t1 t1' t2 t2' :
  hom Γ η TBool c c' -> hom Γ η a t1 t1' -> hom Γ η a t2 t2' ->
  hom Γ η a (sif c t1 t2) (sif c' t1' t2').
Proof.
  intros Hc H1 H2 γ γ' Hγ. cbn [sif subst_utm].
  destruct (Hc γ γ' Hγ) as [b [b' [[Hbs Hbv] [[Hb's Hb'v] Hbb]]]].
  cbn in Hbb. destruct Hbb as [[-> ->] | [-> ->]].
  - apply (E_expand _ _ (subst_utm γ t1) _ (subst_utm γ' t1')).
    + exact (usteps_trans _ _ _ (usteps_if _ _ _ _ Hbs) (USt_step _ _ _ (US_IfTrue _ _) (USt_refl _))).
    + exact (usteps_trans _ _ _ (usteps_if _ _ _ _ Hb's) (USt_step _ _ _ (US_IfTrue _ _) (USt_refl _))).
    + exact (H1 γ γ' Hγ).
  - apply (E_expand _ _ (subst_utm γ t2) _ (subst_utm γ' t2')).
    + exact (usteps_trans _ _ _ (usteps_if _ _ _ _ Hbs) (USt_step _ _ _ (US_IfFalse _ _) (USt_refl _))).
    + exact (usteps_trans _ _ _ (usteps_if _ _ _ _ Hb's) (USt_step _ _ _ (US_IfFalse _ _) (USt_refl _))).
    + exact (H2 γ γ' Hγ).
Qed.

(* Theorem 1 (fundamental lemma): a well-typed term is related to itself in Hom.
   One semantic operation per typing rule. *)
Theorem fundamental Γ e a : Γ ⊢F e : a -> forall η, hom Γ η a ⌊ e ⌋ ⌊ e ⌋.
Proof.
  induction 1 as [Γ n a Hn | Γ a b e He IH | Γ a b e1 e2 He1 IH1 He2 IH2
                 | Γ e a He IH | Γ e a s He IH | Γ | Γ | Γ e e1 e2 a He IH He1 IH1 He2 IH2];
    intros η.
  - exact (sem_var _ _ _ _ Hn).
  - exact (sem_lam _ _ _ _ _ _ (IH η)).
  - exact (sem_app _ _ _ _ _ _ _ _ (IH1 η) (IH2 η)).
  - exact (sem_tlam _ _ _ _ _ (fun R => IH (scons R η))).
  - exact (sem_tapp _ _ _ _ _ _ (IH η)).
  - exact (sem_true _ _).
  - exact (sem_false _ _).
  - exact (sem_if _ _ _ _ _ _ _ _ _ (IH η) (IH1 η) (IH2 η)).
Qed.

(* A closed well-typed term is related to itself: Theorem 1 with Γ empty and γ = γ' = var. *)
Lemma fundamental_closed e a η : nil ⊢F e : a -> E (⟦ a ⟧ η) ⌊ e ⌋ ⌊ e ⌋.
Proof.
  intros He.
  assert (Hγ : interp_ctx nil η var_utm var_utm).
  { intros [|n] a' Hn; discriminate Hn. }
  pose proof (fundamental _ _ _ He η _ _ Hγ) as H.
  rewrite (idSubst_utm var_utm (fun x => eq_refl)) in H.
  exact H.
Qed.

(* Def 8 (denotation): ⟦Γ ⊢ e : τ⟧η is the realizer ⌊e⌋, an element of Hom(Γ,τ)η;
   two terms denote the same element when their erasures are Hom-related. *)
Definition denote (e : tm) : utm := ⌊ e ⌋.

(* well-defined: ⌊e⌋ is in dom Hom(Γ,τ)η. This is Theorem 1. *)
Lemma denote_wd Γ e a η : Γ ⊢F e : a -> homPER Γ η a (denote e) (denote e).
Proof. intros He. exact (fundamental _ _ _ He η). Qed.

(* the denotation is compositional: erasure is a homomorphism into the semantic operations *)
Lemma denote_var n : denote (var_tm n) = var_utm n.                 Proof. reflexivity. Qed.
Lemma denote_lam a e : denote (Lam a e) = slam (denote e).            Proof. reflexivity. Qed.
Lemma denote_app e1 e2 : denote (App e1 e2) = sapp (denote e1) (denote e2). Proof. reflexivity. Qed.
Lemma denote_tlam e : denote (TLam e) = stlam (denote e).             Proof. reflexivity. Qed.
Lemma denote_tapp e s : denote (TApp e s) = stapp (denote e).         Proof. reflexivity. Qed.
Lemma denote_true : denote Tru = UTru.                                Proof. reflexivity. Qed.
Lemma denote_false : denote Fls = UFls.                               Proof. reflexivity. Qed.
Lemma denote_if e e1 e2 : denote (If e e1 e2) = sif (denote e) (denote e1) (denote e2).
Proof. reflexivity. Qed.

(* ---------- The category of contexts ---------- *)

(* Def 9 (category of contexts): objects are contexts Γ, read at η.
   A morphism Γ → Δ is a substitution δ sending each variable of Δ to an open realizer
   over Γ; δ ~ δ' when related Γ-environments become related Δ-environments. *)
Definition shom (Γ Δ : list ty) (η : nat -> PER) (δ δ' : nat -> utm) : Prop :=
  forall γ γ', interp_ctx Γ η γ γ' ->
  interp_ctx Δ η (fun x => subst_utm γ (δ x)) (fun x => subst_utm γ' (δ' x)).

Lemma shom_sym Γ Δ η δ δ' : shom Γ Δ η δ δ' -> shom Γ Δ η δ' δ.
Proof. intros H γ γ' Hγ. exact (ctx_sym _ _ _ _ (H γ' γ (ctx_sym _ _ _ _ Hγ))). Qed.

Lemma shom_trans Γ Δ η δ δ' δ'' : shom Γ Δ η δ δ' -> shom Γ Δ η δ' δ'' -> shom Γ Δ η δ δ''.
Proof.
  intros H1 H2 γ γ'' Hγ.
  pose proof (ctx_trans _ _ _ _ _ Hγ (ctx_sym _ _ _ _ Hγ)) as Hγγ.
  exact (ctx_trans _ _ _ _ _ (H1 γ γ Hγγ) (H2 γ γ'' Hγ)).
Qed.

(* pointwise-equal substitutions are interchangeable *)
Lemma shom_ext Γ Δ η δ1 δ2 δ' :
  (forall x, δ1 x = δ2 x) -> shom Γ Δ η δ2 δ' -> shom Γ Δ η δ1 δ'.
Proof.
  intros Heq H γ γ' Hγ n a Hn. rewrite Heq. exact (H γ γ' Hγ n a Hn).
Qed.

(* identity: each variable to itself *)
Definition sid : nat -> utm := var_utm.

(* composition ε ∘ δ : Γ → Θ of δ : Γ → Δ and ε : Δ → Θ: substitute δ into ε *)
Definition scomp (ε δ : nat -> utm) : nat -> utm := fun x => subst_utm δ (ε x).

Lemma sid_wd Γ η : shom Γ Γ η sid sid.
Proof. intros γ γ' Hγ. exact Hγ. Qed.

(* composition respects ~ *)
Lemma scomp_resp Γ Δ Θ η ε ε' δ δ' :
  shom Δ Θ η ε ε' -> shom Γ Δ η δ δ' -> shom Γ Θ η (scomp ε δ) (scomp ε' δ').
Proof.
  intros Hε Hδ γ γ' Hγ n a Hn. unfold scomp. rewrite !substSubst_utm.
  exact (Hε _ _ (Hδ γ γ' Hγ) n a Hn).
Qed.

(* the laws hold on the nose, pointwise, so they hold up to ~ *)
Lemma scomp_id_l Γ Δ η δ δ' : shom Γ Δ η δ δ' -> shom Γ Δ η (scomp sid δ) δ'.
Proof. intros H. exact H. Qed.

Lemma scomp_id_r Γ Δ η δ δ' : shom Γ Δ η δ δ' -> shom Γ Δ η (scomp δ sid) δ'.
Proof.
  apply shom_ext. intros x. unfold scomp, sid.
  apply idSubst_utm. intros y. reflexivity.
Qed.

Lemma scomp_assoc Γ Δ Θ Ξ η ζ ε δ :
  shom Θ Ξ η ζ ζ -> shom Δ Θ η ε ε -> shom Γ Δ η δ δ ->
  shom Γ Ξ η (scomp (scomp ζ ε) δ) (scomp ζ (scomp ε δ)).
Proof.
  intros Hζ Hε Hδ.
  apply shom_ext with (δ2 := scomp ζ (scomp ε δ)).
  - intros x. unfold scomp. apply substSubst_utm.
  - exact (scomp_resp _ _ _ _ _ _ _ _ Hζ (scomp_resp _ _ _ _ _ _ _ _ Hε Hδ)).
Qed.

(* Hom(−,τ) is a presheaf on contexts: a morphism δ : Γ → Δ acts on
   Hom(Δ,τ) by substitution, respecting ~, identities and composition *)
Lemma hom_act Γ Δ η a t t' δ δ' :
  hom Δ η a t t' -> shom Γ Δ η δ δ' -> hom Γ η a (subst_utm δ t) (subst_utm δ' t').
Proof.
  intros Ht Hδ γ γ' Hγ. rewrite !substSubst_utm.
  exact (Ht _ _ (Hδ γ γ' Hγ)).
Qed.

Lemma act_id t : subst_utm sid t = t.
Proof. apply idSubst_utm. intros y. reflexivity. Qed.

Lemma act_comp ε δ t : subst_utm δ (subst_utm ε t) = subst_utm (scomp ε δ) t.
Proof. apply substSubst_utm. Qed.

(* The empty PER: a placeholder η for types with no free type variables. *)
Definition emptyPER : PER := {|
  per_rel := fun _ _ => False;
  per_sym := fun _ _ H => H;
  per_trans := fun _ _ _ H _ => H
|}.

(* Corollary 1 (termination): a closed boolean program finishes with a boolean. *)
Corollary bool_terminates e : nil ⊢F e : TBool -> ⌊ e ⌋ ⇓ UTru \/ ⌊ e ⌋ ⇓ UFls.
Proof.
  intros He.
  destruct (fundamental_closed e TBool (fun _ => emptyPER) He) as [v [v' [Hv [_ Hr]]]].
  cbn in Hr. destruct Hr as [[-> _] | [-> _]].
  - left. exact Hv.
  - right. exact Hv.
Qed.

(* The singleton PER {(v, v)}. *)
Definition singlePER (v : utm) : PER := {|
  per_rel := fun x y => x = v /\ y = v;
  per_sym := fun x y (H : x = v /\ y = v) => conj (proj2 H) (proj1 H);
  per_trans := fun x y z (H1 : x = v /\ y = v) (H2 : y = v /\ z = v) => conj (proj1 H1) (proj2 H2)
|}.

(* Corollary 2 (free theorem): anything of type ∀X. X → X, instantiated and applied
   to a value v, returns v. Take X := {(v, v)}: the result must be related to itself
   there, so it is v. *)
Corollary poly_id_free e :
  nil ⊢F e : TAll (TArr (var_ty 0) (var_ty 0)) ->
  forall v, uvalue v -> UApp (UApp ⌊ e ⌋ UTru) v ⇓ v.
Proof.
  intros He v Hv.
  (* ⌊e⌋ runs to a thunk g *)
  destruct (fundamental_closed e _ (fun _ => emptyPER) He) as [g [g' [[Hgs Hgv] [_ Hgg]]]].
  (* forcing g at X := {(v, v)} runs to a function f *)
  destruct (Hgg (singlePER v)) as [f [f' [[Hfs Hfv] [_ Hff]]]].
  (* f applied to v runs to a result r related to itself by {(v, v)}, so r = v *)
  destruct (Hff v v Hv Hv (conj eq_refl eq_refl)) as [r [r' [[Hrs Hrv] [_ [-> _]]]]].
  split; [| exact Hv].
  exact (usteps_trans _ _ _ (usteps_appL _ _ _ (usteps_appL _ _ _ Hgs))
           (usteps_trans _ _ _ (usteps_appL _ _ _ Hfs) Hrs)).
Qed.
