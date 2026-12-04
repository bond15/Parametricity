(* PERs on untyped realizers, relations between them, and the type constructors
   Bool, ×, ⇒ and parametric ∀, with no reference to any source language. *)

Require Import Revive.gen.unscoped.
From Revive.PlotkinAbadi Require Export Semantics.

(* ---------- Relations on values, and computations ---------- *)

Abbreviation rel := (utm -> utm -> Prop).
Definition rel_iff (R S : rel) : Prop := forall v w, R v w <-> S v w.
Definition conv (R : rel) : rel := fun v w => R w v.

Lemma rel_iff_refl R : rel_iff R R.
Proof. intros v w. exact (iff_refl _). Qed.

Lemma rel_iff_sym R S : rel_iff R S -> rel_iff S R.
Proof. intros H v w. exact (iff_sym (H v w)). Qed.

Lemma rel_iff_trans R S T : rel_iff R S -> rel_iff S T -> rel_iff R T.
Proof. intros H1 H2 v w. exact (iff_trans (H1 v w) (H2 v w)). Qed.

(* E(R): both sides run to values related by R *)
Definition Ev (R : rel) : rel := fun t u => exists v w, t ⇓ v /\ u ⇓ w /\ R v w.

(* composing through a shared middle term: it runs once, so its two values agree *)
Lemma Ev_comp (R S T : rel) :
  (forall u v w, R u v -> S v w -> T u w) ->
  forall t s u, Ev R t s -> Ev S s u -> Ev T t u.
Proof.
  intros H t s u [v [v1 [Ht [Hs1 Hr]]]] [v2 [w [Hs2 [Hu Hs]]]].
  rewrite (eval_det _ _ _ Hs1 Hs2) in Hr.
  exact (ex_intro _ v (ex_intro _ w (conj Ht (conj Hu (H _ _ _ Hr Hs))))).
Qed.

Lemma Ev_mono (R S : rel) : (forall v w, R v w -> S v w) -> forall t u, Ev R t u -> Ev S t u.
Proof.
  intros H t u [v [w [Ht [Hu Hr]]]]. exact (ex_intro _ v (ex_intro _ w (conj Ht (conj Hu (H _ _ Hr))))).
Qed.

Lemma Ev_iff (R S : rel) : rel_iff R S -> rel_iff (Ev R) (Ev S).
Proof. intros H t u. split; apply Ev_mono; intros v w; apply H. Qed.

Lemma Ev_via (R S : rel) : rel_iff R S -> forall t u, Ev R t u -> Ev S t u.
Proof. intros E. apply Ev_mono. intros v w. apply E. Qed.

Lemma Ev_conv (R : rel) t u : Ev (conv R) t u <-> Ev R u t.
Proof.
  split; intros [v [w [Ht [Hu Hr]]]];
    exact (ex_intro _ w (ex_intro _ v (conj Hu (conj Ht Hr)))).
Qed.

(* ---------- PERs ---------- *)

Record PER := {
  per :> utm -> utm -> Prop;
  per_sym : forall v w, per v w -> per w v;
  per_trans : forall u v w, per u v -> per v w -> per u w
}.

(* the elements of P *)
Definition dom (P : PER) (v : utm) : Prop := P v v.

Lemma Ev_sym (P : PER) t u : Ev P t u -> Ev P u t.
Proof. intros H. apply Ev_conv. revert H. apply Ev_mono. intros v w. apply per_sym. Qed.

Lemma Ev_trans (P : PER) t s u : Ev P t s -> Ev P s u -> Ev P t u.
Proof. apply Ev_comp. apply per_trans. Qed.

(* an element related to anything is related to itself *)
Lemma per_dom_l (P : PER) v w : P v w -> dom P v.
Proof. intros H. exact (per_trans P _ _ _ H (per_sym P _ _ H)). Qed.

Lemma per_dom_r (P : PER) v w : P v w -> dom P w.
Proof. intros H. exact (per_trans P _ _ _ (per_sym P _ _ H) H). Qed.

(* ---------- Relations between PERs:  R : P ↔ Q ---------- *)

Record isRel (P Q : PER) (R : rel) : Prop := {
  rel_dom   : forall v w, R v w -> dom P v /\ dom Q w;
  rel_left  : forall v v' w, P v v' -> R v' w -> R v w;
  rel_right : forall v w w', R v w' -> Q w' w -> R v w
}.

Lemma per_isRel (P : PER) : isRel P P P.
Proof.
  constructor.
  - intros v w H. exact (conj (per_dom_l P _ _ H) (per_dom_r P _ _ H)).
  - intros v v' w H1 H2. exact (per_trans P _ _ _ H1 H2).
  - intros v w w' H1 H2. exact (per_trans P _ _ _ H1 H2).
Qed.

Lemma isRel_conv P Q R : isRel P Q R -> isRel Q P (conv R).
Proof.
  intros [Hd Hl Hr]. constructor.
  - intros v w H. destruct (Hd _ _ H). split; assumption.
  - intros v v' w H1 H2. exact (Hr _ _ _ H2 (per_sym Q _ _ H1)).
  - intros v w w' H1 H2. exact (Hl _ _ _ (per_sym P _ _ H2) H1).
Qed.

Lemma isRel_iff P Q R S : rel_iff R S -> isRel P Q R -> isRel P Q S.
Proof.
  intros E [Hd Hl Hr]. constructor.
  - intros v w H. apply Hd, E, H.
  - intros v v' w H1 H2. apply E. apply (Hl _ _ _ H1). apply E, H2.
  - intros v w w' H1 H2. apply E. apply (Hr _ _ _ (proj2 (E _ _) H1) H2).
Qed.

(* computations inherit closure and domains *)
Lemma Ev_left P Q R : isRel P Q R -> forall t s u, Ev P t s -> Ev R s u -> Ev R t u.
Proof. intros HR. apply Ev_comp. apply (rel_left _ _ _ HR). Qed.

Lemma Ev_right P Q R : isRel P Q R -> forall t s u, Ev R t s -> Ev Q s u -> Ev R t u.
Proof.
  intros HR. apply Ev_comp. intros v w w' H1 H2. exact (rel_right _ _ _ HR _ _ _ H1 H2).
Qed.

Lemma Ev_dom_l P Q R : isRel P Q R -> forall t u, Ev R t u -> Ev P t t.
Proof.
  intros HR t u [v [w [Ht [Hu Hr]]]].
  exact (ex_intro _ v (ex_intro _ v (conj Ht (conj Ht (proj1 (rel_dom _ _ _ HR _ _ Hr)))))).
Qed.

Lemma Ev_dom_r P Q R : isRel P Q R -> forall t u, Ev R t u -> Ev Q u u.
Proof.
  intros HR t u [v [w [Ht [Hu Hr]]]].
  exact (ex_intro _ w (ex_intro _ w (conj Hu (conj Hu (proj2 (rel_dom _ _ _ HR _ _ Hr)))))).
Qed.

(* ---------- Booleans ---------- *)

Definition bool_rel : rel := fun v w => (v = UTru /\ w = UTru) \/ (v = UFls /\ w = UFls).

Definition boolPER : PER.
Proof.
  refine {| per := bool_rel |}; unfold bool_rel.
  - intros v w H. tauto.
  - intros u v w [[-> ->]|[-> ->]] [[? ->]|[? ->]]; try discriminate;
      first [left; split; reflexivity | right; split; reflexivity].
Defined.

(* ---------- Products: a pair is a function on booleans ---------- *)

Definition prod_rel (R S : rel) : rel := fun p q =>
  Ev R (UApp p UTru) (UApp q UTru) /\ Ev S (UApp p UFls) (UApp q UFls).

Definition prodPER (P Q : PER) : PER.
Proof.
  refine {| per := prod_rel P Q |}.
  - intros p q [H1 H2]. exact (conj (Ev_sym P _ _ H1) (Ev_sym Q _ _ H2)).
  - intros p q r [H1 H2] [H3 H4].
    exact (conj (Ev_trans P _ _ _ H1 H3) (Ev_trans Q _ _ _ H2 H4)).
Defined.

Lemma prod_rel_iff R R' S S' :
  rel_iff R R' -> rel_iff S S' -> rel_iff (prod_rel R S) (prod_rel R' S').
Proof.
  intros E1 E2 p q. split; intros [H1 H2].
  - exact (conj (Ev_via _ _ E1 _ _ H1) (Ev_via _ _ E2 _ _ H2)).
  - exact (conj (Ev_via _ _ (rel_iff_sym _ _ E1) _ _ H1)
                (Ev_via _ _ (rel_iff_sym _ _ E2) _ _ H2)).
Qed.

Lemma prod_conv R S : rel_iff (prod_rel (conv R) (conv S)) (conv (prod_rel R S)).
Proof.
  intros p q. split; intros [H1 H2].
  - exact (conj (proj1 (Ev_conv _ _ _) H1) (proj1 (Ev_conv _ _ _) H2)).
  - exact (conj (proj2 (Ev_conv _ _ _) H1) (proj2 (Ev_conv _ _ _) H2)).
Qed.

Lemma prod_isRel P Q P' Q' R S : isRel P Q R -> isRel P' Q' S ->
  isRel (prodPER P P') (prodPER Q Q') (prod_rel R S).
Proof.
  intros HR HS. constructor.
  - intros p q [H1 H2]. split; split.
    + exact (Ev_dom_l _ _ _ HR _ _ H1).
    + exact (Ev_dom_l _ _ _ HS _ _ H2).
    + exact (Ev_dom_r _ _ _ HR _ _ H1).
    + exact (Ev_dom_r _ _ _ HS _ _ H2).
  - intros p p' q [H1 H2] [H3 H4].
    exact (conj (Ev_left _ _ _ HR _ _ _ H1 H3) (Ev_left _ _ _ HS _ _ _ H2 H4)).
  - intros p q q' [H1 H2] [H3 H4].
    exact (conj (Ev_right _ _ _ HR _ _ _ H1 H3) (Ev_right _ _ _ HS _ _ _ H2 H4)).
Qed.

(* ---------- Functions ---------- *)

Definition arr_rel (R S : rel) : rel := fun f g =>
  forall t u, Ev R t u -> Ev S (UApp f t) (UApp g u).

Definition arrPER (P Q : PER) : PER.
Proof.
  refine {| per := arr_rel P Q |}.
  - intros f g H t u Htu. apply Ev_sym. apply H. apply Ev_sym, Htu.
  - intros f g h H1 H2 t u Htu. apply (Ev_trans Q _ (UApp g t)).
    + apply H1. exact (Ev_trans P _ _ _ Htu (Ev_sym P _ _ Htu)).
    + apply H2, Htu.
Defined.

(* R ⇒ S between P ⇒ Q and P' ⇒ Q': both sides must be elements, else an empty R
   would relate every pair of terms *)
Definition arrR (P Q P' Q' : PER) (R S : rel) : rel := fun f g =>
  dom (arrPER P Q) f /\ dom (arrPER P' Q') g /\ arr_rel R S f g.

Lemma arr_rel_iff R R' S S' :
  rel_iff R R' -> rel_iff S S' -> rel_iff (arr_rel R S) (arr_rel R' S').
Proof.
  intros E1 E2 f g. split; intros H t u Htu.
  - exact (Ev_via _ _ E2 _ _ (H _ _ (Ev_via _ _ (rel_iff_sym _ _ E1) _ _ Htu))).
  - exact (Ev_via _ _ (rel_iff_sym _ _ E2) _ _ (H _ _ (Ev_via _ _ E1 _ _ Htu))).
Qed.

Lemma arrR_iff (P Q P' Q' P1 Q1 P1' Q1' : PER) (R S R1 S1 : rel) :
  rel_iff P P1 -> rel_iff Q Q1 -> rel_iff P' P1' -> rel_iff Q' Q1' ->
  rel_iff R R1 -> rel_iff S S1 ->
  rel_iff (arrR P Q P' Q' R S) (arrR P1 Q1 P1' Q1' R1 S1).
Proof.
  intros E1 E2 E3 E4 E5 E6 f g.
  destruct (arr_rel_iff _ _ _ _ E1 E2 f f) as [a1 b1],
           (arr_rel_iff _ _ _ _ E3 E4 g g) as [a2 b2],
           (arr_rel_iff _ _ _ _ E5 E6 f g) as [a3 b3].
  split; intros [H1 [H2 H3]].
  - exact (conj (a1 H1) (conj (a2 H2) (a3 H3))).
  - exact (conj (b1 H1) (conj (b2 H2) (b3 H3))).
Qed.

Lemma arrR_id (P Q : PER) : rel_iff (arrR P Q P Q P Q) (arrPER P Q).
Proof.
  intros f g. split.
  - intros [_ [_ H]]. exact H.
  - intros H. exact (conj (per_dom_l _ _ _ H) (conj (per_dom_r _ _ _ H) H)).
Qed.

Lemma arr_conv (P Q P' Q' : PER) (R S : rel) :
  rel_iff (arrR P' Q' P Q (conv R) (conv S)) (conv (arrR P Q P' Q' R S)).
Proof.
  intros f g. split; intros [H1 [H2 H3]]; refine (conj H2 (conj H1 _)); intros t u Htu.
  - exact (proj1 (Ev_conv _ _ _) (H3 _ _ (proj2 (Ev_conv _ _ _) Htu))).
  - exact (proj2 (Ev_conv _ _ _) (H3 _ _ (proj1 (Ev_conv _ _ _) Htu))).
Qed.

Lemma arr_isRel P Q P' Q' R S : isRel P P' R -> isRel Q Q' S ->
  isRel (arrPER P Q) (arrPER P' Q') (arrR P Q P' Q' R S).
Proof.
  intros HR HS. constructor.
  - intros f g [Hf [Hg _]]. exact (conj Hf Hg).
  - intros f f' g Hff' [_ [Hg H]]. refine (conj (per_dom_l _ _ _ Hff') (conj Hg _)).
    intros t u Htu. apply (Ev_left _ _ _ HS _ (UApp f' t)).
    + apply Hff'. exact (Ev_dom_l _ _ _ HR _ _ Htu).
    + apply H, Htu.
  - intros f g g' [Hf [_ H]] Hg'g. refine (conj Hf (conj (per_dom_r _ _ _ Hg'g) _)).
    intros t u Htu. apply (Ev_right _ _ _ HS _ (UApp g' u)).
    + apply H, Htu.
    + apply Hg'g. exact (Ev_dom_r _ _ _ HR _ _ Htu).
Qed.

(* ---------- Relational environments ---------- *)

(* variable n is interpreted by a relation eR n : eP n ↔ eQ n *)
Record renv := { eP : nat -> PER; eQ : nat -> PER; eR : nat -> rel }.

Definition wf (ρ : renv) : Prop := forall n, isRel (eP ρ n) (eQ ρ n) (eR ρ n).

Definition diag (η : nat -> PER) : renv := {| eP := η; eQ := η; eR := fun n => η n |}.
Definition renv_conv (ρ : renv) : renv :=
  {| eP := eQ ρ; eQ := eP ρ; eR := fun n => conv (eR ρ n) |}.
Definition rcons (P Q : PER) (R : rel) (ρ : renv) : renv :=
  {| eP := scons P (eP ρ); eQ := scons Q (eQ ρ); eR := scons R (eR ρ) |}.

Definition penv_eq (η η' : nat -> PER) : Prop := forall n, rel_iff (η n) (η' n).
Definition renv_eq (ρ σ : renv) : Prop :=
  penv_eq (eP ρ) (eP σ) /\ penv_eq (eQ ρ) (eQ σ) /\ forall n, rel_iff (eR ρ n) (eR σ n).

Lemma renv_eq_sym ρ σ : renv_eq ρ σ -> renv_eq σ ρ.
Proof.
  intros [E1 [E2 E3]]. split; [|split]; intros n; apply rel_iff_sym; auto.
Qed.

Lemma renv_eq_trans ρ σ τ : renv_eq ρ σ -> renv_eq σ τ -> renv_eq ρ τ.
Proof.
  intros [E1 [E2 E3]] [E4 [E5 E6]].
  split; [|split]; intros n; eapply rel_iff_trans; eauto.
Qed.

Lemma diag_eq η η' : penv_eq η η' -> renv_eq (diag η) (diag η').
Proof. intros E. exact (conj E (conj E E)). Qed.

Lemma rcons_eq P Q R ρ σ : renv_eq ρ σ -> renv_eq (rcons P Q R ρ) (rcons P Q R σ).
Proof.
  intros [E1 [E2 E3]]. split; [|split]; (intros [|n]; [exact (rel_iff_refl _)|]).
  - exact (E1 n).
  - exact (E2 n).
  - exact (E3 n).
Qed.

Lemma rcons_diag P η : renv_eq (rcons P P P (diag η)) (diag (scons P η)).
Proof. split; [|split]; intros [|n]; exact (rel_iff_refl _). Qed.

Lemma diag_conv η : renv_eq (renv_conv (diag η)) (diag η).
Proof.
  split; [|split]; intros n; try exact (rel_iff_refl _).
  intros v w. split; intros H; exact (per_sym _ _ _ H).
Qed.

Lemma rcons_conv P Q R ρ :
  renv_eq (renv_conv (rcons P Q R ρ)) (rcons Q P (conv R) (renv_conv ρ)).
Proof. split; [|split]; intros [|n]; exact (rel_iff_refl _). Qed.

Lemma wf_diag η : wf (diag η).
Proof. intros n. apply per_isRel. Qed.

Lemma wf_rcons P Q R ρ : isRel P Q R -> wf ρ -> wf (rcons P Q R ρ).
Proof. intros HR Hρ [|n]; [exact HR | exact (Hρ n)]. Qed.

(* ---------- Relational type operators ---------- *)

(* tyP η is the PER at a PER environment; tyR ρ the relation at a relational one.
   tyR_id is identity extension: at the identity relations, the relation is the PER. *)
Record RTy := {
  tyP : (nat -> PER) -> PER;
  tyR : renv -> rel;
  tyR_ext : forall ρ σ, renv_eq ρ σ -> rel_iff (tyR ρ) (tyR σ);
  tyR_rel : forall ρ, wf ρ -> isRel (tyP (eP ρ)) (tyP (eQ ρ)) (tyR ρ);
  tyR_id : forall η, rel_iff (tyR (diag η)) (tyP η);
  tyR_conv : forall ρ, rel_iff (tyR (renv_conv ρ)) (conv (tyR ρ))
}.

Lemma tyP_ext F η η' : penv_eq η η' -> rel_iff (tyP F η) (tyP F η').
Proof.
  intros E. apply (rel_iff_trans _ _ _ (rel_iff_sym _ _ (tyR_id F η))).
  exact (rel_iff_trans _ _ _ (tyR_ext F _ _ (diag_eq _ _ E)) (tyR_id F η')).
Qed.

Lemma tyR_rcons_diag F P η : rel_iff (tyR F (rcons P P P (diag η))) (tyP F (scons P η)).
Proof. exact (rel_iff_trans _ _ _ (tyR_ext F _ _ (rcons_diag P η)) (tyR_id F _)). Qed.

Definition tvar (n : nat) : RTy.
Proof.
  refine {| tyP := fun η => η n; tyR := fun ρ => eR ρ n |}.
  - intros ρ σ [_ [_ E]]. exact (E n).
  - intros ρ Hρ. exact (Hρ n).
  - intros η. exact (rel_iff_refl _).
  - intros ρ. exact (rel_iff_refl _).
Defined.

Definition tbool : RTy.
Proof.
  refine {| tyP := fun _ => boolPER; tyR := fun _ => bool_rel |}.
  - intros ρ σ _. exact (rel_iff_refl _).
  - intros ρ _. exact (per_isRel boolPER).
  - intros η. exact (rel_iff_refl _).
  - intros ρ v w. split; intros H; exact (per_sym boolPER _ _ H).
Defined.

Definition tprod (F G : RTy) : RTy.
Proof.
  refine {| tyP := fun η => prodPER (tyP F η) (tyP G η);
            tyR := fun ρ => prod_rel (tyR F ρ) (tyR G ρ) |}.
  - intros ρ σ E. exact (prod_rel_iff _ _ _ _ (tyR_ext F _ _ E) (tyR_ext G _ _ E)).
  - intros ρ Hρ. exact (prod_isRel _ _ _ _ _ _ (tyR_rel F _ Hρ) (tyR_rel G _ Hρ)).
  - intros η. exact (prod_rel_iff _ _ _ _ (tyR_id F η) (tyR_id G η)).
  - intros ρ. exact (rel_iff_trans _ _ _
      (prod_rel_iff _ _ _ _ (tyR_conv F ρ) (tyR_conv G ρ)) (prod_conv _ _)).
Defined.

Definition tarr (F G : RTy) : RTy.
Proof.
  refine {| tyP := fun η => arrPER (tyP F η) (tyP G η);
            tyR := fun ρ => arrR (tyP F (eP ρ)) (tyP G (eP ρ)) (tyP F (eQ ρ)) (tyP G (eQ ρ))
                                 (tyR F ρ) (tyR G ρ) |}.
  - intros ρ σ E. pose proof E as [E1 [E2 _]].
    exact (arrR_iff _ _ _ _ _ _ _ _ _ _ _ _
      (tyP_ext F _ _ E1) (tyP_ext G _ _ E1) (tyP_ext F _ _ E2) (tyP_ext G _ _ E2)
      (tyR_ext F _ _ E) (tyR_ext G _ _ E)).
  - intros ρ Hρ. exact (arr_isRel _ _ _ _ _ _ (tyR_rel F _ Hρ) (tyR_rel G _ Hρ)).
  - intros η. refine (rel_iff_trans _ _ _ _ (arrR_id _ _)).
    exact (arrR_iff _ _ _ _ _ _ _ _ _ _ _ _ (rel_iff_refl _) (rel_iff_refl _)
      (rel_iff_refl _) (rel_iff_refl _) (tyR_id F η) (tyR_id G η)).
  - intros ρ. refine (rel_iff_trans _ _ _ _ (arr_conv _ _ _ _ _ _)).
    exact (arrR_iff _ _ _ _ _ _ _ _ _ _ _ _ (rel_iff_refl _) (rel_iff_refl _)
      (rel_iff_refl _) (rel_iff_refl _) (tyR_conv F ρ) (tyR_conv G ρ)).
Defined.

(* ---------- Parametric ∀ ---------- *)

(* f ~ g at ∀F: for every relation R : P ↔ Q, the instantiations are related at F(R).
   Type application is application to a dummy argument (erasure uses UTru). *)
Definition allrel (F : RTy) (ρ : renv) : rel := fun f g =>
  forall P Q R, isRel P Q R -> Ev (tyR F (rcons P Q R ρ)) (UApp f UTru) (UApp g UTru).

(* symmetry instantiates at the converse relation; transitivity at the identity of P *)
Definition allPER (F : RTy) (η : nat -> PER) : PER.
Proof.
  refine {| per := allrel F (diag η) |}.
  - intros f g H P Q R HR.
    apply (proj1 (Ev_conv _ _ _)).
    apply (Ev_via _ _ (tyR_conv F _)).
    apply (Ev_via _ _ (tyR_ext F _ _ (renv_eq_sym _ _ (renv_eq_trans _ _ _
      (rcons_conv P Q R (diag η)) (rcons_eq Q P (conv R) _ _ (diag_conv η)))))).
    exact (H Q P (conv R) (isRel_conv _ _ _ HR)).
  - intros f g h H1 H2 P Q R HR.
    apply (Ev_left _ _ _ (tyR_rel F _ (wf_rcons P Q R _ HR (wf_diag η))) _ (UApp g UTru)).
    + apply (Ev_via _ _ (tyR_rcons_diag F P η)). exact (H1 P P P (per_isRel P)).
    + exact (H2 P Q R HR).
Defined.

Definition allR (F : RTy) (ρ : renv) : rel := fun f g =>
  dom (allPER F (eP ρ)) f /\ dom (allPER F (eQ ρ)) g /\ allrel F ρ f g.

Lemma allrel_ext F ρ σ : renv_eq ρ σ -> rel_iff (allrel F ρ) (allrel F σ).
Proof.
  intros E f g. split; intros H P Q R HR.
  - exact (Ev_via _ _ (tyR_ext F _ _ (rcons_eq P Q R _ _ E)) _ _ (H P Q R HR)).
  - exact (Ev_via _ _ (tyR_ext F _ _ (rcons_eq P Q R _ _ (renv_eq_sym _ _ E))) _ _
             (H P Q R HR)).
Qed.

Lemma allR_ext F ρ σ : renv_eq ρ σ -> rel_iff (allR F ρ) (allR F σ).
Proof.
  intros E f g. pose proof E as [E1 [E2 _]].
  destruct (allrel_ext F _ _ (diag_eq _ _ E1) f f) as [a1 b1],
           (allrel_ext F _ _ (diag_eq _ _ E2) g g) as [a2 b2],
           (allrel_ext F _ _ E f g) as [a3 b3].
  split; intros [H1 [H2 H3]].
  - exact (conj (a1 H1) (conj (a2 H2) (a3 H3))).
  - exact (conj (b1 H1) (conj (b2 H2) (b3 H3))).
Qed.

Definition tall (F : RTy) : RTy.
Proof.
  refine {| tyP := allPER F; tyR := allR F |}.
  - exact (allR_ext F).
  - intros ρ Hρ. constructor.
    + intros f g [Hf [Hg _]]. exact (conj Hf Hg).
    + intros f f' g Hff' [_ [Hg H]]. refine (conj (per_dom_l _ _ _ Hff') (conj Hg _)).
      intros P Q R HR.
      apply (Ev_left _ _ _ (tyR_rel F _ (wf_rcons P Q R _ HR Hρ)) _ (UApp f' UTru)).
      * apply (Ev_via _ _ (tyR_rcons_diag F P (eP ρ))). exact (Hff' P P P (per_isRel P)).
      * exact (H P Q R HR).
    + intros f g g' [Hf [_ H]] Hg'g. refine (conj Hf (conj (per_dom_r _ _ _ Hg'g) _)).
      intros P Q R HR.
      apply (Ev_right _ _ _ (tyR_rel F _ (wf_rcons P Q R _ HR Hρ)) _ (UApp g' UTru)).
      * exact (H P Q R HR).
      * apply (Ev_via _ _ (tyR_rcons_diag F Q (eQ ρ))). exact (Hg'g Q Q Q (per_isRel Q)).
  - intros η f g. split.
    + intros [_ [_ H]]. exact H.
    + intros H. exact (conj (per_dom_l _ _ _ H) (conj (per_dom_r _ _ _ H) H)).
  - intros ρ f g. split.
    + intros [Hf [Hg H]]. refine (conj Hg (conj Hf _)). intros P Q R HR.
      apply (proj1 (Ev_conv _ _ _)).
      apply (Ev_via _ _ (tyR_conv F _)).
      apply (Ev_via _ _ (tyR_ext F _ _ (renv_eq_sym _ _ (rcons_conv P Q R ρ)))).
      exact (H Q P (conv R) (isRel_conv _ _ _ HR)).
    + intros [Hg [Hf H]]. refine (conj Hf (conj Hg _)). intros P Q R HR.
      apply (Ev_via _ _ (tyR_ext F _ _ (rcons_conv Q P (conv R) ρ))).
      apply (Ev_via _ _ (rel_iff_sym _ _ (tyR_conv F _))).
      apply (proj2 (Ev_conv _ _ _)).
      exact (H Q P (conv R) (isRel_conv _ _ _ HR)).
Defined.
