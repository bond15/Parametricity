(* Simulation: erasure runs System F in lock step.
   Each System F step is exactly one untyped step on the erasures. *)

Require Import Revive.gen.unscoped.
From Revive.SystemF Require Export Erasure.

(* ---------- Erasure commutes with renaming and substitution ---------- *)

(* type renaming disappears; term renaming carries over *)
Lemma erase_ren e : forall ξty ξtm, ⌊ ren_tm ξty ξtm e ⌋ = ren_utm ξtm ⌊ e ⌋.
Proof.
  induction e as [n | a e IH | e1 IH1 e2 IH2 | e IH | e IH s | | | e IH e1 IH1 e2 IH2];
    intros ξty ξtm; cbn.
  - reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IH1, IH2. reflexivity.
  - (* the thunk's binder: shifting then renaming under it = renaming then shifting *)
    rewrite IH. f_equal. rewrite !renRen_utm. apply extRen_utm. intros x. reflexivity.
  - rewrite IH. reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite IH, IH1, IH2. reflexivity.
Qed.

(* type substitution disappears; term substitution carries over, erased *)
Lemma erase_subst e : forall σty σtm,
  ⌊ subst_tm σty σtm e ⌋ = subst_utm (fun x => ⌊ σtm x ⌋) ⌊ e ⌋.
Proof.
  induction e as [n | a e IH | e1 IH1 e2 IH2 | e IH | e IH s | | | e IH e1 IH1 e2 IH2];
    intros σty σtm; cbn.
  - reflexivity.
  - (* under a term binder: variable 0 stays, the rest are shifted (erase_ren) *)
    rewrite IH. f_equal. apply ext_utm. intros [|x].
    + reflexivity.
    + change (⌊ ren_tm id shift (σtm x) ⌋ = ren_utm shift ⌊ σtm x ⌋). apply erase_ren.
  - rewrite IH1, IH2. reflexivity.
  - (* under a type binder: σtm is shifted on types only, which erasure forgets *)
    rewrite IH. f_equal. rewrite substRen_utm, renSubst_utm. apply ext_utm. intros x.
    change (ren_utm shift ⌊ ren_tm shift id (σtm x) ⌋ = ren_utm shift ⌊ σtm x ⌋).
    rewrite erase_ren, rinstId'_utm. reflexivity.
  - rewrite IH. reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite IH, IH1, IH2. reflexivity.
Qed.

(* ⌊e[v/x]⌋ = ⌊e⌋[⌊v⌋/x] *)
Lemma erase_subst1 e v : ⌊ subst1 e v ⌋ = usubst1 ⌊ e ⌋ ⌊ v ⌋.
Proof.
  unfold subst1, usubst1. rewrite erase_subst. apply ext_utm. intros [|x]; reflexivity.
Qed.

(* ⌊e[τ/X]⌋ = ⌊e⌋ *)
Lemma erase_tsubst1 e s : ⌊ tsubst1 e s ⌋ = ⌊ e ⌋.
Proof.
  unfold tsubst1. rewrite erase_subst. apply idSubst_utm. intros x. reflexivity.
Qed.

(* forcing a thunk: the argument fills a variable that t↑ does not use *)
Lemma usubst1_shift t u : usubst1 (ren_utm shift t) u = t.
Proof.
  unfold usubst1. rewrite renSubst_utm. apply idSubst_utm. intros x. reflexivity.
Qed.

(* ---------- Values and steps ---------- *)

Lemma erase_value e : value e -> uvalue ⌊ e ⌋.
Proof. destruct 1; constructor. Qed.

(* Simulation: one System F step is one untyped step on the erasures. *)
Theorem simulation e e' : e ↦F e' -> ⌊ e ⌋ ↦ᵤ ⌊ e' ⌋.
Proof.
  induction 1 as [a e v Hv | e1 e1' e2 H IH | v e2 e2' Hv H IH | e s | e e' s H IH
                 | e1 e2 | e1 e2 | e e' e1 e2 H IH];
    cbn [erase].
  - (* β matches β *)
    rewrite erase_subst1. exact (US_Beta _ _ (erase_value _ Hv)).
  - exact (US_AppL _ _ _ IH).
  - exact (US_AppR _ _ _ (erase_value _ Hv) IH).
  - (* type β matches forcing the thunk *)
    rewrite erase_tsubst1.
    pose proof (US_Beta (ren_utm shift ⌊ e ⌋) UTru UV_True) as Hs.
    rewrite usubst1_shift in Hs. exact Hs.
  - exact (US_AppL _ _ _ IH).
  - exact (US_IfTrue _ _).
  - exact (US_IfFalse _ _).
  - exact (US_If _ _ _ _ IH).
Qed.

Corollary simulation_steps e e' : e ↦F* e' -> ⌊ e ⌋ ↦ᵤ* ⌊ e' ⌋.
Proof.
  induction 1 as [e | e e1 e' H Hs IH].
  - apply USt_refl.
  - exact (USt_step _ _ _ (simulation _ _ H) IH).
Qed.
