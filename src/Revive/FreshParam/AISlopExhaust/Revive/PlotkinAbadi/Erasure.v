(* Erasure ⌊t⌋ deletes types from a System F term, giving an untyped realizer.
     ⌊x⌋ = x            ⌊λx:A. t⌋ = λ.⌊t⌋        ⌊t u⌋ = ⌊t⌋ ⌊u⌋
     ⌊ΛX. t⌋ = λ.⌊t⌋↑    ⌊t [A]⌋ = ⌊t⌋ true      booleans and if map to themselves
   A type abstraction becomes a thunk; the thunk's binder is unused, so ⌊t⌋ is shifted past it. *)

Require Import Revive.gen.unscoped.
From Revive.PlotkinAbadi Require Export Terms Semantics.

Fixpoint erase (t : tm) : utm :=
  match t with
  | var_tm x => var_utm x
  | Lam _ t => ULam (erase t)
  | App t u => UApp (erase t) (erase u)
  | TLam t => ULam (ren_utm shift (erase t))
  | TApp t _ => UApp (erase t) UTru
  | Tru => UTru
  | Fls => UFls
  | If t t1 t2 => UIf (erase t) (erase t1) (erase t2)
  end.

Notation "⌊ t ⌋" := (erase t).

(* ⌊ΛX. λx:X. x⌋ = λ. λ. 0 *)
Example erase_poly_id : ⌊ TLam (Lam (var_ty 0) (var_tm 0)) ⌋ = ULam (ULam (var_utm 0)).
Proof. reflexivity. Qed.

(* ---------- Erasure commutes with renaming and substitution ---------- *)

(* type renaming disappears; term renaming carries over *)
Lemma erase_ren t : forall ξty ξtm, ⌊ ren_tm ξty ξtm t ⌋ = ren_utm ξtm ⌊ t ⌋.
Proof.
  induction t as [n | A t IH | t1 IH1 t2 IH2 | t IH | t IH B | | | t IH t1 IH1 t2 IH2];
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
Lemma erase_subst t : forall σty σtm,
  ⌊ subst_tm σty σtm t ⌋ = subst_utm (fun x => ⌊ σtm x ⌋) ⌊ t ⌋.
Proof.
  induction t as [n | A t IH | t1 IH1 t2 IH2 | t IH | t IH B | | | t IH t1 IH1 t2 IH2];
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

(* ⌊t[u/x]⌋ = ⌊t⌋[⌊u⌋/x] *)
Lemma erase_subst1 t u : ⌊ subst1 t u ⌋ = usubst1 ⌊ t ⌋ ⌊ u ⌋.
Proof.
  unfold subst1, usubst1. rewrite erase_subst. apply ext_utm. intros [|x]; reflexivity.
Qed.

(* ⌊t[A/X]⌋ = ⌊t⌋ *)
Lemma erase_tsubst1 t A : ⌊ tsubst1 t A ⌋ = ⌊ t ⌋.
Proof.
  unfold tsubst1. rewrite erase_subst. apply idSubst_utm. intros x. reflexivity.
Qed.

(* forcing a thunk: the argument fills a variable that t↑ does not use *)
Lemma usubst1_shift t u : usubst1 (ren_utm shift t) u = t.
Proof.
  unfold usubst1. rewrite renSubst_utm. apply idSubst_utm. intros x. reflexivity.
Qed.
