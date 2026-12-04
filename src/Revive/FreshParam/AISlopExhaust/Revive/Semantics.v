(* Small-step operational semantics of PL.
   Closed computations only; values never step. No store.
   Types are substituted at runtime. Error absorbs one frame per step,
   and its annotation tracks the type of what remains. *)

Require Import Revive.gen.unscoped Revive.PL.

(* ---------- Single-variable substitutions ---------- *)

Definition substV (M : comp) (V : val) : comp :=          (* M[V/x] *)
  subst_comp var_vty var_cty (scons V var_val) M.
Definition substVV (M : comp) (V W : val) : comp :=       (* M[V/x, W/y],  y = var 0 *)
  subst_comp var_vty var_cty (scons W (scons V var_val)) M.
Definition substTV (M : comp) (A : vty) : comp :=         (* M[A/X] *)
  subst_comp (scons A var_vty) var_cty var_val M.
Definition substTC (M : comp) (B : cty) : comp :=         (* M[B̲/X̲] *)
  subst_comp var_vty (scons B var_cty) var_val M.

(* ---------- Head reductions ---------- *)

Inductive base : comp -> comp -> Prop :=
| B_Force M :         base (Force (Thunk M)) M
| B_Lam A M V :       base (App (Lam A M) V) (substV M V)
| B_TLam M A :        base (TApp (TLam M) A) (substTV M A)
| B_CLam M B :        base (CApp (CLam M) B) (substTC M B)
| B_True M N :        base (RecBool VTrue M N) M
| B_False M N :       base (RecBool VFalse M N) N
| B_Z M N :           base (RecNat VZ M N) M
| B_S V M N :         base (RecNat (VS V) M N) (substV N (Thunk (RecNat V M N)))
| B_Prod V W M :      base (RecProd (Pair V W) M) (substVV M V W)
| B_ErrApp A B V :    base (App (Err (TArr A B)) V) (Err B)
| B_ErrTApp B A :     base (TApp (Err (TAll B)) A) (Err (instV B A))
| B_ErrCApp B B' :    base (CApp (Err (TCAll B)) B') (Err (instC B B')).

(* ---------- Reduction under the head spine ---------- *)

(* The three congruence rules are the stack frames  • V,  •[A],  •[B̲]. *)
Reserved Notation "M ↦ M'" (at level 70).

Inductive step : comp -> comp -> Prop :=
| S_Base M M' :    base M M' -> M ↦ M'
| S_App M M' V :   M ↦ M' -> App M V ↦ App M' V
| S_TApp M M' A :  M ↦ M' -> TApp M A ↦ TApp M' A
| S_CApp M M' B :  M ↦ M' -> CApp M B ↦ CApp M' B
where "M ↦ M'" := (step M M').

(* ---------- Terminal computations ---------- *)

(* Absurd B̲ is a function constant; no closed value of type 0 can reach it. *)
Definition terminal (M : comp) : Prop :=
  match M with
  | Lam _ _ | TLam _ | CLam _ | Absurd _ | Hault _ | Err _ => True
  | _ => False
  end.

(* ---------- Determinism ---------- *)

Lemma base_det M M1 M2 : base M M1 -> base M M2 -> M1 = M2.
Proof. intros H1 H2; destruct H1; inversion H2; subst; reflexivity. Qed.

Lemma terminal_no_step M M' : terminal M -> ~ M ↦ M'.
Proof.
  destruct M; cbn; try contradiction; intros _ H;
    inversion H; subst; match goal with Hb : base _ _ |- _ => inversion Hb end.
Qed.

Theorem step_det M M1 M2 : M ↦ M1 -> M ↦ M2 -> M1 = M2.
Proof.
  intros H1; revert M2; induction H1; intros M2 H2; inversion H2; subst.
  all: first
    [ solve [eapply base_det; eassumption]
    | solve [f_equal; auto]
    | exfalso;
      match goal with Hb : base _ _ |- _ => inversion Hb; subst end;
      match goal with Hs : _ ↦ _ |- _ =>
        eapply terminal_no_step; [|exact Hs]; exact I
      end ].
Qed.

(* ---------- Multi-step reduction ---------- *)

Reserved Notation "M ↦* M'" (at level 70).

Inductive steps : comp -> comp -> Prop :=
| St_refl M :          M ↦* M
| St_step M M' M'' :   M ↦ M' -> M' ↦* M'' -> M ↦* M''
where "M ↦* M'" := (steps M M').
