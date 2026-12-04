(* The Plotkin–Abadi logic for parametric polymorphism over System F, as a higher-order logic.
   Prop is a logical type: predicates have type A → Prop, relations A → B → Prop.
     τ ::= Prop | A → τ | τ → τ                                   logical types
     e, φ ::= p | λx:A. e | e t | λp:τ. e | e e'                   logical terms
            | t =_A u | φ ⇒ ψ | ∀x:A. φ | ∀p:τ. φ | ∀X. φ          (propositions have type Prop)
   Judgments:  Γ ⨾ Δ ⊢ₗ e : τ   (logical typing)    Γ ⨾ Δ ∣ Φ ⊢ φ   (derivations)
   Γ types the program term variables, Δ the logical variables, Φ lists hypotheses.
   ⊥, ∧, ∨ and ∃ are encoded with ∀p:Prop; their rules are derived at the end. *)

From Stdlib Require Import List.
Require Import Revive.gen.unscoped.
From Revive.PlotkinAbadi Require Export Terms.
Import ListNotations.

(* ---------- Binders: shifting and instantiation ---------- *)

(* shift one variable sort in a logical term, for going under a binder of that sort *)
Definition lift_tm  (e : ltm) : ltm := ren_ltm id shift id e.
Definition lift_ty  (e : ltm) : ltm := ren_ltm shift id id e.
Definition lift_ltm (e : ltm) : ltm := ren_ltm id id shift e.

(* logical contexts under a type binder *)
Definition shiftL (Δ : list lty) : list lty := map (ren_lty shift) Δ.

(* instantiate the innermost variable of one sort: e[t/x], e[A/X], e[e'/p] *)
Definition instP_tm  (e : ltm) (t : tm)  : ltm := subst_ltm var_ty (scons t var_tm) var_ltm e.
Definition instP_ty  (e : ltm) (A : ty)  : ltm := subst_ltm (scons A var_ty) var_tm var_ltm e.
Definition instP_ltm (e : ltm) (e' : ltm) : ltm := subst_ltm var_ty var_tm (scons e' var_ltm) e.

(* ---------- Encoded connectives ---------- *)

(* p = var_ltm 0 is the bound proposition variable of ∀p:Prop *)
Definition PFalse : ltm := PAllL LProp (var_ltm 0).
Definition PAnd (φ ψ : ltm) : ltm :=
  PAllL LProp (PImp (PImp (lift_ltm φ) (PImp (lift_ltm ψ) (var_ltm 0))) (var_ltm 0)).
Definition POr (φ ψ : ltm) : ltm :=
  PAllL LProp (PImp (PImp (lift_ltm φ) (var_ltm 0)) (PImp (PImp (lift_ltm ψ) (var_ltm 0)) (var_ltm 0))).
Definition PExV (A : ty) (φ : ltm) : ltm :=
  PAllL LProp (PImp (PAllV A (PImp (lift_ltm φ) (var_ltm 0))) (var_ltm 0)).
Definition PExT (φ : ltm) : ltm :=
  PAllL LProp (PImp (PAllT (PImp (lift_ltm φ) (var_ltm 0))) (var_ltm 0)).
(* inside, q = var_ltm 0 is the witness and p = var_ltm 1; φ's outer logical variables skip p *)
Definition PExL (τ : lty) (φ : ltm) : ltm :=
  PAllL LProp (PImp (PAllL τ (PImp (ren_ltm id id (up_ren shift) φ) (var_ltm 1))) (var_ltm 0)).

Definition PTrue : ltm := PImp PFalse PFalse.
Definition PNot (φ : ltm) : ltm := PImp φ PFalse.
Definition PIff (φ ψ : ltm) : ltm := PAnd (PImp φ ψ) (PImp ψ φ).

(* applying a relation to two terms *)
Definition app2 (R : ltm) (t u : tm) : ltm := LAppT (LAppT R t) u.

(* ---------- Notation ---------- *)

Declare Scope prop_scope.
Delimit Scope prop_scope with P.
Bind Scope prop_scope with ltm.

Notation "⊥" := PFalse : prop_scope.
Notation "⊤" := PTrue : prop_scope.
Notation "¬ φ" := (PNot φ) (at level 75, right associativity) : prop_scope.
Notation "φ ∧ ψ" := (PAnd φ ψ) (at level 80, right associativity) : prop_scope.
Notation "φ ∨ ψ" := (POr φ ψ) (at level 85, right associativity) : prop_scope.
Notation "φ ⇒ ψ" := (PImp φ ψ) (at level 90, right associativity) : prop_scope.
Notation "φ ⟺ ψ" := (PIff φ ψ) (at level 95, no associativity) : prop_scope.
Notation "t =[ A ] u" := (PEq A t u) (at level 70, u at next level) : prop_scope.
(* ∀x:A. φ, ∃x:A. φ: the bound program variable is var_tm 0 *)
Notation "∀ᵥ A , φ" := (PAllV A φ) (at level 97, φ at level 97, right associativity) : prop_scope.
Notation "∃ᵥ A , φ" := (PExV A φ) (at level 97, φ at level 97, right associativity) : prop_scope.
(* ∀X. φ, ∃X. φ: the bound type variable is var_ty 0 *)
Notation "∀ₜ , φ" := (PAllT φ) (at level 97, φ at level 97, right associativity) : prop_scope.
Notation "∃ₜ , φ" := (PExT φ) (at level 97, φ at level 97, right associativity) : prop_scope.
(* ∀p:τ. φ, ∃p:τ. φ: the bound logical variable is var_ltm 0 *)
Notation "∀ₗ τ , φ" := (PAllL τ φ) (at level 97, φ at level 97, right associativity) : prop_scope.
Notation "∃ₗ τ , φ" := (PExL τ φ) (at level 97, φ at level 97, right associativity) : prop_scope.

Open Scope prop_scope.

(* the logical type of relations between A and B *)
Definition LRel (A B : ty) : lty := LArrT A (LArrT B LProp).

(* ---------- Logical typing ---------- *)

Reserved Notation "Γ ⨾ Δ ⊢ₗ e : τ" (at level 70, Δ at next level, e at next level).

Inductive ltyped : list ty -> list lty -> ltm -> lty -> Prop :=
| L_Var Γ Δ i τ :
    nth_error Δ i = Some τ ->
    Γ ⨾ Δ ⊢ₗ var_ltm i : τ
| L_LamT Γ Δ A e τ :
    A :: Γ ⨾ Δ ⊢ₗ e : τ ->
    Γ ⨾ Δ ⊢ₗ LLamT A e : LArrT A τ
| L_AppT Γ Δ A e t τ :
    Γ ⨾ Δ ⊢ₗ e : LArrT A τ -> Γ ⊢ₜ t : A ->
    Γ ⨾ Δ ⊢ₗ LAppT e t : τ
| L_LamL Γ Δ τ e σ :
    Γ ⨾ τ :: Δ ⊢ₗ e : σ ->
    Γ ⨾ Δ ⊢ₗ LLamL τ e : LArrL τ σ
| L_AppL Γ Δ τ σ e e' :
    Γ ⨾ Δ ⊢ₗ e : LArrL τ σ -> Γ ⨾ Δ ⊢ₗ e' : τ ->
    Γ ⨾ Δ ⊢ₗ LAppL e e' : σ
| L_Eq Γ Δ A t u :
    Γ ⊢ₜ t : A -> Γ ⊢ₜ u : A ->
    Γ ⨾ Δ ⊢ₗ (t =[A] u) : LProp
| L_Imp Γ Δ φ ψ :
    Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⊢ₗ ψ : LProp ->
    Γ ⨾ Δ ⊢ₗ (φ ⇒ ψ) : LProp
| L_AllV Γ Δ A φ :
    A :: Γ ⨾ Δ ⊢ₗ φ : LProp ->
    Γ ⨾ Δ ⊢ₗ (∀ᵥ A, φ) : LProp
| L_AllL Γ Δ τ φ :
    Γ ⨾ τ :: Δ ⊢ₗ φ : LProp ->
    Γ ⨾ Δ ⊢ₗ (∀ₗ τ, φ) : LProp
| L_AllT Γ Δ φ :
    shiftT Γ ⨾ shiftL Δ ⊢ₗ φ : LProp ->
    Γ ⨾ Δ ⊢ₗ (∀ₜ, φ) : LProp
where "Γ ⨾ Δ ⊢ₗ e : τ" := (ltyped Γ Δ e τ).

(* ---------- β-conversion of logical terms ---------- *)

(* one β-step anywhere in a logical term *)
Inductive lstep : ltm -> ltm -> Prop :=
| LS_BetaT A e t :     lstep (LAppT (LLamT A e) t) (instP_tm e t)
| LS_BetaL τ e e' :    lstep (LAppL (LLamL τ e) e') (instP_ltm e e')
| LS_LamT A e e' :     lstep e e' -> lstep (LLamT A e) (LLamT A e')
| LS_AppT e e' t :     lstep e e' -> lstep (LAppT e t) (LAppT e' t)
| LS_LamL τ e e' :     lstep e e' -> lstep (LLamL τ e) (LLamL τ e')
| LS_AppL1 e1 e1' e2 : lstep e1 e1' -> lstep (LAppL e1 e2) (LAppL e1' e2)
| LS_AppL2 e1 e2 e2' : lstep e2 e2' -> lstep (LAppL e1 e2) (LAppL e1 e2')
| LS_Imp1 φ φ' ψ :     lstep φ φ' -> lstep (φ ⇒ ψ) (φ' ⇒ ψ)
| LS_Imp2 φ ψ ψ' :     lstep ψ ψ' -> lstep (φ ⇒ ψ) (φ ⇒ ψ')
| LS_AllV A φ φ' :     lstep φ φ' -> lstep (∀ᵥ A, φ) (∀ᵥ A, φ')
| LS_AllL τ φ φ' :     lstep φ φ' -> lstep (∀ₗ τ, φ) (∀ₗ τ, φ')
| LS_AllT φ φ' :       lstep φ φ' -> lstep (∀ₜ, φ) (∀ₜ, φ').

(* β-conversion: the equivalence generated by lstep *)
Inductive lconv : ltm -> ltm -> Prop :=
| LC_Step e e' :       lstep e e' -> lconv e e'
| LC_Refl e :          lconv e e
| LC_Sym e e' :        lconv e e' -> lconv e' e
| LC_Trans e e' e'' :  lconv e e' -> lconv e' e'' -> lconv e e''.

(* ---------- Conversion by computation ---------- *)

(* conversion is a congruence: a context f that preserves one step preserves conversion *)
Lemma lconv_ctx (f : ltm -> ltm) :
  (forall e e', lstep e e' -> lstep (f e) (f e')) ->
  forall e e', lconv e e' -> lconv (f e) (f e').
Proof.
  intros Hf e e' H. induction H.
  - apply LC_Step, Hf. assumption.
  - apply LC_Refl.
  - apply LC_Sym. assumption.
  - eapply LC_Trans; eassumption.
Qed.

(* one pass: reduce inside every subterm, then contract the redex at the root if one appears *)
Fixpoint par (e : ltm) : ltm :=
  match e with
  | var_ltm i => var_ltm i
  | LLamT A b => LLamT A (par b)
  | LAppT e1 t =>
      match par e1 with
      | LLamT _ b => instP_tm b t
      | e1' => LAppT e1' t
      end
  | LLamL τ b => LLamL τ (par b)
  | LAppL e1 e2 =>
      match par e1 with
      | LLamL _ b => instP_ltm b (par e2)
      | e1' => LAppL e1' (par e2)
      end
  | PEq A t u => PEq A t u
  | PImp φ ψ => PImp (par φ) (par ψ)
  | PAllV A φ => PAllV A (par φ)
  | PAllL τ φ => PAllL τ (par φ)
  | PAllT φ => PAllT (par φ)
  end.

Lemma par_conv e : lconv e (par e).
Proof.
  induction e as [i | A b IH | e1 IH t | τ b IH | e1 IH1 e2 IH2 | A t u | φ IHφ ψ IHψ
                 | A φ IH | τ φ IH | φ IH]; cbn [par].
  - apply LC_Refl.
  - exact (lconv_ctx (LLamT A) (fun _ _ H => LS_LamT _ _ _ H) _ _ IH).
  - (* first reduce the function, then contract if it became a λ *)
    pose proof (lconv_ctx (fun x => LAppT x t) (fun _ _ H => LS_AppT _ _ _ H) _ _ IH) as H.
    destruct (par e1); try exact H.
    exact (LC_Trans _ _ _ H (LC_Step _ _ (LS_BetaT _ _ _))).
  - exact (lconv_ctx (LLamL τ) (fun _ _ H => LS_LamL _ _ _ H) _ _ IH).
  - pose proof (LC_Trans _ _ _
      (lconv_ctx (fun x => LAppL x e2) (fun _ _ H => LS_AppL1 _ _ _ H) _ _ IH1)
      (lconv_ctx (fun x => LAppL (par e1) x) (fun _ _ H => LS_AppL2 _ _ _ H) _ _ IH2)) as H.
    destruct (par e1); try exact H.
    exact (LC_Trans _ _ _ H (LC_Step _ _ (LS_BetaL _ _ _))).
  - apply LC_Refl.
  - exact (LC_Trans _ _ _
      (lconv_ctx (fun x => PImp x ψ) (fun _ _ H => LS_Imp1 _ _ _ H) _ _ IHφ)
      (lconv_ctx (fun x => PImp (par φ) x) (fun _ _ H => LS_Imp2 _ _ _ H) _ _ IHψ)).
  - exact (lconv_ctx (PAllV A) (fun _ _ H => LS_AllV _ _ _ H) _ _ IH).
  - exact (lconv_ctx (PAllL τ) (fun _ _ H => LS_AllL _ _ _ H) _ _ IH).
  - exact (lconv_ctx PAllT (fun _ _ H => LS_AllT _ _ H) _ _ IH).
Qed.

(* n passes *)
Definition nf (n : nat) (e : ltm) : ltm := Nat.iter n par e.

Lemma nf_conv n e : lconv e (nf n e).
Proof.
  induction n as [| n IH]; cbn [nf Nat.iter].
  - apply LC_Refl.
  - exact (LC_Trans _ _ _ IH (par_conv _)).
Qed.

(* ---------- Relational interpretation of types ---------- *)

(* each type variable X ↦ (tyL X, tyR X, relv X : LRel (tyL X) (tyR X)) *)
Record renv := REnv { tyL : nat -> ty; tyR : nat -> ty; relv : nat -> ltm }.

(* the two sides of a type under ρ *)
Definition tL (ρ : renv) (A : ty) : ty := subst_ty (tyL ρ) A.
Definition tR (ρ : renv) (A : ty) : ty := subst_ty (tyR ρ) A.

Definition sh2 (n : nat) : nat := S (S n).

(* ρ under k new program term binders *)
Definition envTm (k : nat) (ρ : renv) : renv :=
  REnv (tyL ρ) (tyR ρ) (fun n => ren_ltm id (fun m => k + m) id (relv ρ n)).

(* ρ under  ∀Y. ∀Z. ∀R : Y → Z → Prop  with  X ↦ (Y, Z, R):  Y = var_ty 1, Z = var_ty 0, R = var_ltm 0 *)
Definition extT (ρ : renv) : renv := REnv
  (scons (var_ty 1) (fun n => ren_ty sh2 (tyL ρ n)))
  (scons (var_ty 0) (fun n => ren_ty sh2 (tyR ρ n)))
  (scons (var_ltm 0) (fun n => ren_ltm sh2 id shift (relv ρ n))).

(* the equality relation at A:  λx:A. λy:A. x =_A y *)
Definition eqR (A : ty) : ltm := LLamT A (LLamT A (var_tm 1 =[A] var_tm 0)).

(* the identity environment: every type variable is itself, related by equality *)
Definition eqEnv : renv := REnv var_ty var_ty (fun X => eqR (var_ty X)).

(* relT A ρ : LRel (tL ρ A) (tR ρ A), a logical term in the context of ρ *)
Fixpoint relT (A : ty) (ρ : renv) {struct A} : ltm :=
  match A with
  | var_ty X => relv ρ X
  | TBool => eqR TBool
  | TArr A1 A2 =>
      (* λf g. ∀v w. A1[ρ] v w ⇒ A2[ρ] (f v) (g w);   f = 3, g = 2, v = 1, w = 0 *)
      LLamT (tL ρ (TArr A1 A2)) (LLamT (tR ρ (TArr A1 A2))
        (∀ᵥ tL ρ A1, ∀ᵥ tR ρ A1,
           app2 (relT A1 (envTm 4 ρ)) (var_tm 1) (var_tm 0) ⇒
           app2 (relT A2 (envTm 4 ρ)) (App (var_tm 3) (var_tm 1)) (App (var_tm 2) (var_tm 0))))
  | TAll A1 =>
      (* λf g. ∀Y Z. ∀R : Y → Z → Prop. A1[ρ, X ↦ (Y, Z, R)] (f [Y]) (g [Z]) *)
      LLamT (tL ρ (TAll A1)) (LLamT (tR ρ (TAll A1))
        (∀ₜ, ∀ₜ, ∀ₗ LRel (var_ty 1) (var_ty 0),
           app2 (relT A1 (extT (envTm 2 ρ))) (TApp (var_tm 1) (var_ty 1)) (TApp (var_tm 0) (var_ty 0))))
  end.

(* the relation of ∀X. X → X at the identity environment, computed:
     λf g. ∀Y Z. ∀R : Y → Z → Prop. (λf' g'. ∀v w. R v w ⇒ R (f' v) (g' w)) (f [Y]) (g [Z]) *)
Example relT_id :
  relT (TAll (TArr (var_ty 0) (var_ty 0))) eqEnv =
  LLamT (TAll (TArr (var_ty 0) (var_ty 0))) (LLamT (TAll (TArr (var_ty 0) (var_ty 0)))
    (∀ₜ, ∀ₜ, ∀ₗ LRel (var_ty 1) (var_ty 0),
       app2 (LLamT (TArr (var_ty 1) (var_ty 1)) (LLamT (TArr (var_ty 0) (var_ty 0))
               (∀ᵥ var_ty 1, ∀ᵥ var_ty 0,
                  app2 (var_ltm 0) (var_tm 1) (var_tm 0) ⇒
                  app2 (var_ltm 0) (App (var_tm 3) (var_tm 1)) (App (var_tm 2) (var_tm 0)))))
            (TApp (var_tm 1) (var_ty 1)) (TApp (var_tm 0) (var_ty 0)))).
Proof. reflexivity. Qed.

(* ---------- Derivations: primitive rules ---------- *)

Reserved Notation "Γ ⨾ Δ ∣ Φ ⊢ φ" (at level 70, Δ at next level, Φ at next level, φ at level 98).

Inductive deriv : list ty -> list lty -> list ltm -> ltm -> Prop :=
| D_Hyp Γ Δ Φ φ :
    In φ Φ ->
    Γ ⨾ Δ ∣ Φ ⊢ φ
(* β-conversion *)
| D_Conv Γ Δ Φ φ ψ :
    Γ ⨾ Δ ∣ Φ ⊢ φ -> lconv φ ψ ->
    Γ ⨾ Δ ∣ Φ ⊢ ψ
(* implication *)
| D_ImpI Γ Δ Φ φ ψ :  Γ ⨾ Δ ∣ φ :: Φ ⊢ ψ -> Γ ⨾ Δ ∣ Φ ⊢ φ ⇒ ψ
| D_ImpE Γ Δ Φ φ ψ :  Γ ⨾ Δ ∣ Φ ⊢ φ ⇒ ψ -> Γ ⨾ Δ ∣ Φ ⊢ φ -> Γ ⨾ Δ ∣ Φ ⊢ ψ
(* ∀ over program terms *)
| D_AllVI Γ Δ Φ A φ :
    A :: Γ ⨾ Δ ∣ map lift_tm Φ ⊢ φ ->
    Γ ⨾ Δ ∣ Φ ⊢ ∀ᵥ A, φ
| D_AllVE Γ Δ Φ A φ t :
    Γ ⨾ Δ ∣ Φ ⊢ ∀ᵥ A, φ -> Γ ⊢ₜ t : A ->
    Γ ⨾ Δ ∣ Φ ⊢ instP_tm φ t
(* ∀ over logical terms: propositions, predicates, relations, ... *)
| D_AllLI Γ Δ Φ τ φ :
    Γ ⨾ τ :: Δ ∣ map lift_ltm Φ ⊢ φ ->
    Γ ⨾ Δ ∣ Φ ⊢ ∀ₗ τ, φ
| D_AllLE Γ Δ Φ τ φ e :
    Γ ⨾ Δ ∣ Φ ⊢ ∀ₗ τ, φ -> Γ ⨾ Δ ⊢ₗ e : τ ->
    Γ ⨾ Δ ∣ Φ ⊢ instP_ltm φ e
(* ∀ over types *)
| D_AllTI Γ Δ Φ φ :
    shiftT Γ ⨾ shiftL Δ ∣ map lift_ty Φ ⊢ φ ->
    Γ ⨾ Δ ∣ Φ ⊢ ∀ₜ, φ
| D_AllTE Γ Δ Φ φ A :
    Γ ⨾ Δ ∣ Φ ⊢ ∀ₜ, φ ->
    Γ ⨾ Δ ∣ Φ ⊢ instP_ty φ A
(* equality: reflexivity and Leibniz substitution *)
| D_Refl Γ Δ Φ A t :
    Γ ⊢ₜ t : A ->
    Γ ⨾ Δ ∣ Φ ⊢ t =[A] t
| D_Subst Γ Δ Φ A t u φ :                (* t = u and φ[t/x] give φ[u/x] *)
    Γ ⨾ Δ ∣ Φ ⊢ t =[A] u -> Γ ⨾ Δ ∣ Φ ⊢ instP_tm φ t ->
    Γ ⨾ Δ ∣ Φ ⊢ instP_tm φ u
(* equational theory of System F: β, η, ξ *)
| D_Beta Γ Δ Φ A B t u :                 (* (λx:A. t) u = t[u/x] *)
    A :: Γ ⊢ₜ t : B -> Γ ⊢ₜ u : A ->
    Γ ⨾ Δ ∣ Φ ⊢ App (Lam A t) u =[B] subst1 t u
| D_TBeta Γ Δ Φ A B t :                  (* (ΛX. t) [B] = t[B/X] *)
    shiftT Γ ⊢ₜ t : A ->
    Γ ⨾ Δ ∣ Φ ⊢ TApp (TLam t) B =[ty_inst A B] tsubst1 t B
| D_IfTrue Γ Δ Φ A t1 t2 :
    Γ ⊢ₜ t1 : A -> Γ ⊢ₜ t2 : A ->
    Γ ⨾ Δ ∣ Φ ⊢ If Tru t1 t2 =[A] t1
| D_IfFalse Γ Δ Φ A t1 t2 :
    Γ ⊢ₜ t1 : A -> Γ ⊢ₜ t2 : A ->
    Γ ⨾ Δ ∣ Φ ⊢ If Fls t1 t2 =[A] t2
| D_EtaArr Γ Δ Φ A B t :                 (* t = λx:A. t x *)
    Γ ⊢ₜ t : TArr A B ->
    Γ ⨾ Δ ∣ Φ ⊢ t =[TArr A B] Lam A (App (ren_tm id shift t) (var_tm 0))
| D_EtaAll Γ Δ Φ A t :                   (* t = ΛX. t [X] *)
    Γ ⊢ₜ t : TAll A ->
    Γ ⨾ Δ ∣ Φ ⊢ t =[TAll A] TLam (TApp (ren_tm shift id t) (var_ty 0))
| D_XiLam Γ Δ Φ A B t u :
    A :: Γ ⨾ Δ ∣ map lift_tm Φ ⊢ t =[B] u ->
    Γ ⨾ Δ ∣ Φ ⊢ Lam A t =[TArr A B] Lam A u
| D_XiTLam Γ Δ Φ A t u :
    shiftT Γ ⨾ shiftL Δ ∣ map lift_ty Φ ⊢ t =[A] u ->
    Γ ⨾ Δ ∣ Φ ⊢ TLam t =[TAll A] TLam u
(* booleans: induction and distinctness *)
| D_IndB Γ Δ Φ φ :
    Γ ⨾ Δ ∣ Φ ⊢ instP_tm φ Tru -> Γ ⨾ Δ ∣ Φ ⊢ instP_tm φ Fls ->
    Γ ⨾ Δ ∣ Φ ⊢ ∀ᵥ TBool, φ
| D_TrueNeFalse Γ Δ Φ :
    Γ ⨾ Δ ∣ Φ ⊢ ¬ (Tru =[TBool] Fls)
(* identity extension: at the identity environment, A's relation is equality at A *)
| D_IdExt Γ Δ Φ A t u :
    Γ ⊢ₜ t : A -> Γ ⊢ₜ u : A ->
    Γ ⨾ Δ ∣ Φ ⊢ app2 (relT A eqEnv) t u ⟺ t =[A] u
where "Γ ⨾ Δ ∣ Φ ⊢ φ" := (deriv Γ Δ Φ φ).

(* ---------- Working up to conversion ---------- *)

(* to prove φ, prove its normal form; and a proof of φ proves its normal form *)
Lemma D_NfI Γ Δ Φ φ n : Γ ⨾ Δ ∣ Φ ⊢ nf n φ -> Γ ⨾ Δ ∣ Φ ⊢ φ.
Proof. intros H. exact (D_Conv _ _ _ _ _ H (LC_Sym _ _ (nf_conv n φ))). Qed.

Lemma D_NfE Γ Δ Φ φ n : Γ ⨾ Δ ∣ Φ ⊢ φ -> Γ ⨾ Δ ∣ Φ ⊢ nf n φ.
Proof. intros H. exact (D_Conv _ _ _ _ _ H (nf_conv n φ)). Qed.

(* ---------- Structural rule: weakening by hypotheses ---------- *)

Lemma weaken Γ Δ Φ φ :
  Γ ⨾ Δ ∣ Φ ⊢ φ -> forall Φ', incl Φ Φ' -> Γ ⨾ Δ ∣ Φ' ⊢ φ.
Proof.
  induction 1; intros Φ' Hi.
  - (* Hyp *)      apply D_Hyp, Hi. assumption.
  - (* Conv *)     eapply D_Conv; eauto.
  - (* ImpI *)     apply D_ImpI, IHderiv. apply incl_cons; [left; reflexivity | apply incl_tl, Hi].
  - (* ImpE *)     eapply D_ImpE; eauto.
  - (* AllVI *)    apply D_AllVI, IHderiv, incl_map, Hi.
  - (* AllVE *)    eapply D_AllVE; eauto.
  - (* AllLI *)    apply D_AllLI, IHderiv, incl_map, Hi.
  - (* AllLE *)    eapply D_AllLE; eauto.
  - (* AllTI *)    apply D_AllTI, IHderiv, incl_map, Hi.
  - (* AllTE *)    apply D_AllTE; auto.
  - (* Refl *)     apply D_Refl; assumption.
  - (* Subst *)    eapply D_Subst; eauto.
  - (* Beta *)     apply D_Beta; assumption.
  - (* TBeta *)    apply D_TBeta; assumption.
  - (* IfTrue *)   apply D_IfTrue; assumption.
  - (* IfFalse *)  apply D_IfFalse; assumption.
  - (* EtaArr *)   apply D_EtaArr; assumption.
  - (* EtaAll *)   apply D_EtaAll; assumption.
  - (* XiLam *)    apply D_XiLam, IHderiv, incl_map, Hi.
  - (* XiTLam *)   apply D_XiTLam, IHderiv, incl_map, Hi.
  - (* IndB *)     apply D_IndB; auto.
  - (* TrueNeFalse *) apply D_TrueNeFalse.
  - (* IdExt *)    apply D_IdExt; assumption.
Qed.

(* ---------- Derived equality rules: symmetry, transitivity, congruence ---------- *)

(* substituting into a shifted term gives it back *)
Lemma subst1_shift t u : subst_tm var_ty (scons u var_tm) (ren_tm id shift t) = t.
Proof. rewrite renSubst_tm. apply idSubst_tm; intros x; reflexivity. Qed.

Lemma subst_ty_id A : subst_ty var_ty A = A.
Proof. apply idSubst_ty. intros x. reflexivity. Qed.

(* congruence: from t = u conclude c[t] = c[u], for a program context c with hole var_tm 0.
   Leibniz with  φ := c[t]↑ =_B c,  since φ[t] is c[t] = c[t] and φ[u] is c[t] = c[u]. *)
Lemma eq_cong Γ Δ Φ A B c t u :
  Γ ⊢ₜ subst1 c t : B ->
  Γ ⨾ Δ ∣ Φ ⊢ t =[A] u ->
  Γ ⨾ Δ ∣ Φ ⊢ subst1 c t =[B] subst1 c u.
Proof.
  intros Hc H.
  pose proof (D_Subst _ _ _ _ _ _ (PEq B (ren_tm id shift (subst1 c t)) c) H) as H1.
  unfold instP_tm in H1. cbn [subst_ltm] in H1.
  rewrite !subst_ty_id, !subst1_shift in H1.
  apply H1. apply D_Refl. exact Hc.
Qed.

(* symmetry: Leibniz with  φ := x =_A t↑ *)
Lemma eq_sym Γ Δ Φ A t u :
  Γ ⊢ₜ t : A ->
  Γ ⨾ Δ ∣ Φ ⊢ t =[A] u ->
  Γ ⨾ Δ ∣ Φ ⊢ u =[A] t.
Proof.
  intros Ht H.
  pose proof (D_Subst _ _ _ _ _ _ (PEq A (var_tm 0) (ren_tm id shift t)) H) as H1.
  unfold instP_tm in H1. cbn [subst_ltm subst_tm] in H1.
  rewrite !subst_ty_id, !subst1_shift in H1.
  apply H1. apply D_Refl. exact Ht.
Qed.

(* transitivity: Leibniz with  φ := t↑ =_A x *)
Lemma eq_trans Γ Δ Φ A t u v :
  Γ ⨾ Δ ∣ Φ ⊢ t =[A] u ->
  Γ ⨾ Δ ∣ Φ ⊢ u =[A] v ->
  Γ ⨾ Δ ∣ Φ ⊢ t =[A] v.
Proof.
  intros H1 H2.
  pose proof (D_Subst _ _ _ _ _ _ (PEq A (ren_tm id shift t) (var_tm 0)) H2) as H.
  unfold instP_tm in H. cbn [subst_ltm subst_tm] in H.
  rewrite !subst_ty_id, !subst1_shift in H.
  exact (H H1).
Qed.

(* congruence in function position:  f = g  gives  f a = g a *)
Lemma eq_app_l Γ Δ Φ A B f g a :
  Γ ⊢ₜ f : TArr A B -> Γ ⊢ₜ a : A ->
  Γ ⨾ Δ ∣ Φ ⊢ f =[TArr A B] g ->
  Γ ⨾ Δ ∣ Φ ⊢ App f a =[B] App g a.
Proof.
  intros Hf Ha H.
  pose proof (eq_cong Γ Δ Φ (TArr A B) B (App (var_tm 0) (ren_tm id shift a)) f g) as Hc.
  unfold subst1 in Hc. cbn [subst_tm] in Hc. rewrite !subst1_shift in Hc.
  apply Hc; [econstructor; eassumption | exact H].
Qed.

(* ---------- Derived β laws for × and ∃ ---------- *)

(* the body of pair after instantiating its ∀Z at C *)
Lemma pair_body_inst A B C a b :
  tsubst1 (Lam (ProdK A B) (App (App (var_tm 0) (ren_tm shift shift a)) (ren_tm shift shift b))) C
  = Lam (TArr A (TArr B C)) (App (App (var_tm 0) (ren_tm id shift a)) (ren_tm id shift b)).
Proof.
  unfold tsubst1, ProdK. cbn [subst_tm subst_ty].
  fold (ty_inst (ren_ty shift A) C) (ty_inst (ren_ty shift B) C). rewrite !ty_inst_shift.
  (* the components lose their type shift and keep their term shift *)
  rewrite !renSubst_tm, !rinstInst'_tm. do 3 f_equal; apply ext_tm; intros x; reflexivity.
Qed.

(* pfst (a, b) = a:  type β, β with the projection, then two β steps inside it *)
Lemma pfst_beta Γ Δ Φ A B a b :
  Γ ⊢ₜ a : A -> Γ ⊢ₜ b : B ->
  Γ ⨾ Δ ∣ Φ ⊢ pfst A B (pair A B a b) =[A] a.
Proof.
  intros Ha Hb. unfold pfst, pair.
  set (k := Lam A (Lam B (var_tm 1))).
  assert (Hk : Γ ⊢ₜ k : TArr A (TArr B A)) by (repeat econstructor).
  (* (ΛZ. λk'. k' a b) [A] = λk'. k' a b *)
  apply (eq_trans _ _ _ _ _ (App (Lam (TArr A (TArr B A))
                                      (App (App (var_tm 0) (ren_tm id shift a)) (ren_tm id shift b))) k)).
  { apply (eq_app_l _ _ _ (TArr A (TArr B A))); [| exact Hk |].
    - rewrite <- prod_inst. apply T_TApp, T_Pair; assumption.
    - rewrite <- pair_body_inst, <- prod_inst. apply D_TBeta, pair_body_typed; assumption. }
  (* (λk'. k' a b) k = k a b *)
  apply (eq_trans _ _ _ _ _ (App (App k a) b)).
  { pose proof (D_Beta Γ Δ Φ (TArr A (TArr B A)) A
                  (App (App (var_tm 0) (ren_tm id shift a)) (ren_tm id shift b)) k) as H.
    unfold subst1 in H. cbn [subst_tm] in H. rewrite !subst1_shift in H.
    apply H; [| exact Hk].
    eapply T_App; [eapply T_App; [apply T_Var; reflexivity |] |]; apply typed_wk; assumption. }
  (* k a = λy:B. a *)
  apply (eq_trans _ _ _ _ _ (App (Lam B (ren_tm id shift a)) b)).
  { apply (eq_app_l _ _ _ B); [econstructor; eassumption | exact Hb |].
    pose proof (D_Beta Γ Δ Φ A (TArr B A) (Lam B (var_tm 1)) a) as H.
    unfold subst1 in H. cbn [subst_tm] in H. rewrite subst_ty_id in H.
    apply H; [repeat econstructor | exact Ha]. }
  (* (λy. a) b = a *)
  pose proof (D_Beta Γ Δ Φ B A (ren_tm id shift a) b) as H.
  unfold subst1 in H. rewrite subst1_shift in H.
  apply H; [apply typed_wk; exact Ha | exact Hb].
Qed.

(* psnd (a, b) = b *)
Lemma psnd_beta Γ Δ Φ A B a b :
  Γ ⊢ₜ a : A -> Γ ⊢ₜ b : B ->
  Γ ⨾ Δ ∣ Φ ⊢ psnd A B (pair A B a b) =[B] b.
Proof.
  intros Ha Hb. unfold psnd, pair.
  set (k := Lam A (Lam B (var_tm 0))).
  assert (Hk : Γ ⊢ₜ k : TArr A (TArr B B)) by (repeat econstructor).
  apply (eq_trans _ _ _ _ _ (App (Lam (TArr A (TArr B B))
                                      (App (App (var_tm 0) (ren_tm id shift a)) (ren_tm id shift b))) k)).
  { apply (eq_app_l _ _ _ (TArr A (TArr B B))); [| exact Hk |].
    - rewrite <- prod_inst. apply T_TApp, T_Pair; assumption.
    - rewrite <- pair_body_inst, <- prod_inst. apply D_TBeta, pair_body_typed; assumption. }
  apply (eq_trans _ _ _ _ _ (App (App k a) b)).
  { pose proof (D_Beta Γ Δ Φ (TArr A (TArr B B)) B
                  (App (App (var_tm 0) (ren_tm id shift a)) (ren_tm id shift b)) k) as H.
    unfold subst1 in H. cbn [subst_tm] in H. rewrite !subst1_shift in H.
    apply H; [| exact Hk].
    eapply T_App; [eapply T_App; [apply T_Var; reflexivity |] |]; apply typed_wk; assumption. }
  (* k a = λy:B. y *)
  apply (eq_trans _ _ _ _ _ (App (Lam B (var_tm 0)) b)).
  { apply (eq_app_l _ _ _ B); [econstructor; eassumption | exact Hb |].
    pose proof (D_Beta Γ Δ Φ A (TArr B B) (Lam B (var_tm 0)) a) as H.
    unfold subst1 in H. cbn [subst_tm] in H. rewrite subst_ty_id in H.
    apply H; [repeat econstructor | exact Ha]. }
  exact (D_Beta Γ Δ Φ B B (var_tm 0) b (T_Var (B :: Γ) 0 B eq_refl) Hb).
Qed.

(* (a, b) [C] h = h a b:  type β, then β with the continuation *)
Lemma pair_app Γ Δ Φ A B C a b h :
  Γ ⊢ₜ a : A -> Γ ⊢ₜ b : B -> Γ ⊢ₜ h : TArr A (TArr B C) ->
  Γ ⨾ Δ ∣ Φ ⊢ App (TApp (pair A B a b) C) h =[C] App (App h a) b.
Proof.
  intros Ha Hb Hh.
  apply (eq_trans _ _ _ _ _ (App (Lam (TArr A (TArr B C))
                                      (App (App (var_tm 0) (ren_tm id shift a)) (ren_tm id shift b))) h)).
  { apply (eq_app_l _ _ _ (TArr A (TArr B C))); [| exact Hh |].
    - rewrite <- prod_inst. apply T_TApp, T_Pair; assumption.
    - unfold pair. rewrite <- pair_body_inst, <- prod_inst. apply D_TBeta, pair_body_typed; assumption. }
  pose proof (D_Beta Γ Δ Φ (TArr A (TArr B C)) C
                (App (App (var_tm 0) (ren_tm id shift a)) (ren_tm id shift b)) h) as H.
  unfold subst1 in H. cbn [subst_tm] in H. rewrite !subst1_shift in H.
  apply H; [| exact Hh].
  eapply T_App; [eapply T_App; [apply T_Var; reflexivity |] |]; apply typed_wk; assumption.
Qed.

(* the body of pack after instantiating its ∀Y at B *)
Lemma pack_body_inst T A B v :
  tsubst1 (Lam (ExK T) (App (TApp (var_tm 0) (ren_ty shift A)) (ren_tm shift shift v))) B
  = Lam (TAll (TArr T (ren_ty shift B))) (App (TApp (var_tm 0) A) (ren_tm id shift v)).
Proof.
  (* A and v lose their type shift; v keeps its term shift *)
  assert (EA : subst_ty (up_tm_ty (scons B var_ty)) (ren_ty shift A) = A).
  { rewrite renSubst_ty. apply idSubst_ty. intros x. reflexivity. }
  assert (Ev : subst_tm (up_tm_ty (scons B var_ty)) (up_tm_tm var_tm) (ren_tm shift shift v)
               = ren_tm id shift v).
  { rewrite renSubst_tm, rinstInst'_tm. apply ext_tm; intros x; reflexivity. }
  unfold tsubst1. cbn [subst_tm subst_ty]. rewrite exK_inst, EA, Ev. reflexivity.
Qed.

(* instantiating a type abstraction ΛX. λx:T. u at A *)
Lemma tlam_body_inst T A u :
  tsubst1 (Lam T u) A = Lam (ty_inst T A) (subst_tm (scons A var_ty) var_tm u).
Proof.
  unfold tsubst1, ty_inst. cbn [subst_tm]. f_equal.
  apply ext_tm; [intros x; apply rinstId'_ty | intros [|x]; reflexivity].
Qed.

(* the type of k [A] when k : ∀X. T → B↑ *)
Lemma cont_inst T A B : ty_inst (TArr T (ren_ty shift B)) A = TArr (ty_inst T A) B.
Proof. unfold ty_inst. cbn [subst_ty]. fold (ty_inst (ren_ty shift B) A). rewrite ty_inst_shift. reflexivity. Qed.

(* pack⟨A, v⟩ [C] k = k [A] v:  type β, then β with the continuation *)
Lemma pack_app Γ Δ Φ T A C v k :
  Γ ⊢ₜ v : ty_inst T A -> Γ ⊢ₜ k : TAll (TArr T (ren_ty shift C)) ->
  Γ ⨾ Δ ∣ Φ ⊢ App (TApp (pack T A v) C) k =[C] App (TApp k A) v.
Proof.
  intros Hv Hk.
  apply (eq_trans _ _ _ _ _ (App (Lam (TAll (TArr T (ren_ty shift C)))
                                      (App (TApp (var_tm 0) A) (ren_tm id shift v))) k)).
  { apply (eq_app_l _ _ _ (TAll (TArr T (ren_ty shift C)))); [| exact Hk |].
    - rewrite <- ex_inst. apply T_TApp, T_Pack. exact Hv.
    - unfold pack. rewrite <- pack_body_inst, <- ex_inst. apply D_TBeta, pack_body_typed. exact Hv. }
  pose proof (D_Beta Γ Δ Φ (TAll (TArr T (ren_ty shift C))) C
                (App (TApp (var_tm 0) A) (ren_tm id shift v)) k) as H.
  unfold subst1 in H. cbn [subst_tm] in H. rewrite subst_ty_id, subst1_shift in H.
  apply H; [| exact Hk].
  apply (T_App _ (ty_inst T A)); [| apply typed_wk; exact Hv].
  rewrite <- cont_inst. apply T_TApp, T_Var. reflexivity.
Qed.

(* unpack (pack⟨A, v⟩) as ⟨X, x⟩ in u  =  u[A/X, v/x] *)
Lemma unpack_beta Γ Δ Φ T A B v u :
  Γ ⊢ₜ v : ty_inst T A -> T :: shiftT Γ ⊢ₜ u : ren_ty shift B ->
  Γ ⨾ Δ ∣ Φ ⊢ unpack T B (pack T A v) u =[B] subst_tm (scons A var_ty) (scons v var_tm) u.
Proof.
  intros Hv Hu. unfold unpack, pack.
  set (kk := TLam (Lam T u)).
  assert (Hkk : Γ ⊢ₜ kk : TAll (TArr T (ren_ty shift B))) by (apply T_TLam, T_Lam; exact Hu).
  (* (ΛY. λk. k [A] v) [B] = λk. k [A] v *)
  apply (eq_trans _ _ _ _ _ (App (Lam (TAll (TArr T (ren_ty shift B)))
                                      (App (TApp (var_tm 0) A) (ren_tm id shift v))) kk)).
  { apply (eq_app_l _ _ _ (TAll (TArr T (ren_ty shift B)))); [| exact Hkk |].
    - rewrite <- ex_inst. apply T_TApp, T_Pack. exact Hv.
    - rewrite <- pack_body_inst, <- ex_inst. apply D_TBeta, pack_body_typed. exact Hv. }
  (* (λk. k [A] v) kk = kk [A] v *)
  apply (eq_trans _ _ _ _ _ (App (TApp kk A) v)).
  { pose proof (D_Beta Γ Δ Φ (TAll (TArr T (ren_ty shift B))) B
                  (App (TApp (var_tm 0) A) (ren_tm id shift v)) kk) as H.
    unfold subst1 in H. cbn [subst_tm] in H. rewrite subst_ty_id, subst1_shift in H.
    apply H; [| exact Hkk].
    apply (T_App _ (ty_inst T A)); [| apply typed_wk; exact Hv].
    rewrite <- cont_inst. apply T_TApp, T_Var. reflexivity. }
  (* kk [A] = λx:T[A]. u[A/X] *)
  apply (eq_trans _ _ _ _ _ (App (Lam (ty_inst T A) (subst_tm (scons A var_ty) var_tm u)) v)).
  { apply (eq_app_l _ _ _ (ty_inst T A)); [| exact Hv |].
    - rewrite <- cont_inst. apply T_TApp. exact Hkk.
    - rewrite <- tlam_body_inst, <- cont_inst. apply D_TBeta, T_Lam. exact Hu. }
  (* (λx. u[A/X]) v = u[A/X, v/x] *)
  pose proof (D_Beta Γ Δ Φ (ty_inst T A) B (subst_tm (scons A var_ty) var_tm u) v) as H.
  unfold subst1 in H. rewrite substSubst_tm in H.
  assert (E : subst_tm (core.funcomp (subst_ty var_ty) (scons A var_ty))
                       (core.funcomp (subst_tm var_ty (scons v var_tm)) var_tm) u
              = subst_tm (scons A var_ty) (scons v var_tm) u).
  { apply ext_tm; [intros x; apply idSubst_ty; intros y; reflexivity | intros [|x]; reflexivity]. }
  rewrite E in H. apply H; [| exact Hv].
  (* u[A/X] is typed in T[A] :: Γ: substitution preserves typing *)
  rewrite <- (ty_inst_shift B A). apply (typed_subst _ _ _ Hu).
  intros [|x] C Hx; cbn in Hx.
  - injection Hx as <-. constructor. reflexivity.
  - unfold shiftT in Hx. rewrite nth_error_map in Hx.
    destruct (nth_error Γ x) as [C0 |] eqn:Ex; cbn in Hx; [| discriminate Hx].
    injection Hx as <-. constructor. cbn. rewrite Ex. fold (ty_inst (ren_ty shift C0) A).
    rewrite ty_inst_shift. reflexivity.
Qed.

(* ---------- Renaming preserves logical typing ---------- *)

(* renamings that are the identity, and renamings that respect a context *)
Definition pt_id (ξ : nat -> nat) : Prop := forall x, ξ x = x.
Definition ctx_ren {X} (Γ Γ' : list X) (ξ : nat -> nat) : Prop :=
  forall x, nth_error Γ x = nth_error Γ' (ξ x).

Lemma pt_id_up ξ : pt_id ξ -> pt_id (up_ren ξ).
Proof. intros H [|x]; [reflexivity | change (S (ξ x) = S x); rewrite H; reflexivity]. Qed.

Lemma ren_ty_pt_id ξ A : pt_id ξ -> ren_ty ξ A = A.
Proof. intros H. rewrite (extRen_ty ξ id H A). apply rinstId'_ty. Qed.

Lemma ren_lty_pt_id ξ τ : pt_id ξ -> ren_lty ξ τ = τ.
Proof. intros H. rewrite (extRen_lty ξ id H τ). apply rinstId'_lty. Qed.

Lemma ren_tm_pt_id ξty ξtm t : pt_id ξty -> pt_id ξtm -> ren_tm ξty ξtm t = t.
Proof. intros H1 H2. rewrite (extRen_tm ξty ξtm id id H1 H2 t). apply rinstId'_tm. Qed.

(* renaming logical variables (types and program variables stay put) preserves typing *)
Lemma ltyped_ren Γ Δ e τ : Γ ⨾ Δ ⊢ₗ e : τ ->
  forall ξty ξtm ξl Δ', pt_id ξty -> pt_id ξtm -> ctx_ren Δ Δ' ξl ->
  Γ ⨾ Δ' ⊢ₗ ren_ltm ξty ξtm ξl e : τ.
Proof.
  induction 1 as [Γ Δ i τ Hi | Γ Δ A e τ He IH | Γ Δ A e t τ He IH Ht | Γ Δ τ e σ He IH
                 | Γ Δ τ σ e e' He IH He' IH' | Γ Δ A t u Ht Hu | Γ Δ φ ψ Hφ IHφ Hψ IHψ
                 | Γ Δ A φ Hφ IH | Γ Δ τ φ Hφ IH | Γ Δ φ Hφ IH];
    intros ξty ξtm ξl Δ' Hty Htm Hl; cbn.
  - constructor. rewrite <- Hl. exact Hi.
  - rewrite (ren_ty_pt_id _ _ Hty). constructor. apply IH; [exact Hty | apply pt_id_up, Htm | exact Hl].
  - econstructor; [apply IH; eassumption |]. rewrite (ren_tm_pt_id _ _ _ Hty Htm). exact Ht.
  - rewrite (ren_lty_pt_id _ _ Hty). constructor. apply IH; [exact Hty | exact Htm |].
    intros [|x]; [reflexivity | apply Hl].
  - econstructor; [apply IH | apply IH']; eassumption.
  - rewrite (ren_ty_pt_id _ _ Hty), !(ren_tm_pt_id _ _ _ Hty Htm). constructor; assumption.
  - constructor; [apply IHφ | apply IHψ]; assumption.
  - rewrite (ren_ty_pt_id _ _ Hty). constructor. apply IH; [exact Hty | apply pt_id_up, Htm | exact Hl].
  - rewrite (ren_lty_pt_id _ _ Hty). constructor. apply IH; [exact Hty | exact Htm |].
    intros [|x]; [reflexivity | apply Hl].
  - constructor. apply IH; [apply pt_id_up, Hty | exact Htm |].
    intros x. unfold shiftL. rewrite !nth_error_map, Hl. reflexivity.
Qed.

(* renaming types, program variables and logical variables together preserves logical typing *)
Lemma ltyped_ren_gen Γ Δ e τ : Γ ⨾ Δ ⊢ₗ e : τ ->
  forall ξty ξtm ξl Γ' Δ',
  (forall x, nth_error Γ' (ξtm x) = option_map (ren_ty ξty) (nth_error Γ x)) ->
  (forall i, nth_error Δ' (ξl i) = option_map (ren_lty ξty) (nth_error Δ i)) ->
  Γ' ⨾ Δ' ⊢ₗ ren_ltm ξty ξtm ξl e : ren_lty ξty τ.
Proof.
  induction 1 as [Γ Δ i τ Hi | Γ Δ A e τ He IH | Γ Δ A e t τ He IH Ht | Γ Δ τ e σ He IH
                 | Γ Δ τ σ e e' He IH He' IH' | Γ Δ A t u Ht Hu | Γ Δ φ ψ Hφ IHφ Hψ IHψ
                 | Γ Δ A φ Hφ IH | Γ Δ τ φ Hφ IH | Γ Δ φ Hφ IH];
    intros ξty ξtm ξl Γ' Δ' Htm Hl; cbn [ren_ltm].
  - constructor. rewrite Hl, Hi. reflexivity.
  - constructor. apply IH; [intros [|x]; [reflexivity | apply Htm] | exact Hl].
  - econstructor; [apply IH; eassumption | apply (typed_ren _ _ _ Ht); exact Htm].
  - constructor. apply IH; [exact Htm | intros [|x]; [reflexivity | apply Hl]].
  - econstructor; [apply IH | apply IH']; eassumption.
  - constructor; [apply (typed_ren _ _ _ Ht) | apply (typed_ren _ _ _ Hu)]; exact Htm.
  - constructor; [apply IHφ | apply IHψ]; assumption.
  - constructor. apply IH; [intros [|x]; [reflexivity | apply Htm] | exact Hl].
  - constructor. apply IH; [exact Htm | intros [|x]; [reflexivity | apply Hl]].
  - (* under ∀X: both contexts are shifted, ξty is lifted *)
    constructor. apply IH.
    + intros x. unfold shiftT. rewrite !nth_error_map, Htm.
      destruct (nth_error Γ x); [cbn | reflexivity]. f_equal.
      rewrite !renRen_ty. apply extRen_ty. intros y. reflexivity.
    + intros x. unfold shiftL. rewrite !nth_error_map, Hl.
      destruct (nth_error Δ x); [cbn | reflexivity]. f_equal.
      rewrite !renRen_lty. apply extRen_lty. intros y. reflexivity.
Qed.

(* ---------- Substitution equations used by the derived rules ---------- *)

Lemma inst_lift_ltm φ e : instP_ltm (lift_ltm φ) e = φ.
Proof.
  unfold instP_ltm, lift_ltm. rewrite renSubst_ltm.
  apply idSubst_ltm; intros x; reflexivity.
Qed.

(* instantiating p in an encoded ∃: the body loses its shift, p becomes ψ shifted past the binder *)
Lemma inst_ExV A φ ψ :
  instP_ltm ((∀ᵥ A, lift_ltm φ ⇒ var_ltm 0) ⇒ var_ltm 0) ψ = ((∀ᵥ A, φ ⇒ lift_tm ψ) ⇒ ψ).
Proof.
  unfold instP_ltm. cbn [subst_ltm].
  rewrite (idSubst_ty var_ty (fun x => eq_refl) A).
  unfold lift_ltm. rewrite renSubst_ltm.
  erewrite idSubst_ltm; [reflexivity | intros [|x]; reflexivity ..].
Qed.

Lemma inst_ExT φ ψ :
  instP_ltm ((∀ₜ, lift_ltm φ ⇒ var_ltm 0) ⇒ var_ltm 0) ψ = ((∀ₜ, φ ⇒ lift_ty ψ) ⇒ ψ).
Proof.
  unfold instP_ltm. cbn [subst_ltm].
  unfold lift_ltm. rewrite renSubst_ltm.
  erewrite idSubst_ltm; [reflexivity | intros [|x]; reflexivity ..].
Qed.

Lemma inst_ExL τ φ ψ :
  instP_ltm ((∀ₗ τ, ren_ltm id id (up_ren shift) φ ⇒ var_ltm 1) ⇒ var_ltm 0) ψ
  = ((∀ₗ τ, φ ⇒ lift_ltm ψ) ⇒ ψ).
Proof.
  unfold instP_ltm. cbn [subst_ltm].
  rewrite (idSubst_lty var_ty (fun x => eq_refl) τ).
  rewrite renSubst_ltm.
  erewrite idSubst_ltm; [reflexivity | intros [|x]; reflexivity ..].
Qed.

(* instantiation commutes with shifting logical variables *)
Lemma inst_tm_lift_ltm φ t : instP_tm (lift_ltm φ) t = lift_ltm (instP_tm φ t).
Proof.
  unfold instP_tm, lift_ltm. rewrite renSubst_ltm, substRen_ltm.
  apply ext_ltm; [intros x; reflexivity | intros [|x] | intros x; reflexivity].
  - cbn. symmetry. apply rinstId'_tm.
  - reflexivity.
Qed.

Lemma inst_ty_lift_ltm φ A : instP_ty (lift_ltm φ) A = lift_ltm (instP_ty φ A).
Proof.
  unfold instP_ty, lift_ltm. rewrite renSubst_ltm, substRen_ltm.
  apply ext_ltm; [intros [|x] | intros x; reflexivity | intros x; reflexivity].
  - cbn. symmetry. apply rinstId'_ty.
  - reflexivity.
Qed.

Lemma inst_ltm_lift_ltm φ e :
  instP_ltm (ren_ltm id id (up_ren shift) φ) (lift_ltm e) = lift_ltm (instP_ltm φ e).
Proof.
  unfold instP_ltm, lift_ltm. rewrite renSubst_ltm, substRen_ltm.
  apply ext_ltm; [intros x; reflexivity | intros x; reflexivity | intros [|x]; reflexivity].
Qed.

(* ---------- Derived rules for the encoded connectives ---------- *)

(* ⊥: instantiate p with the goal *)
Lemma D_FalseE Γ Δ Φ φ :
  Γ ⨾ Δ ∣ Φ ⊢ ⊥ -> Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ∣ Φ ⊢ φ.
Proof. intros H Hφ. exact (D_AllLE _ _ _ _ _ _ H Hφ). Qed.

(* ∧ *)
Lemma D_AndI Γ Δ Φ φ ψ :
  Γ ⨾ Δ ∣ Φ ⊢ φ -> Γ ⨾ Δ ∣ Φ ⊢ ψ -> Γ ⨾ Δ ∣ Φ ⊢ φ ∧ ψ.
Proof.
  intros Hφ Hψ.
  assert (Himp : Γ ⨾ Δ ∣ Φ ⊢ φ ⇒ ψ ⇒ φ ∧ ψ).
  { apply D_ImpI, D_ImpI. apply D_AllLI. cbn [map]. apply D_ImpI.
    (* hypotheses: k : φ↑ ⇒ ψ↑ ⇒ p,  ψ↑,  φ↑ *)
    eapply D_ImpE; [eapply D_ImpE |].
    - apply D_Hyp. left. reflexivity.
    - apply D_Hyp. right. right. left. reflexivity.
    - apply D_Hyp. right. left. reflexivity. }
  exact (D_ImpE _ _ _ _ _ (D_ImpE _ _ _ _ _ Himp Hφ) Hψ).
Qed.

Lemma D_AndE1 Γ Δ Φ φ ψ :
  Γ ⨾ Δ ∣ Φ ⊢ φ ∧ ψ -> Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ∣ Φ ⊢ φ.
Proof.
  intros H Hφ. pose proof (D_AllLE _ _ _ _ _ _ H Hφ) as H1.
  change (Γ ⨾ Δ ∣ Φ ⊢ (instP_ltm (lift_ltm φ) φ ⇒ instP_ltm (lift_ltm ψ) φ ⇒ φ) ⇒ φ) in H1.
  rewrite !inst_lift_ltm in H1.
  apply (D_ImpE _ _ _ _ _ H1). apply D_ImpI, D_ImpI, D_Hyp. right. left. reflexivity.
Qed.

Lemma D_AndE2 Γ Δ Φ φ ψ :
  Γ ⨾ Δ ∣ Φ ⊢ φ ∧ ψ -> Γ ⨾ Δ ⊢ₗ ψ : LProp -> Γ ⨾ Δ ∣ Φ ⊢ ψ.
Proof.
  intros H Hψ. pose proof (D_AllLE _ _ _ _ _ _ H Hψ) as H1.
  change (Γ ⨾ Δ ∣ Φ ⊢ (instP_ltm (lift_ltm φ) ψ ⇒ instP_ltm (lift_ltm ψ) ψ ⇒ ψ) ⇒ ψ) in H1.
  rewrite !inst_lift_ltm in H1.
  apply (D_ImpE _ _ _ _ _ H1). apply D_ImpI, D_ImpI, D_Hyp. left. reflexivity.
Qed.

(* identity extension, left to right: A[Eq](t, u) gives t =_A u.
   Unfold the ⟺ by instantiating its p with the goal, which is typed by L_Eq. *)
Lemma D_IdExtE Γ Δ Φ A t u :
  Γ ⊢ₜ t : A -> Γ ⊢ₜ u : A ->
  Γ ⨾ Δ ∣ Φ ⊢ app2 (relT A eqEnv) t u ->
  Γ ⨾ Δ ∣ Φ ⊢ t =[A] u.
Proof.
  intros Ht Hu H.
  set (φ := app2 (relT A eqEnv) t u). set (ψ := t =[A] u).
  assert (Hψ : Γ ⨾ Δ ⊢ₗ ψ : LProp) by (constructor; assumption).
  pose proof (D_AllLE _ _ _ _ _ _ (D_IdExt Γ Δ Φ A t u Ht Hu) Hψ) as H1.
  change (Γ ⨾ Δ ∣ Φ ⊢ (instP_ltm (lift_ltm (φ ⇒ ψ)) ψ ⇒ instP_ltm (lift_ltm (ψ ⇒ φ)) ψ ⇒ ψ) ⇒ ψ) in H1.
  rewrite !inst_lift_ltm in H1.
  apply (D_ImpE _ _ _ _ _ H1). apply D_ImpI, D_ImpI.
  (* hypotheses: ψ ⇒ φ,  φ ⇒ ψ;  and φ from H, weakened *)
  eapply D_ImpE; [apply D_Hyp; right; left; reflexivity |].
  apply (weaken _ _ _ _ H). intros x Hx. right. right. exact Hx.
Qed.

(* ∨ *)
Lemma D_OrI1 Γ Δ Φ φ ψ : Γ ⨾ Δ ∣ Φ ⊢ φ -> Γ ⨾ Δ ∣ Φ ⊢ φ ∨ ψ.
Proof.
  intros Hφ.
  assert (Himp : Γ ⨾ Δ ∣ Φ ⊢ φ ⇒ φ ∨ ψ).
  { apply D_ImpI, D_AllLI. cbn [map]. apply D_ImpI, D_ImpI.
    (* hypotheses: kψ, kφ : φ↑ ⇒ p, φ↑ *)
    eapply D_ImpE.
    - apply D_Hyp. right. left. reflexivity.
    - apply D_Hyp. right. right. left. reflexivity. }
  exact (D_ImpE _ _ _ _ _ Himp Hφ).
Qed.

Lemma D_OrI2 Γ Δ Φ φ ψ : Γ ⨾ Δ ∣ Φ ⊢ ψ -> Γ ⨾ Δ ∣ Φ ⊢ φ ∨ ψ.
Proof.
  intros Hψ.
  assert (Himp : Γ ⨾ Δ ∣ Φ ⊢ ψ ⇒ φ ∨ ψ).
  { apply D_ImpI, D_AllLI. cbn [map]. apply D_ImpI, D_ImpI.
    (* hypotheses: kψ : ψ↑ ⇒ p, kφ, ψ↑ *)
    eapply D_ImpE.
    - apply D_Hyp. left. reflexivity.
    - apply D_Hyp. right. right. left. reflexivity. }
  exact (D_ImpE _ _ _ _ _ Himp Hψ).
Qed.

Lemma D_OrE Γ Δ Φ φ ψ χ :
  Γ ⨾ Δ ∣ Φ ⊢ φ ∨ ψ -> Γ ⨾ Δ ∣ φ :: Φ ⊢ χ -> Γ ⨾ Δ ∣ ψ :: Φ ⊢ χ -> Γ ⨾ Δ ⊢ₗ χ : LProp ->
  Γ ⨾ Δ ∣ Φ ⊢ χ.
Proof.
  intros H H1 H2 Hχ. pose proof (D_AllLE _ _ _ _ _ _ H Hχ) as H0.
  change (Γ ⨾ Δ ∣ Φ ⊢ (instP_ltm (lift_ltm φ) χ ⇒ χ) ⇒ (instP_ltm (lift_ltm ψ) χ ⇒ χ) ⇒ χ) in H0.
  rewrite !inst_lift_ltm in H0.
  exact (D_ImpE _ _ _ _ _ (D_ImpE _ _ _ _ _ H0 (D_ImpI _ _ _ _ _ H1)) (D_ImpI _ _ _ _ _ H2)).
Qed.

(* ∃ over program terms *)
Lemma D_ExVI Γ Δ Φ A φ t :
  Γ ⊢ₜ t : A -> Γ ⨾ Δ ∣ Φ ⊢ instP_tm φ t -> Γ ⨾ Δ ∣ Φ ⊢ (∃ᵥ A, φ).
Proof.
  intros Ht Hφ.
  assert (Himp : Γ ⨾ Δ ∣ Φ ⊢ instP_tm φ t ⇒ (∃ᵥ A, φ)).
  { apply D_ImpI, D_AllLI. cbn [map]. apply D_ImpI.
    (* hypotheses: k : ∀x:A. φ↑ ⇒ p,  (φ[t])↑;  apply k at t *)
    eapply D_ImpE; [| apply D_Hyp; right; left; reflexivity].
    rewrite <- inst_tm_lift_ltm.
    apply (D_AllVE _ _ _ A (lift_ltm φ ⇒ var_ltm 0) t); [apply D_Hyp; left; reflexivity | exact Ht]. }
  exact (D_ImpE _ _ _ _ _ Himp Hφ).
Qed.

Lemma D_ExVE Γ Δ Φ A φ ψ :
  Γ ⨾ Δ ∣ Φ ⊢ (∃ᵥ A, φ) -> A :: Γ ⨾ Δ ∣ φ :: map lift_tm Φ ⊢ lift_tm ψ -> Γ ⨾ Δ ⊢ₗ ψ : LProp ->
  Γ ⨾ Δ ∣ Φ ⊢ ψ.
Proof.
  intros H Hψ Hwf. pose proof (D_AllLE _ _ _ _ _ _ H Hwf) as H0.
  rewrite inst_ExV in H0.
  apply (D_ImpE _ _ _ _ _ H0). apply D_AllVI, D_ImpI. exact Hψ.
Qed.

(* ∃ over types *)
Lemma D_ExTI Γ Δ Φ φ A :
  Γ ⨾ Δ ∣ Φ ⊢ instP_ty φ A -> Γ ⨾ Δ ∣ Φ ⊢ (∃ₜ, φ).
Proof.
  intros Hφ.
  assert (Himp : Γ ⨾ Δ ∣ Φ ⊢ instP_ty φ A ⇒ (∃ₜ, φ)).
  { apply D_ImpI, D_AllLI. cbn [map]. apply D_ImpI.
    (* hypotheses: k : ∀X. φ↑ ⇒ p,  (φ[A])↑;  apply k at A *)
    eapply D_ImpE; [| apply D_Hyp; right; left; reflexivity].
    rewrite <- inst_ty_lift_ltm.
    apply (D_AllTE _ _ _ (lift_ltm φ ⇒ var_ltm 0) A). apply D_Hyp. left. reflexivity. }
  exact (D_ImpE _ _ _ _ _ Himp Hφ).
Qed.

Lemma D_ExTE Γ Δ Φ φ ψ :
  Γ ⨾ Δ ∣ Φ ⊢ (∃ₜ, φ) -> shiftT Γ ⨾ shiftL Δ ∣ φ :: map lift_ty Φ ⊢ lift_ty ψ ->
  Γ ⨾ Δ ⊢ₗ ψ : LProp ->
  Γ ⨾ Δ ∣ Φ ⊢ ψ.
Proof.
  intros H Hψ Hwf. pose proof (D_AllLE _ _ _ _ _ _ H Hwf) as H0.
  rewrite inst_ExT in H0.
  apply (D_ImpE _ _ _ _ _ H0). apply D_AllTI, D_ImpI. exact Hψ.
Qed.

(* ∃ over logical terms of type τ *)
Lemma D_ExLI Γ Δ Φ τ φ e :
  Γ ⨾ Δ ⊢ₗ e : τ -> Γ ⨾ Δ ∣ Φ ⊢ instP_ltm φ e -> Γ ⨾ Δ ∣ Φ ⊢ (∃ₗ τ, φ).
Proof.
  intros He Hφ.
  assert (Himp : Γ ⨾ Δ ∣ Φ ⊢ instP_ltm φ e ⇒ (∃ₗ τ, φ)).
  { apply D_ImpI, D_AllLI. cbn [map]. apply D_ImpI.
    (* hypotheses: k : ∀q:τ. φ↑ ⇒ p,  (φ[e])↑;  apply k at e, shifted past p *)
    assert (He' : Γ ⨾ LProp :: Δ ⊢ₗ lift_ltm e : τ).
    { apply (ltyped_ren _ _ _ _ He); intros x; reflexivity. }
    eapply D_ImpE; [| apply D_Hyp; right; left; reflexivity].
    rewrite <- inst_ltm_lift_ltm.
    apply (D_AllLE _ _ _ τ (ren_ltm id id (up_ren shift) φ ⇒ var_ltm 1) (lift_ltm e));
      [apply D_Hyp; left; reflexivity | exact He']. }
  exact (D_ImpE _ _ _ _ _ Himp Hφ).
Qed.

Lemma D_ExLE Γ Δ Φ τ φ ψ :
  Γ ⨾ Δ ∣ Φ ⊢ (∃ₗ τ, φ) -> Γ ⨾ τ :: Δ ∣ φ :: map lift_ltm Φ ⊢ lift_ltm ψ ->
  Γ ⨾ Δ ⊢ₗ ψ : LProp ->
  Γ ⨾ Δ ∣ Φ ⊢ ψ.
Proof.
  intros H Hψ Hwf. pose proof (D_AllLE _ _ _ _ _ _ H Hwf) as H0.
  rewrite inst_ExL in H0.
  apply (D_ImpE _ _ _ _ _ H0). apply D_AllLI, D_ImpI. exact Hψ.
Qed.

(* ---------- Introduction rules for the relations of ∃ and × ---------- *)

(* ρ extended with X ↦ (A, A', S) *)
Definition consEnv (A A' : ty) (S : ltm) (ρ : renv) : renv :=
  REnv (scons A (tyL ρ)) (scons A' (tyR ρ)) (scons S (relv ρ)).

(* shifting past two new term variables *)
Definition lift2L (e : ltm) : ltm := ren_ltm id sh2 id e.
Definition lift2T (t : tm) : tm := ren_tm id sh2 t.

(* ----- Layer 1: the relation commutes with renaming and substitution ----- *)

(* environments that agree pointwise *)
Definition renv_eq (ρ ρ' : renv) : Prop :=
  (forall n, tyL ρ n = tyL ρ' n) /\ (forall n, tyR ρ n = tyR ρ' n) /\ (forall n, relv ρ n = relv ρ' n).

Lemma renv_eq_envTm k ρ ρ' : renv_eq ρ ρ' -> renv_eq (envTm k ρ) (envTm k ρ').
Proof.
  intros [H1 [H2 H3]]. split; [| split]; intros n; cbn; [apply H1 | apply H2 | rewrite H3; reflexivity].
Qed.

Lemma renv_eq_extT ρ ρ' : renv_eq ρ ρ' -> renv_eq (extT ρ) (extT ρ').
Proof.
  intros [H1 [H2 H3]]. split; [| split]; intros [|n]; cbn; try reflexivity;
    [rewrite H1 | rewrite H2 | rewrite H3]; reflexivity.
Qed.

Lemma tL_ext ρ ρ' A : renv_eq ρ ρ' -> tL ρ A = tL ρ' A.
Proof. intros [H _]. apply ext_ty, H. Qed.

Lemma tR_ext ρ ρ' A : renv_eq ρ ρ' -> tR ρ A = tR ρ' A.
Proof. intros [_ [H _]]. apply ext_ty, H. Qed.

(* the relation only depends on its environment pointwise *)
Lemma rel_ext A : forall ρ ρ', renv_eq ρ ρ' -> relT A ρ = relT A ρ'.
Proof.
  induction A as [X | | A IHA B IHB | A IH]; intros ρ ρ' H.
  - destruct H as [_ [_ H]]. apply H.
  - reflexivity.
  - cbn [relT].
    rewrite (tL_ext _ _ (TArr A B) H), (tR_ext _ _ (TArr A B) H), (tL_ext _ _ A H), (tR_ext _ _ A H),
            (IHA _ _ (renv_eq_envTm 4 _ _ H)), (IHB _ _ (renv_eq_envTm 4 _ _ H)).
    reflexivity.
  - cbn [relT].
    rewrite (tL_ext _ _ (TAll A) H), (tR_ext _ _ (TAll A) H),
            (IH _ _ (renv_eq_extT _ _ (renv_eq_envTm 2 _ _ H))).
    reflexivity.
Qed.

(* renaming an environment: types by ξty, relations by (ξty, ξtm, ξl) *)
Definition renv_ren (ξty ξtm ξl : nat -> nat) (ρ : renv) : renv :=
  REnv (fun n => ren_ty ξty (tyL ρ n)) (fun n => ren_ty ξty (tyR ρ n))
       (fun n => ren_ltm ξty ξtm ξl (relv ρ n)).

Lemma tL_ren ξty ξtm ξl ρ A : tL (renv_ren ξty ξtm ξl ρ) A = ren_ty ξty (tL ρ A).
Proof. unfold tL. rewrite substRen_ty. apply ext_ty. intros n. reflexivity. Qed.

Lemma tR_ren ξty ξtm ξl ρ A : tR (renv_ren ξty ξtm ξl ρ) A = ren_ty ξty (tR ρ A).
Proof. unfold tR. rewrite substRen_ty. apply ext_ty. intros n. reflexivity. Qed.

(* under the arrow clause's four term binders *)
Lemma envTm4_ren ξty ξtm ξl ρ :
  renv_eq (envTm 4 (renv_ren ξty ξtm ξl ρ))
          (renv_ren ξty (up_ren (up_ren (up_ren (up_ren ξtm)))) ξl (envTm 4 ρ)).
Proof.
  split; [| split]; intros n; cbn; try reflexivity.
  rewrite !renRen_ltm. apply extRen_ltm; intros m; reflexivity.
Qed.

(* under the ∀ clause's two term binders, two type binders and one relation binder *)
Lemma extT_ren ξty ξtm ξl ρ :
  renv_eq (extT (envTm 2 (renv_ren ξty ξtm ξl ρ)))
          (renv_ren (up_ren (up_ren ξty)) (up_ren (up_ren ξtm)) (up_ren ξl) (extT (envTm 2 ρ))).
Proof.
  split; [| split]; intros [|n]; cbn; try reflexivity.
  - rewrite !renRen_ty. apply extRen_ty; intros m; reflexivity.
  - rewrite !renRen_ty. apply extRen_ty; intros m; reflexivity.
  - rewrite !renRen_ltm. apply extRen_ltm; intros m; reflexivity.
Qed.

(* the relation commutes with renaming *)
Lemma rel_ren A : forall ρ ξty ξtm ξl,
  relT A (renv_ren ξty ξtm ξl ρ) = ren_ltm ξty ξtm ξl (relT A ρ).
Proof.
  induction A as [X | | A IHA B IHB | A IH]; intros ρ ξty ξtm ξl.
  - reflexivity.
  - reflexivity.
  - cbn [relT ren_ltm app2]. rewrite !tL_ren, !tR_ren.
    rewrite (rel_ext A _ _ (envTm4_ren _ _ _ _)), (rel_ext B _ _ (envTm4_ren _ _ _ _)), IHA, IHB.
    reflexivity.
  - cbn [relT ren_ltm app2]. rewrite !tL_ren, !tR_ren.
    rewrite (rel_ext A _ _ (extT_ren _ _ _ _)), IH.
    reflexivity.
Qed.

(* precomposing an environment with a renaming of type variables *)
Definition renv_comp (ρ : renv) (ξ : nat -> nat) : renv :=
  REnv (fun n => tyL ρ (ξ n)) (fun n => tyR ρ (ξ n)) (fun n => relv ρ (ξ n)).

Lemma tL_tren ρ ξ C : tL ρ (ren_ty ξ C) = tL (renv_comp ρ ξ) C.
Proof. unfold tL. rewrite renSubst_ty. apply ext_ty. intros n. reflexivity. Qed.

Lemma tR_tren ρ ξ C : tR ρ (ren_ty ξ C) = tR (renv_comp ρ ξ) C.
Proof. unfold tR. rewrite renSubst_ty. apply ext_ty. intros n. reflexivity. Qed.

(* renaming the type: the relation of A⟨ξ⟩ at ρ is the relation of A at ρ ∘ ξ *)
Lemma rel_tren A : forall ρ ξ, relT (ren_ty ξ A) ρ = relT A (renv_comp ρ ξ).
Proof.
  induction A as [X | | A IHA B IHB | A IH]; intros ρ ξ.
  - reflexivity.
  - reflexivity.
  - change (relT (TArr (ren_ty ξ A) (ren_ty ξ B)) ρ = relT (TArr A B) (renv_comp ρ ξ)). cbn [relT].
    change (tL ρ (TArr (ren_ty ξ A) (ren_ty ξ B))) with (tL ρ (ren_ty ξ (TArr A B))).
    change (tR ρ (TArr (ren_ty ξ A) (ren_ty ξ B))) with (tR ρ (ren_ty ξ (TArr A B))).
    rewrite !tL_tren, !tR_tren, IHA, IHB.
    rewrite (rel_ext A (renv_comp (envTm 4 ρ) ξ) (envTm 4 (renv_comp ρ ξ))),
            (rel_ext B (renv_comp (envTm 4 ρ) ξ) (envTm 4 (renv_comp ρ ξ))).
    + reflexivity.
    + split; [| split]; intros n; reflexivity.
    + split; [| split]; intros n; reflexivity.
  - change (relT (TAll (ren_ty (up_ren ξ) A)) ρ = relT (TAll A) (renv_comp ρ ξ)). cbn [relT].
    change (tL ρ (TAll (ren_ty (up_ren ξ) A))) with (tL ρ (ren_ty ξ (TAll A))).
    change (tR ρ (TAll (ren_ty (up_ren ξ) A))) with (tR ρ (ren_ty ξ (TAll A))).
    rewrite !tL_tren, !tR_tren, IH.
    rewrite (rel_ext A (renv_comp (extT (envTm 2 ρ)) (up_ren ξ)) (extT (envTm 2 (renv_comp ρ ξ)))).
    + reflexivity.
    + split; [| split]; intros [|n]; reflexivity.
Qed.

(* computing the relation under k new term binders is the relation shifted by k *)
Lemma relT_envTm A ρ k : relT A (envTm k ρ) = ren_ltm id (fun m => k + m) id (relT A ρ).
Proof.
  rewrite <- rel_ren. apply rel_ext.
  split; [| split]; intros n; cbn; [symmetry; apply rinstId'_ty | symmetry; apply rinstId'_ty | reflexivity].
Qed.

(* the generated lifts of substitutions are declared as lemmas, so cbn does not unfold them;
   this unfolds all of them (and function composition) in the goal *)
Ltac unfold_ups :=
  unfold up_tm_ty, up_ty_ty, up_ltm_ty, up_tm_tm, up_ty_tm, up_ltm_tm,
         up_tm_ltm, up_ty_ltm, up_ltm_ltm, core.funcomp.

(* substituting into an environment: types by σty, relations by (σty, σtm, σl) *)
Definition renv_subst (σty : nat -> ty) (σtm : nat -> tm) (σl : nat -> ltm) (ρ : renv) : renv :=
  REnv (fun n => subst_ty σty (tyL ρ n)) (fun n => subst_ty σty (tyR ρ n))
       (fun n => subst_ltm σty σtm σl (relv ρ n)).

Lemma tL_subst σty σtm σl ρ A : tL (renv_subst σty σtm σl ρ) A = subst_ty σty (tL ρ A).
Proof. unfold tL. rewrite substSubst_ty. apply ext_ty. intros n. reflexivity. Qed.

Lemma tR_subst σty σtm σl ρ A : tR (renv_subst σty σtm σl ρ) A = subst_ty σty (tR ρ A).
Proof. unfold tR. rewrite substSubst_ty. apply ext_ty. intros n. reflexivity. Qed.

(* under the arrow clause's four term binders *)
Lemma envTm4_subst σty σtm σl ρ :
  renv_eq (envTm 4 (renv_subst σty σtm σl ρ))
          (renv_subst (up_tm_ty (up_tm_ty (up_tm_ty (up_tm_ty σty))))
                      (up_tm_tm (up_tm_tm (up_tm_tm (up_tm_tm σtm))))
                      (up_tm_ltm (up_tm_ltm (up_tm_ltm (up_tm_ltm σl)))) (envTm 4 ρ)).
Proof.
  split; [| split]; intros n; cbn.
  - apply ext_ty. intros m. unfold_ups. cbn. rewrite !rinstId'_ty. reflexivity.
  - apply ext_ty. intros m. unfold_ups. cbn. rewrite !rinstId'_ty. reflexivity.
  - rewrite substRen_ltm, renSubst_ltm. apply ext_ltm; intros m; unfold_ups; cbn.
    + rewrite !rinstId'_ty. reflexivity.
    + rewrite !renRen_tm. apply extRen_tm; intros k; reflexivity.
    + rewrite !renRen_ltm. apply extRen_ltm; intros k; reflexivity.
Qed.

(* under the ∀ clause's two term binders, two type binders and one relation binder *)
Lemma extT_subst σty σtm σl ρ :
  renv_eq (extT (envTm 2 (renv_subst σty σtm σl ρ)))
          (renv_subst (up_ltm_ty (up_ty_ty (up_ty_ty (up_tm_ty (up_tm_ty σty)))))
                      (up_ltm_tm (up_ty_tm (up_ty_tm (up_tm_tm (up_tm_tm σtm)))))
                      (up_ltm_ltm (up_ty_ltm (up_ty_ltm (up_tm_ltm (up_tm_ltm σl)))))
                      (extT (envTm 2 ρ))).
Proof.
  split; [| split]; intros [|n]; cbn; try reflexivity.
  - rewrite substRen_ty, renSubst_ty. apply ext_ty; intros m; unfold_ups; cbn.
    rewrite !renRen_ty. apply extRen_ty; intros k; reflexivity.
  - rewrite substRen_ty, renSubst_ty. apply ext_ty; intros m; unfold_ups; cbn.
    rewrite !renRen_ty. apply extRen_ty; intros k; reflexivity.
  - rewrite !substRen_ltm, !renSubst_ltm. apply ext_ltm; intros m; unfold_ups; cbn.
    + rewrite !renRen_ty. apply extRen_ty; intros k; reflexivity.
    + rewrite !renRen_tm. apply extRen_tm; intros k; reflexivity.
    + rewrite !renRen_ltm. apply extRen_ltm; intros k; reflexivity.
Qed.

(* the relation commutes with substitution *)
Lemma rel_subst A : forall ρ σty σtm σl,
  relT A (renv_subst σty σtm σl ρ) = subst_ltm σty σtm σl (relT A ρ).
Proof.
  induction A as [X | | A IHA B IHB | A IH]; intros ρ σty σtm σl.
  - reflexivity.
  - reflexivity.
  - cbn [relT subst_ltm app2]. rewrite !tL_subst, !tR_subst.
    rewrite (rel_ext A _ _ (envTm4_subst _ _ _ _)), (rel_ext B _ _ (envTm4_subst _ _ _ _)), IHA, IHB.
    rewrite !subst_ty_up_tm. reflexivity.
  - cbn [relT subst_ltm app2]. rewrite !tL_subst, !tR_subst.
    rewrite (rel_ext A _ _ (extT_subst _ _ _ _)), IH.
    rewrite !subst_ty_up_tm. reflexivity.
Qed.

(* instantiating the ∀ clause's Y, Z, R with B, B', R gives the relation at ρ, X ↦ (B, B', R) *)
Lemma relT_inst A ρ B B' R :
  subst_ltm (scons B' (scons B var_ty)) var_tm (scons R var_ltm) (relT A (extT ρ))
  = relT A (consEnv B B' R ρ).
Proof.
  rewrite <- rel_subst. apply rel_ext.
  split; [| split]; intros [|n]; cbn; try reflexivity.
  - rewrite renSubst_ty. apply idSubst_ty. intros m. reflexivity.
  - rewrite renSubst_ty. apply idSubst_ty. intros m. reflexivity.
  - rewrite renSubst_ltm. apply idSubst_ltm; intros m; reflexivity.
Qed.

(* ----- Layer 2: introduction and elimination per type constructor ----- *)
(* (a type variable needs no rule: relT (var_ty X) ρ is relv ρ X by definition) *)

(* two β steps:  (λx:A. λy:B. e) t u  converts to  e[t/x, u/y] *)
Lemma inst_tm2_compose e t u :
  instP_tm (subst_ltm (up_tm_ty var_ty) (up_tm_tm (scons t var_tm)) (up_tm_ltm var_ltm) e) u
  = subst_ltm var_ty (scons u (scons t var_tm)) var_ltm e.
Proof.
  unfold instP_tm. rewrite substSubst_ltm. apply ext_ltm; intros n; unfold_ups; cbn.
  - reflexivity.
  - destruct n as [|[|n]]; cbn; [reflexivity | apply subst1_shift | reflexivity].
  - reflexivity.
Qed.

(* instantiating ∀x one step: the binder's type and body, substituted once *)
Lemma inst_tm_allV T e v :
  instP_tm (∀ᵥ T, e) v = (∀ᵥ subst_ty var_ty T, subst_ltm (up_tm_ty var_ty) (up_tm_tm (scons v var_tm)) (up_tm_ltm var_ltm) e).
Proof. reflexivity. Qed.

Lemma beta2 A B e t u :
  lconv (app2 (LLamT A (LLamT B e)) t u) (subst_ltm var_ty (scons u (scons t var_tm)) var_ltm e).
Proof.
  eapply LC_Trans; [apply LC_Step, LS_AppT, LS_BetaT |].
  eapply LC_Trans; [apply LC_Step, LS_BetaT |].
  rewrite inst_tm2_compose. apply LC_Refl.
Qed.

(* shifting past two term variables, then filling them, gives the term back *)
Lemma subst2_lift2L u t e : subst_ltm var_ty (scons u (scons t var_tm)) var_ltm (lift2L e) = e.
Proof. unfold lift2L. rewrite renSubst_ltm. apply idSubst_ltm; intros n; reflexivity. Qed.

Lemma subst2_lift2T u t s : subst_tm var_ty (scons u (scons t var_tm)) (lift2T s) = s.
Proof. unfold lift2T. rewrite renSubst_tm. apply idSubst_tm; intros n; reflexivity. Qed.

(* Bool[ρ](t, u)  converts to  t =_Bool u *)
Lemma bool_unfold ρ t u : lconv (app2 (relT TBool ρ) t u) (t =[TBool] u).
Proof. exact (beta2 _ _ _ t u). Qed.

(* (A → B)[ρ](f, g)  converts to  ∀v w. A[ρ](v, w) ⇒ B[ρ](f v, g w),  shifted past v, w *)
Lemma arr_unfold ρ A B f g :
  lconv (app2 (relT (TArr A B) ρ) f g)
        (∀ᵥ tL ρ A, ∀ᵥ tR ρ A,
           app2 (lift2L (relT A ρ)) (var_tm 1) (var_tm 0) ⇒
           app2 (lift2L (relT B ρ)) (App (lift2T f) (var_tm 1)) (App (lift2T g) (var_tm 0))).
Proof.
  eapply LC_Trans; [apply beta2 |].
  (* the relations were computed under four binders; f and g sit under two *)
  assert (EA : forall C, subst_ltm (up_tm_ty (up_tm_ty var_ty)) (up_tm_tm (up_tm_tm (scons g (scons f var_tm))))
                            (up_tm_ltm (up_tm_ltm var_ltm)) (relT C (envTm 4 ρ)) = lift2L (relT C ρ)).
  { intros C. rewrite relT_envTm, renSubst_ltm. unfold lift2L. rewrite rinstInst'_ltm.
    apply ext_ltm; intros n; unfold_ups; cbn; reflexivity. }
  assert (Ef : forall s, ren_tm id shift (ren_tm id shift s) = lift2T s).
  { intros s. unfold lift2T. rewrite renRen_tm. apply extRen_tm; intros n; reflexivity. }
  cbn [subst_ltm app2]. rewrite !EA, subst_ty_up_tm, !subst_ty_id.
  (* the bound v, w stay put; f and g are shifted past them *)
  set (σ := up_tm_tm (up_tm_tm (scons g (scons f var_tm)))).
  assert (E1 : subst_tm (up_tm_ty (up_tm_ty var_ty)) σ (var_tm 1) = var_tm 1) by reflexivity.
  assert (E0 : subst_tm (up_tm_ty (up_tm_ty var_ty)) σ (var_tm 0) = var_tm 0) by reflexivity.
  assert (Ef3 : subst_tm (up_tm_ty (up_tm_ty var_ty)) σ (App (var_tm 3) (var_tm 1)) = App (lift2T f) (var_tm 1)).
  { rewrite <- Ef. reflexivity. }
  assert (Eg2 : subst_tm (up_tm_ty (up_tm_ty var_ty)) σ (App (var_tm 2) (var_tm 0)) = App (lift2T g) (var_tm 0)).
  { rewrite <- Ef. reflexivity. }
  rewrite E1, E0, Ef3, Eg2. apply LC_Refl.
Qed.

(* (∀X.A)[ρ](f, g)  converts to  ∀Y Z. ∀R : Y → Z → Prop. A[ρ, X ↦ (Y, Z, R)](f [Y], g [Z]) *)
Lemma all_unfold ρ A f g :
  lconv (app2 (relT (TAll A) ρ) f g)
        (∀ₜ, ∀ₜ, ∀ₗ LRel (var_ty 1) (var_ty 0),
           app2 (relT A (extT ρ)) (TApp (ren_tm sh2 id f) (var_ty 1)) (TApp (ren_tm sh2 id g) (var_ty 0))).
Proof.
  eapply LC_Trans; [apply beta2 |].
  cbn [subst_ltm app2].
  (* the relation was computed under f, g; filling them gives the relation at extT ρ *)
  rewrite <- rel_subst.
  rewrite (rel_ext A _ (extT ρ)).
  2: { split; [| split]; intros [|n]; unfold_ups; cbn; try reflexivity.
       - rewrite renSubst_ty. symmetry. rewrite <- (rinstId'_ty (ren_ty sh2 (tyL ρ n))).
         rewrite renRen_ty, rinstInst'_ty. symmetry. apply ext_ty; intros m; reflexivity.
       - rewrite renSubst_ty. symmetry. rewrite <- (rinstId'_ty (ren_ty sh2 (tyR ρ n))).
         rewrite renRen_ty, rinstInst'_ty. symmetry. apply ext_ty; intros m; reflexivity.
       - rewrite !renRen_ltm, renSubst_ltm, rinstInst'_ltm. apply ext_ltm; intros m; reflexivity. }
  assert (Ef : forall s, ren_tm id id (ren_tm shift id (ren_tm shift id s)) = ren_tm sh2 id s).
  { intros s. rewrite !renRen_tm. apply extRen_tm; intros n; reflexivity. }
  set (σty := up_ltm_ty (up_ty_ty (up_ty_ty var_ty))).
  set (σtm := up_ltm_tm (up_ty_tm (up_ty_tm (scons g (scons f var_tm))))).
  assert (Ef1 : subst_tm σty σtm (TApp (var_tm 1) (var_ty 1)) = TApp (ren_tm sh2 id f) (var_ty 1)).
  { rewrite <- Ef. reflexivity. }
  assert (Eg0 : subst_tm σty σtm (TApp (var_tm 0) (var_ty 0)) = TApp (ren_tm sh2 id g) (var_ty 0)).
  { rewrite <- Ef. reflexivity. }
  rewrite Ef1, Eg0. apply LC_Refl.
Qed.

(* ---- the rules ---- *)

Lemma rel_bool_I Γ Δ Φ ρ t u :
  Γ ⨾ Δ ∣ Φ ⊢ t =[TBool] u -> Γ ⨾ Δ ∣ Φ ⊢ app2 (relT TBool ρ) t u.
Proof. intros H. exact (D_Conv _ _ _ _ _ H (LC_Sym _ _ (bool_unfold ρ t u))). Qed.

Lemma rel_bool_E Γ Δ Φ ρ t u :
  Γ ⨾ Δ ∣ Φ ⊢ app2 (relT TBool ρ) t u -> Γ ⨾ Δ ∣ Φ ⊢ t =[TBool] u.
Proof. intros H. exact (D_Conv _ _ _ _ _ H (bool_unfold ρ t u)). Qed.

(* shifting a hypothesis list past two term variables *)
Lemma map_lift2L Φ : map lift_tm (map lift_tm Φ) = map lift2L Φ.
Proof.
  rewrite map_map. apply map_ext. intros φ. unfold lift_tm, lift2L.
  rewrite renRen_ltm. apply extRen_ltm; intros n; reflexivity.
Qed.

(* premise: under v, w and the hypothesis A[ρ](v, w), conclude B[ρ](f v, g w) *)
Lemma rel_arr_I Γ Δ Φ ρ A B f g :
  tR ρ A :: tL ρ A :: Γ ⨾ Δ ∣ app2 (lift2L (relT A ρ)) (var_tm 1) (var_tm 0) :: map lift2L Φ
     ⊢ app2 (lift2L (relT B ρ)) (App (lift2T f) (var_tm 1)) (App (lift2T g) (var_tm 0)) ->
  Γ ⨾ Δ ∣ Φ ⊢ app2 (relT (TArr A B) ρ) f g.
Proof.
  intros H. eapply D_Conv; [| exact (LC_Sym _ _ (arr_unfold ρ A B f g))].
  apply D_AllVI, D_AllVI, D_ImpI. rewrite map_lift2L. exact H.
Qed.

Lemma rel_arr_E Γ Δ Φ ρ A B f g v w :
  Γ ⊢ₜ v : tL ρ A -> Γ ⊢ₜ w : tR ρ A ->
  Γ ⨾ Δ ∣ Φ ⊢ app2 (relT (TArr A B) ρ) f g ->
  Γ ⨾ Δ ∣ Φ ⊢ app2 (relT A ρ) v w ->
  Γ ⨾ Δ ∣ Φ ⊢ app2 (relT B ρ) (App f v) (App g w).
Proof.
  intros Hv Hw H HA.
  pose proof (D_Conv _ _ _ _ _ H (arr_unfold ρ A B f g)) as H1.
  pose proof (D_AllVE _ _ _ _ _ v H1 Hv) as H2.
  rewrite inst_tm_allV, subst_ty_id in H2.
  pose proof (D_AllVE _ _ _ _ _ w H2 Hw) as H3.
  rewrite inst_tm2_compose in H3. cbn [subst_ltm app2 subst_tm] in H3.
  rewrite !subst2_lift2L, !subst2_lift2T in H3.
  exact (D_ImpE _ _ _ _ _ H3 HA).
Qed.

(* premise: under Y, Z and R : Y → Z → Prop, conclude A[ρ, X ↦ (Y, Z, R)](f [Y], g [Z]) *)
Lemma rel_all_I Γ Δ Φ ρ A f g :
  shiftT (shiftT Γ) ⨾ LRel (var_ty 1) (var_ty 0) :: shiftL (shiftL Δ)
     ∣ map lift_ltm (map lift_ty (map lift_ty Φ))
     ⊢ app2 (relT A (extT ρ)) (TApp (ren_tm sh2 id f) (var_ty 1)) (TApp (ren_tm sh2 id g) (var_ty 0)) ->
  Γ ⨾ Δ ∣ Φ ⊢ app2 (relT (TAll A) ρ) f g.
Proof.
  intros H. eapply D_Conv; [| exact (LC_Sym _ _ (all_unfold ρ A f g))].
  apply D_AllTI, D_AllTI, D_AllLI. exact H.
Qed.

(* the three eliminations of ∀Y. ∀Z. ∀R. e compose into one simultaneous substitution *)
Lemma inst3 e B B' R :
  instP_ltm (subst_ltm (up_ltm_ty (scons B' var_ty)) (up_ltm_tm var_tm) (up_ltm_ltm var_ltm)
               (subst_ltm (up_ltm_ty (up_ty_ty (scons B var_ty))) (up_ltm_tm (up_ty_tm var_tm))
                          (up_ltm_ltm (up_ty_ltm var_ltm)) e)) R
  = subst_ltm (scons B' (scons B var_ty)) var_tm (scons R var_ltm) e.
Proof.
  unfold instP_ltm. rewrite !substSubst_ltm. apply ext_ltm; intros n; unfold_ups; cbn.
  - destruct n as [|[|n]]; cbn.
    + rewrite rinstId'_ty. apply subst_ty_id.
    + rewrite rinstId'_ty, renSubst_ty. apply idSubst_ty. intros m. reflexivity.
    + reflexivity.
  - reflexivity.
  - destruct n; reflexivity.
Qed.

Lemma rel_all_E Γ Δ Φ ρ A f g B B' R :
  Γ ⨾ Δ ⊢ₗ R : LRel B B' ->
  Γ ⨾ Δ ∣ Φ ⊢ app2 (relT (TAll A) ρ) f g ->
  Γ ⨾ Δ ∣ Φ ⊢ app2 (relT A (consEnv B B' R ρ)) (TApp f B) (TApp g B').
Proof.
  intros HR H.
  pose proof (D_Conv _ _ _ _ _ H (all_unfold ρ A f g)) as H1.
  pose proof (D_AllTE _ _ _ _ B H1) as H2.
  pose proof (D_AllTE _ _ _ _ B' H2) as H3.
  (* R's type after the two type instantiations is B → B' → Prop *)
  assert (Hτ : Γ ⨾ Δ ⊢ₗ R : LArrT (subst_ty (scons B' var_ty) (ren_ty shift B)) (LArrT B' LProp)).
  { fold (ty_inst (ren_ty shift B) B'). rewrite ty_inst_shift. exact HR. }
  pose proof (D_AllLE _ _ _ _ _ R H3 Hτ) as H4.
  set (body := app2 (relT A (extT ρ)) (TApp (ren_tm sh2 id f) (var_ty 1)) (TApp (ren_tm sh2 id g) (var_ty 0))).
  change (Γ ⨾ Δ ∣ Φ ⊢ instP_ltm (subst_ltm (up_ltm_ty (scons B' var_ty)) (up_ltm_tm var_tm) (up_ltm_ltm var_ltm)
            (subst_ltm (up_ltm_ty (up_ty_ty (scons B var_ty))) (up_ltm_tm (up_ty_tm var_tm))
                       (up_ltm_ltm (up_ty_ltm var_ltm)) body)) R) in H4.
  rewrite inst3 in H4. unfold body in H4. cbn [subst_ltm app2 subst_tm] in H4.
  rewrite relT_inst in H4.
  (* f and g lose their double type shift *)
  assert (Es : forall s, subst_tm (scons B' (scons B var_ty)) var_tm (ren_tm sh2 id s) = s).
  { intros s. rewrite renSubst_tm. apply idSubst_tm; intros m; reflexivity. }
  rewrite !Es in H4. exact H4.
Qed.



(* ----- Layer 3: graph relations ⟨h⟩ = λx y. h x = y ----- *)

Definition graph (A B : ty) (h : tm) : ltm :=
  LLamT A (LLamT B (App (ren_tm id sh2 h) (var_tm 1) =[B] var_tm 0)).

(* ⟨h⟩(t, u)  converts to  h t =_B u *)
Lemma graph_unfold A B h t u : lconv (app2 (graph A B h) t u) (App h t =[B] u).
Proof.
  eapply LC_Trans; [apply beta2 |].
  cbn [subst_ltm subst_tm]. rewrite subst_ty_id.
  change (ren_tm id sh2 h) with (lift2T h). rewrite subst2_lift2T. apply LC_Refl.
Qed.

Lemma graph_I Γ Δ Φ A B h t u :
  Γ ⨾ Δ ∣ Φ ⊢ App h t =[B] u -> Γ ⨾ Δ ∣ Φ ⊢ app2 (graph A B h) t u.
Proof. intros H. exact (D_Conv _ _ _ _ _ H (LC_Sym _ _ (graph_unfold A B h t u))). Qed.

Lemma graph_E Γ Δ Φ A B h t u :
  Γ ⨾ Δ ∣ Φ ⊢ app2 (graph A B h) t u -> Γ ⨾ Δ ∣ Φ ⊢ App h t =[B] u.
Proof. intros H. exact (D_Conv _ _ _ _ _ H (graph_unfold A B h t u)). Qed.

(* ----- Reynolds' graph lemma, for the two shapes an abstract type is used at ----- *)

(* a graph shifted past two term variables is the graph of the shifted function *)
Lemma lift2L_graph A B h : lift2L (graph A B h) = graph A B (lift2T h).
Proof.
  unfold lift2L, graph, lift2T. cbn [ren_ltm ren_ty ren_tm].
  rewrite !rinstId'_ty, !renRen_tm.
  rewrite (extRen_tm (core.funcomp (upRen_tm_ty (upRen_tm_ty id)) id)
                     (core.funcomp (upRen_tm_tm (upRen_tm_tm sh2)) sh2) id (core.funcomp sh2 sh2)
                     (fun n => eq_refl) (fun n => eq_refl)).
  reflexivity.
Qed.

(* a term shifted once, lifted past two more binders, then its first binder filled with var 1 *)
Lemma inst_lift1 t :
  subst_tm var_ty (scons (var_tm 1) var_tm) (ren_tm (upRen_tm_ty id) (upRen_tm_tm sh2) (ren_tm id shift t))
  = lift2T t.
Proof.
  unfold lift2T. rewrite renRen_tm, renSubst_tm, rinstInst'_tm. apply ext_tm; intros n; reflexivity.
Qed.

(* endomaps: if h ∘ f = g ∘ h then (X → X)[X ↦ ⟨h⟩](f, g) *)
Lemma ren_ty_upRen_id A : ren_ty (upRen_tm_ty id) A = A.
Proof. exact (rinstId'_ty A). Qed.

Lemma graph_endo Γ Δ Φ ρ A A' h f g :
  Γ ⨾ Δ ∣ Φ ⊢ (∀ᵥ A, App (ren_tm id shift h) (App (ren_tm id shift f) (var_tm 0))
                       =[A'] App (ren_tm id shift g) (App (ren_tm id shift h) (var_tm 0))) ->
  Γ ⨾ Δ ∣ Φ ⊢ app2 (relT (TArr (var_ty 0) (var_ty 0)) (consEnv A A' (graph A A' h) ρ)) f g.
Proof.
  intros HP. match type of HP with deriv _ _ _ ?P => set (φP := P) in HP end.
  refine (D_ImpE _ _ _ _ _ _ HP). apply D_ImpI.
  apply rel_arr_I. cbn [map].
  match goal with |- deriv ?G ?D ?P _ => set (Γ3 := G); set (Φ3 := P) end.
  assert (HPl : Γ3 ⨾ Δ ∣ Φ3 ⊢ lift2L φP) by (apply D_Hyp; unfold Φ3; right; left; reflexivity).
  (* the hypothesis  h v = w *)
  assert (Hvw : Γ3 ⨾ Δ ∣ Φ3 ⊢ App (lift2T h) (var_tm 1) =[A'] var_tm 0).
  { apply (graph_E _ _ _ A). rewrite <- lift2L_graph. apply D_Hyp. unfold Φ3. left. reflexivity. }
  (* the premise at v:  h (f v) = g (h v) *)
  assert (Hv : Γ3 ⨾ Δ ∣ Φ3 ⊢ App (lift2T h) (App (lift2T f) (var_tm 1)) =[A'] App (lift2T g) (App (lift2T h) (var_tm 1))).
  { assert (Tv : Γ3 ⊢ₜ var_tm 1 : ren_ty id A) by (rewrite rinstId'_ty; apply T_Var; reflexivity).
    pose proof (D_AllVE _ _ _ _ _ (var_tm 1) HPl Tv) as H.
    unfold instP_tm, φP in H. cbn [subst_ltm subst_tm lift2L ren_ltm ren_tm] in H.
    rewrite ren_ty_upRen_id, subst_ty_id, !inst_lift1 in H. exact H. }
  (* substitute w := h v, then the goal is the premise *)
  change (lift2L (relT (var_ty 0) (consEnv A A' (graph A A' h) ρ))) with (lift2L (graph A A' h)).
  rewrite lift2L_graph. apply graph_I.
  pose proof (D_Subst _ _ _ A' (App (lift2T h) (var_tm 1)) (var_tm 0)
                (App (ren_tm id shift (lift2T h)) (App (ren_tm id shift (lift2T f)) (var_tm 2))
                   =[A'] App (ren_tm id shift (lift2T g)) (var_tm 0)) Hvw) as S.
  unfold instP_tm in S. cbn [subst_ltm subst_tm] in S. rewrite subst_ty_id, !subst1_shift in S.
  exact (S Hv).
Qed.

(* observations: if r = r' ∘ h then (X → Bool)[X ↦ ⟨h⟩](r, r') *)
Lemma graph_obs Γ Δ Φ ρ A A' h r r' :
  Γ ⨾ Δ ∣ Φ ⊢ (∀ᵥ A, App (ren_tm id shift r) (var_tm 0)
                       =[TBool] App (ren_tm id shift r') (App (ren_tm id shift h) (var_tm 0))) ->
  Γ ⨾ Δ ∣ Φ ⊢ app2 (relT (TArr (var_ty 0) TBool) (consEnv A A' (graph A A' h) ρ)) r r'.
Proof.
  intros HP. match type of HP with deriv _ _ _ ?P => set (φP := P) in HP end.
  refine (D_ImpE _ _ _ _ _ _ HP). apply D_ImpI.
  apply rel_arr_I. cbn [map].
  match goal with |- deriv ?G ?D ?P _ => set (Γ3 := G); set (Φ3 := P) end.
  assert (HPl : Γ3 ⨾ Δ ∣ Φ3 ⊢ lift2L φP) by (apply D_Hyp; unfold Φ3; right; left; reflexivity).
  (* the hypothesis  h v = w *)
  assert (Hvw : Γ3 ⨾ Δ ∣ Φ3 ⊢ App (lift2T h) (var_tm 1) =[A'] var_tm 0).
  { apply (graph_E _ _ _ A). rewrite <- lift2L_graph. apply D_Hyp. unfold Φ3. left. reflexivity. }
  (* the premise at v:  r v = r' (h v) *)
  assert (Hv : Γ3 ⨾ Δ ∣ Φ3 ⊢ App (lift2T r) (var_tm 1) =[TBool] App (lift2T r') (App (lift2T h) (var_tm 1))).
  { assert (Tv : Γ3 ⊢ₜ var_tm 1 : ren_ty id A) by (rewrite rinstId'_ty; apply T_Var; reflexivity).
    pose proof (D_AllVE _ _ _ _ _ (var_tm 1) HPl Tv) as H.
    unfold instP_tm, φP in H. cbn [subst_ltm subst_tm lift2L ren_ltm ren_tm] in H.
    rewrite !inst_lift1 in H. exact H. }
  (* Bool's relation is equality; substitute w := h v *)
  change (lift2L (relT TBool (consEnv A A' (graph A A' h) ρ))) with (relT TBool (consEnv A A' (graph A A' h) ρ)).
  apply rel_bool_I.
  pose proof (D_Subst _ _ _ A' (App (lift2T h) (var_tm 1)) (var_tm 0)
                (App (ren_tm id shift (lift2T r)) (var_tm 2)
                   =[TBool] App (ren_tm id shift (lift2T r')) (var_tm 0)) Hvw) as S.
  unfold instP_tm in S. cbn [subst_ltm subst_tm] in S. rewrite !subst1_shift in S.
  exact (S Hv).
Qed.

(* weakening past two type variables and two term variables, as under ∀Y Z and λh h' *)
Lemma typed_lift4 Γ X Y t A :
  Γ ⊢ₜ t : A -> X :: Y :: shiftT (shiftT Γ) ⊢ₜ ren_tm sh2 sh2 t : ren_ty sh2 A.
Proof.
  intros Ht. apply (typed_ren _ _ _ Ht). intros x. cbn. unfold shiftT. rewrite !nth_error_map.
  destruct (nth_error Γ x); [cbn | reflexivity]. f_equal.
  rewrite renRen_ty. apply extRen_ty. intros n. reflexivity.
Qed.

(* the two sides of a type shifted past the new X, under the ∀ clause's environment *)
Lemma tL_extT_shift ρ C : tL (extT ρ) (ren_ty shift C) = ren_ty sh2 (tL ρ C).
Proof. unfold tL. rewrite renSubst_ty, substRen_ty. apply ext_ty. intros n. reflexivity. Qed.

Lemma tR_extT_shift ρ C : tR (extT ρ) (ren_ty shift C) = ren_ty sh2 (tR ρ C).
Proof. unfold tR. rewrite renSubst_ty, substRen_ty. apply ext_ty. intros n. reflexivity. Qed.

(* a type shifted past X, related under ∀Y Z R and λh h', is the original relation shifted *)
Lemma relT_lift A ρ : relT (ren_ty shift A) (envTm 2 (extT ρ)) = ren_ltm sh2 sh2 shift (relT A ρ).
Proof.
  rewrite rel_tren, <- rel_ren. apply rel_ext.
  split; [| split]; intros n; cbn; try reflexivity.
  rewrite renRen_ltm. apply extRen_ltm; intros m; reflexivity.
Qed.

(* a hypothesis carried under ∀Y Z R and λh h' *)
Lemma lift_hyp φ : lift2L (lift_ltm (lift_ty (lift_ty φ))) = ren_ltm sh2 sh2 shift φ.
Proof.
  unfold lift2L, lift_ltm, lift_ty. rewrite !renRen_ltm. apply extRen_ltm; intros n; reflexivity.
Qed.

(* a term shifted past Y, Z, then applied to a type variable and shifted past h, h' *)
Lemma lift2T_TApp q k : lift2T (TApp (ren_tm sh2 id q) (var_ty k)) = TApp (ren_tm sh2 sh2 q) (var_ty k).
Proof.
  unfold lift2T. cbn [ren_tm ren_ty]. rewrite renRen_tm.
  rewrite (extRen_tm (core.funcomp id sh2) (core.funcomp sh2 id) sh2 sh2 (fun n => eq_refl) (fun n => eq_refl)).
  reflexivity.
Qed.

(* ∃ introduction for relations: bodies related at some S give related packages *)
Lemma rel_pack Γ Δ Φ T A A' S v v' :
  Γ ⨾ Δ ⊢ₗ S : LRel A A' ->
  Γ ⊢ₜ v : ty_inst T A -> Γ ⊢ₜ v' : ty_inst T A' ->
  Γ ⨾ Δ ∣ Φ ⊢ app2 (relT T (consEnv A A' S eqEnv)) v v' ->
  Γ ⨾ Δ ∣ Φ ⊢ app2 (relT (ExTy T) eqEnv) (pack T A v) (pack T A' v').
Proof.
  intros HS Tv Tv' HT.
  (* carry the hypothesis under the binders as an implication *)
  refine (D_ImpE _ _ _ _ _ _ HT).
  apply D_ImpI.
  (* ∀Y Z. ∀R : Y → Z → Prop.  then  ∀k k'. (∀X. T → Y)[…](k, k') ⇒ … *)
  apply rel_all_I. apply rel_arr_I. cbn [map].
  match goal with |- deriv ?G ?D ?P _ => set (Γ3 := G); set (Δ3 := D); set (Φ3 := P) end.
  set (ρ2 := envTm 2 (extT eqEnv)).
  set (A2 := ren_ty sh2 A). set (A2' := ren_ty sh2 A'). set (S2 := ren_ltm sh2 sh2 shift S).
  set (v2 := ren_tm sh2 sh2 v). set (v2' := ren_tm sh2 sh2 v').
  set (T2 := ren_ty (up_ren sh2) T).
  (* the hypothesis on the continuations k, k' (= var 1, var 0), at ρ2 *)
  assert (Hk : Γ3 ⨾ Δ3 ∣ Φ3 ⊢ app2 (relT (ExK T) ρ2) (var_tm 1) (var_tm 0)).
  { unfold ρ2. rewrite relT_envTm. apply D_Hyp. unfold Φ3. left. reflexivity. }
  (* S, shifted under the binders, still relates A and A' *)
  assert (HS2 : Γ3 ⨾ Δ3 ⊢ₗ S2 : LRel A2 A2').
  { apply (ltyped_ren_gen _ _ _ _ HS sh2 sh2 shift).
    - intros x. unfold Γ3. cbn [nth_error sh2]. unfold shiftT. rewrite !nth_error_map.
      destruct (nth_error Γ x); [cbn; f_equal; rewrite renRen_ty; apply extRen_ty; intros n; reflexivity | reflexivity].
    - intros i. unfold Δ3. cbn [nth_error shift]. unfold shiftL. rewrite !nth_error_map.
      destruct (nth_error Δ i); [cbn; f_equal; rewrite renRen_lty; apply extRen_lty; intros n; reflexivity | reflexivity]. }
  (* instantiate the continuations' ∀X at A and A', related by S *)
  pose proof (rel_all_E _ _ _ ρ2 (TArr (ren_ty (up_ren shift) T) (var_ty 1)) (var_tm 1) (var_tm 0)
                A2 A2' S2 HS2 Hk) as Hk2.
  (* the bodies' relation, carried under the binders *)
  assert (HT3 : Γ3 ⨾ Δ3 ∣ Φ3 ⊢ app2 (relT (ren_ty (up_ren shift) T) (consEnv A2 A2' S2 ρ2)) v2 v2').
  { rewrite rel_tren.
    rewrite (rel_ext T _ (renv_ren sh2 sh2 shift (consEnv A A' S eqEnv))).
    - rewrite rel_ren.
      change (app2 (ren_ltm sh2 sh2 shift (relT T (consEnv A A' S eqEnv))) v2 v2')
        with (ren_ltm sh2 sh2 shift (app2 (relT T (consEnv A A' S eqEnv)) v v')).
      rewrite <- lift_hyp. apply D_Hyp. unfold Φ3. right. left. reflexivity.
    - (* every component computes: eqEnv's relations are closed *)
      split; [| split]; intros [|n]; reflexivity. }
  (* typing of the shifted bodies *)
  assert (Tv2 : Γ3 ⊢ₜ v2 : tL (consEnv A2 A2' S2 ρ2) (ren_ty (up_ren shift) T)).
  { assert (E : tL (consEnv A2 A2' S2 ρ2) (ren_ty (up_ren shift) T) = ren_ty sh2 (ty_inst T A)).
    { unfold tL, ty_inst. rewrite renSubst_ty, substRen_ty. apply ext_ty; intros [|n]; reflexivity. }
    rewrite E. apply typed_lift4. exact Tv. }
  assert (Tv2' : Γ3 ⊢ₜ v2' : tR (consEnv A2 A2' S2 ρ2) (ren_ty (up_ren shift) T)).
  { assert (E : tR (consEnv A2 A2' S2 ρ2) (ren_ty (up_ren shift) T) = ren_ty sh2 (ty_inst T A')).
    { unfold tR, ty_inst. rewrite renSubst_ty, substRen_ty. apply ext_ty; intros [|n]; reflexivity. }
    rewrite E. apply typed_lift4. exact Tv'. }
  (* R (k [A] v) (k' [A'] v'), by the arrow rule *)
  pose proof (rel_arr_E _ _ _ (consEnv A2 A2' S2 ρ2) (ren_ty (up_ren shift) T) (var_ty 1)
                (TApp (var_tm 1) A2) (TApp (var_tm 0) A2') v2 v2' Tv2 Tv2' Hk2 HT3) as E2.
  (* the goal's arguments are the packages, shifted and applied:  pack↑ [Y] k  and  pack'↑ [Z] k' *)
  rewrite !lift2T_TApp, !ren_pack. fold A2 A2' v2 v2' T2.
  (* the continuations' types *)
  assert (Tk : Γ3 ⊢ₜ var_tm 1 : TAll (TArr T2 (ren_ty shift (var_ty 1)))).
  { apply T_Var. unfold Γ3. cbn [nth_error]. f_equal. unfold tL, ExK, T2. cbn [subst_ty].
    f_equal. f_equal; try reflexivity.
    rewrite renSubst_ty, rinstInst'_ty. apply ext_ty; intros [|[|n]]; reflexivity. }
  assert (Tk' : Γ3 ⊢ₜ var_tm 0 : TAll (TArr T2 (ren_ty shift (var_ty 0)))).
  { apply T_Var. unfold Γ3. cbn [nth_error]. f_equal. unfold tR, ExK, T2. cbn [subst_ty].
    f_equal. f_equal; try reflexivity.
    rewrite renSubst_ty, rinstInst'_ty. apply ext_ty; intros [|[|n]]; reflexivity. }
  assert (Tv3 : Γ3 ⊢ₜ v2 : ty_inst T2 A2).
  { unfold T2, A2. rewrite <- ren_ty_inst. apply typed_lift4. exact Tv. }
  assert (Tv3' : Γ3 ⊢ₜ v2' : ty_inst T2 A2').
  { unfold T2, A2'. rewrite <- ren_ty_inst. apply typed_lift4. exact Tv'. }
  (* pack application:  pack⟨A2, v2⟩ [Y] k = k [A2] v2,  and on the right *)
  set (M1 := App (TApp (pack T2 A2 v2) (var_ty 1)) (var_tm 1)).
  set (M2 := App (TApp (pack T2 A2' v2') (var_ty 0)) (var_tm 0)).
  set (L1 := App (TApp (var_tm 1) A2) v2). set (L2 := App (TApp (var_tm 0) A2') v2').
  assert (PA : Γ3 ⨾ Δ3 ∣ Φ3 ⊢ M1 =[var_ty 1] L1) by (apply pack_app; assumption).
  assert (PB : Γ3 ⨾ Δ3 ∣ Φ3 ⊢ M2 =[var_ty 0] L2) by (apply pack_app; assumption).
  assert (TM1 : Γ3 ⊢ₜ M1 : var_ty 1).
  { apply (T_App _ (TAll (TArr T2 (ren_ty shift (var_ty 1))))); [| exact Tk].
    rewrite <- ex_inst. apply T_TApp, T_Pack. exact Tv3. }
  assert (TM2 : Γ3 ⊢ₜ M2 : var_ty 0).
  { apply (T_App _ (TAll (TArr T2 (ren_ty shift (var_ty 0))))); [| exact Tk'].
    rewrite <- ex_inst. apply T_TApp, T_Pack. exact Tv3'. }
  (* Leibniz on the left argument, then on the right:  R L1 L2  ⟶  R M1 L2  ⟶  R M1 M2 *)
  pose proof (D_Subst _ _ _ (var_ty 1) L1 M1 (LAppT (LAppT (var_ltm 0) (var_tm 0)) (ren_tm id shift L2))
                (eq_sym _ _ _ _ _ _ TM1 PA)) as S1.
  unfold instP_tm in S1. cbn [subst_ltm subst_tm] in S1. rewrite !subst1_shift in S1.
  specialize (S1 E2).
  pose proof (D_Subst _ _ _ (var_ty 0) L2 M2 (LAppT (LAppT (var_ltm 0) (ren_tm id shift M1)) (var_tm 0))
                (eq_sym _ _ _ _ _ _ TM2 PB)) as S2'.
  unfold instP_tm in S2'. cbn [subst_ltm subst_tm] in S2'. rewrite !subst1_shift in S2'.
  exact (S2' S1).
Qed.

(* × introduction for relations: componentwise related pairs are related *)
Lemma rel_pair Γ Δ Φ ρ A B a a' b b' :
  Γ ⊢ₜ a : tL ρ A -> Γ ⊢ₜ a' : tR ρ A -> Γ ⊢ₜ b : tL ρ B -> Γ ⊢ₜ b' : tR ρ B ->
  Γ ⨾ Δ ∣ Φ ⊢ app2 (relT A ρ) a a' ->
  Γ ⨾ Δ ∣ Φ ⊢ app2 (relT B ρ) b b' ->
  Γ ⨾ Δ ∣ Φ ⊢ app2 (relT (ProdTy A B) ρ)
                   (pair (tL ρ A) (tL ρ B) a b) (pair (tR ρ A) (tR ρ B) a' b').
Proof.
  intros Ta Ta' Tb Tb' HA HB.
  (* carry the two hypotheses under the binders as implications *)
  refine (D_ImpE _ _ _ _ _ (D_ImpE _ _ _ _ _ _ HA) HB).
  apply D_ImpI, D_ImpI.
  (* ∀Y Z. ∀R : Y → Z → Prop.  then  ∀h h'. K[ρ, X ↦ (Y, Z, R)](h, h') ⇒ … *)
  apply rel_all_I. apply rel_arr_I. cbn [map].
  (* name the contexts under the binders *)
  match goal with |- deriv ?G ?D ?P _ => set (Γ3 := G); set (Δ3 := D); set (Φ3 := P) end.
  set (ρ2 := envTm 2 (extT ρ)).
  set (a2 := ren_tm sh2 sh2 a). set (a2' := ren_tm sh2 sh2 a').
  set (b2 := ren_tm sh2 sh2 b). set (b2' := ren_tm sh2 sh2 b').
  (* the hypothesis on the continuations h, h' (= var 1, var 0), at ρ2 *)
  assert (Hk : Γ3 ⨾ Δ3 ∣ Φ3 ⊢ app2 (relT (ProdK A B) ρ2) (var_tm 1) (var_tm 0)).
  { unfold ρ2. rewrite relT_envTm. apply D_Hyp. unfold Φ3. left. reflexivity. }
  (* the component facts, carried under the binders *)
  assert (HA3 : Γ3 ⨾ Δ3 ∣ Φ3 ⊢ app2 (relT (ren_ty shift A) ρ2) a2 a2').
  { unfold ρ2. rewrite relT_lift.
    change (app2 (ren_ltm sh2 sh2 shift (relT A ρ)) a2 a2') with (ren_ltm sh2 sh2 shift (app2 (relT A ρ) a a')).
    rewrite <- lift_hyp. apply D_Hyp. unfold Φ3. right. right. left. reflexivity. }
  assert (HB3 : Γ3 ⨾ Δ3 ∣ Φ3 ⊢ app2 (relT (ren_ty shift B) ρ2) b2 b2').
  { unfold ρ2. rewrite relT_lift.
    change (app2 (ren_ltm sh2 sh2 shift (relT B ρ)) b2 b2') with (ren_ltm sh2 sh2 shift (app2 (relT B ρ) b b')).
    rewrite <- lift_hyp. apply D_Hyp. unfold Φ3. right. left. reflexivity. }
  (* typing of the shifted components *)
  assert (Ta2 : forall X Y, X :: Y :: shiftT (shiftT Γ) ⊢ₜ a2 : tL ρ2 (ren_ty shift A)).
  { intros X Y. change (tL ρ2 (ren_ty shift A)) with (tL (extT ρ) (ren_ty shift A)).
    rewrite tL_extT_shift. apply typed_lift4. exact Ta. }
  assert (Ta2' : forall X Y, X :: Y :: shiftT (shiftT Γ) ⊢ₜ a2' : tR ρ2 (ren_ty shift A)).
  { intros X Y. change (tR ρ2 (ren_ty shift A)) with (tR (extT ρ) (ren_ty shift A)).
    rewrite tR_extT_shift. apply typed_lift4. exact Ta'. }
  assert (Tb2 : forall X Y, X :: Y :: shiftT (shiftT Γ) ⊢ₜ b2 : tL ρ2 (ren_ty shift B)).
  { intros X Y. change (tL ρ2 (ren_ty shift B)) with (tL (extT ρ) (ren_ty shift B)).
    rewrite tL_extT_shift. apply typed_lift4. exact Tb. }
  assert (Tb2' : forall X Y, X :: Y :: shiftT (shiftT Γ) ⊢ₜ b2' : tR ρ2 (ren_ty shift B)).
  { intros X Y. change (tR ρ2 (ren_ty shift B)) with (tR (extT ρ) (ren_ty shift B)).
    rewrite tR_extT_shift. apply typed_lift4. exact Tb'. }
  (* R (h a2 b2) (h' a2' b2'), by the arrow rule twice *)
  pose proof (rel_arr_E _ _ _ ρ2 (ren_ty shift A) (TArr (ren_ty shift B) (var_ty 0))
                (var_tm 1) (var_tm 0) a2 a2' (Ta2 _ _) (Ta2' _ _) Hk HA3) as E1.
  pose proof (rel_arr_E _ _ _ ρ2 (ren_ty shift B) (var_ty 0)
                (App (var_tm 1) a2) (App (var_tm 0) a2') b2 b2' (Tb2 _ _) (Tb2' _ _) E1 HB3) as E2.
  (* the goal's arguments are the pairs, shifted and applied:  p↑ [Y] h  and  p'↑ [Z] h' *)
  rewrite !lift2T_TApp, !ren_pair.
  (* the continuations' types *)
  assert (Th : Γ3 ⊢ₜ var_tm 1 : TArr (ren_ty sh2 (tL ρ A)) (TArr (ren_ty sh2 (tL ρ B)) (var_ty 1))).
  { apply T_Var. unfold Γ3. cbn [nth_error]. f_equal. unfold ProdK.
    change (tL (extT ρ) (TArr (ren_ty shift A) (TArr (ren_ty shift B) (var_ty 0))))
      with (TArr (tL (extT ρ) (ren_ty shift A)) (TArr (tL (extT ρ) (ren_ty shift B)) (var_ty 1))).
    rewrite !tL_extT_shift. reflexivity. }
  assert (Th' : Γ3 ⊢ₜ var_tm 0 : TArr (ren_ty sh2 (tR ρ A)) (TArr (ren_ty sh2 (tR ρ B)) (var_ty 0))).
  { apply T_Var. unfold Γ3. cbn [nth_error]. f_equal. unfold ProdK.
    change (tR (extT ρ) (TArr (ren_ty shift A) (TArr (ren_ty shift B) (var_ty 0))))
      with (TArr (tR (extT ρ) (ren_ty shift A)) (TArr (tR (extT ρ) (ren_ty shift B)) (var_ty 0))).
    rewrite !tR_extT_shift. reflexivity. }
  (* pair application:  (a2, b2) [Y] h = h a2 b2,  and on the right *)
  set (M1 := App (TApp (pair (ren_ty sh2 (tL ρ A)) (ren_ty sh2 (tL ρ B)) a2 b2) (var_ty 1)) (var_tm 1)).
  set (M2 := App (TApp (pair (ren_ty sh2 (tR ρ A)) (ren_ty sh2 (tR ρ B)) a2' b2') (var_ty 0)) (var_tm 0)).
  set (L1 := App (App (var_tm 1) a2) b2). set (L2 := App (App (var_tm 0) a2') b2').
  assert (PA : Γ3 ⨾ Δ3 ∣ Φ3 ⊢ M1 =[var_ty 1] L1).
  { apply pair_app; [apply typed_lift4; exact Ta | apply typed_lift4; exact Tb | exact Th]. }
  assert (PB : Γ3 ⨾ Δ3 ∣ Φ3 ⊢ M2 =[var_ty 0] L2).
  { apply pair_app; [apply typed_lift4; exact Ta' | apply typed_lift4; exact Tb' | exact Th']. }
  assert (TM1 : Γ3 ⊢ₜ M1 : var_ty 1).
  { apply (T_App _ (TArr (ren_ty sh2 (tL ρ A)) (TArr (ren_ty sh2 (tL ρ B)) (var_ty 1)))); [| exact Th].
    rewrite <- prod_inst. apply T_TApp, T_Pair; apply typed_lift4; assumption. }
  assert (TM2 : Γ3 ⊢ₜ M2 : var_ty 0).
  { apply (T_App _ (TArr (ren_ty sh2 (tR ρ A)) (TArr (ren_ty sh2 (tR ρ B)) (var_ty 0)))); [| exact Th'].
    rewrite <- prod_inst. apply T_TApp, T_Pair; apply typed_lift4; assumption. }
  (* Leibniz on the left argument, then on the right:  R L1 L2  ⟶  R M1 L2  ⟶  R M1 M2 *)
  pose proof (D_Subst _ _ _ (var_ty 1) L1 M1 (LAppT (LAppT (var_ltm 0) (var_tm 0)) (ren_tm id shift L2))
                (eq_sym _ _ _ _ _ _ TM1 PA)) as S1.
  unfold instP_tm in S1. cbn [subst_ltm subst_tm] in S1. rewrite !subst1_shift in S1.
  specialize (S1 E2).
  pose proof (D_Subst _ _ _ (var_ty 0) L2 M2 (LAppT (LAppT (var_ltm 0) (ren_tm id shift M1)) (var_tm 0))
                (eq_sym _ _ _ _ _ _ TM2 PB)) as S2.
  unfold instP_tm in S2. cbn [subst_ltm subst_tm] in S2. rewrite !subst1_shift in S2.
  exact (S2 S1).
Qed.

(* ---------- Tactics: apply a relation rule, closing its typing premises by computation ---------- *)

(* × introduction; leaves the two component goals *)
Ltac rel_pair_tc := eapply rel_pair; [tc | tc | tc | tc | | ].

(* ∃ introduction at the witness S; leaves the goal that the bodies are related *)
Ltac rel_pack_tc S := eapply (rel_pack _ _ _ _ _ _ S); [repeat econstructor | tc | tc | ].
