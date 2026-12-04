(* The parametricity logic over PL: propositional connectives.
   Judgment  Γ; Θ ∣ Φ ⊢ₗ φ   with Γ term variables, Θ relation variables,
   Φ hypotheses. Well-formedness of propositions is a separate predicate. *)

From Stdlib Require Import List.
Require Import Revive.gen.unscoped Revive.PL Revive.Typing Revive.Semantics Revive.TypeSafety.
Import ListNotations.

(* relation context: value relations and computation relations, with their type pairs *)
Record rctx := RCtx {
  θv : list (vty * vty);       (* R : Rel_v[A, A'] *)
  θc : list (cty * cty)        (* R̲ : Rel_c[B̲, B̲'] *)
}.

(* relational environments, for the relational interpretation of types *)
(* each value type variable X ↦ (tyL X, tyR X, relv X : Rel_v[tyL X, tyR X]),
   each computation type variable X̲ ↦ (ctyL X̲, ctyR X̲, relc X̲ : Rel_c[ctyL X̲, ctyR X̲]) *)
Record renv := REnv {
  tyL  : nat -> vty;  tyR  : nat -> vty;
  ctyL : nat -> cty;  ctyR : nat -> cty;
  relv : nat -> vrel; relc : nat -> crel
}.

(* ---------- Binders: shifting and instantiation ---------- *)

(* shift one variable sort in a proposition, for going under a binder of that sort *)
Definition lift_val  (φ : prop) : prop := ren_prop id id shift id id φ.
Definition lift_vty  (φ : prop) : prop := ren_prop shift id id id id φ.
Definition lift_cty  (φ : prop) : prop := ren_prop id shift id id id φ.
Definition lift_vrel (φ : prop) : prop := ren_prop id id id shift id φ.
Definition lift_crel (φ : prop) : prop := ren_prop id id id id shift φ.

(* relation contexts under a type binder: shift the type pairs *)
Definition pmap {X} (f : X -> X) (p : X * X) : X * X := (f (fst p), f (snd p)).

Definition rctx_shiftV (Θ : rctx) : rctx :=
  RCtx (map (pmap (ren_vty shift id)) (θv Θ)) (map (pmap (ren_cty shift id)) (θc Θ)).
Definition rctx_shiftC (Θ : rctx) : rctx :=
  RCtx (map (pmap (ren_vty id shift)) (θv Θ)) (map (pmap (ren_cty id shift)) (θc Θ)).

(* relation contexts under a relation binder: add R : Rel_v[A,A'] or R̲ : Rel_c[B̲,B̲'] *)
Definition rctx_extV (A A' : vty) (Θ : rctx) : rctx := RCtx ((A, A') :: θv Θ) (θc Θ).
Definition rctx_extC (B B' : cty) (Θ : rctx) : rctx := RCtx (θv Θ) ((B, B') :: θc Θ).

(* instantiate the innermost variable of one sort: φ[V/x], φ[A/X], φ[B̲/X̲], φ[ρ/R], φ[ρ̲/R̲] *)
Definition instP_val  (φ : prop) (V : val)  : prop :=
  subst_prop var_vty var_cty (scons V var_val) var_vrel var_crel φ.
Definition instP_vty  (φ : prop) (A : vty)  : prop :=
  subst_prop (scons A var_vty) var_cty var_val var_vrel var_crel φ.
Definition instP_cty  (φ : prop) (B : cty)  : prop :=
  subst_prop var_vty (scons B var_cty) var_val var_vrel var_crel φ.
Definition instP_vrel (φ : prop) (ρ : vrel) : prop :=
  subst_prop var_vty var_cty var_val (scons ρ var_vrel) var_crel φ.
Definition instP_crel (φ : prop) (ρ : crel) : prop :=
  subst_prop var_vty var_cty var_val var_vrel (scons ρ var_crel) φ.

(* instantiate the two term variables a comprehension binds: φ[V/x, W/y], with y = var 0 *)
Definition instP_val2 (φ : prop) (V W : val) : prop :=
  subst_prop var_vty var_cty (scons W (scons V var_val)) var_vrel var_crel φ.

(* replace the innermost term variable x by s x, leaving the others: φ[s x/x] *)
Definition instP_succ (φ : prop) : prop :=
  subst_prop var_vty var_cty (scons (VS (var_val 0)) (core.funcomp var_val shift)) var_vrel var_crel φ.

(* instantiating a variable that was just shifted in gives the proposition back *)
Lemma inst_lift_val  φ V : instP_val  (lift_val φ)  V = φ.
Proof. unfold instP_val, lift_val. now asimpl. Qed.
Lemma inst_lift_vty  φ A : instP_vty  (lift_vty φ)  A = φ.
Proof. unfold instP_vty, lift_vty. now asimpl. Qed.
Lemma inst_lift_cty  φ B : instP_cty  (lift_cty φ)  B = φ.
Proof. unfold instP_cty, lift_cty. now asimpl. Qed.
Lemma inst_lift_vrel φ ρ : instP_vrel (lift_vrel φ) ρ = φ.
Proof. unfold instP_vrel, lift_vrel. now asimpl. Qed.
Lemma inst_lift_crel φ ρ : instP_crel (lift_crel φ) ρ = φ.
Proof. unfold instP_crel, lift_crel. now asimpl. Qed.

(* ---------- Derived connectives ---------- *)

Definition PTrue : prop := PImp PFalse PFalse.
Definition PNot (φ : prop) : prop := PImp φ PFalse.
Definition PIff (φ ψ : prop) : prop := PAnd (PImp φ ψ) (PImp ψ φ).

(* ---------- Notation ---------- *)

Declare Scope prop_scope.
Delimit Scope prop_scope with P.
Bind Scope prop_scope with prop.

Notation "⊥" := PFalse : prop_scope.
Notation "⊤" := PTrue : prop_scope.
Notation "¬ φ" := (PNot φ) (at level 75, right associativity) : prop_scope.
Notation "φ ∧ ψ" := (PAnd φ ψ) (at level 80, right associativity) : prop_scope.
Notation "φ ∨ ψ" := (POr φ ψ) (at level 85, right associativity) : prop_scope.
Notation "φ ⇒ ψ" := (PImp φ ψ) (at level 90, right associativity) : prop_scope.
Notation "φ ⟺ ψ" := (PIff φ ψ) (at level 95, no associativity) : prop_scope.
(* typed equality: V =_A W on values, M =_B̲ N on computations *)
Notation "V =ᵥ[ A ] W" := (PEqV A V W) (at level 70, W at next level) : prop_scope.
Notation "M =ᶜ[ B ] N" := (PEqC B M N) (at level 70, N at next level) : prop_scope.
(* quantifiers over relations R : Rel_v[A, A'] and R̲ : Rel_c[B̲, B̲']; the bound variable is var_vrel 0 / var_crel 0 *)
Notation "∀ᵣᵥ[ A , A' ] , φ" := (PAllR A A' φ) (at level 97, φ at level 97, right associativity) : prop_scope.
Notation "∃ᵣᵥ[ A , A' ] , φ" := (PExR A A' φ) (at level 97, φ at level 97, right associativity) : prop_scope.
Notation "∀ᵣᶜ[ B , B' ] , φ" := (PAllCR B B' φ) (at level 97, φ at level 97, right associativity) : prop_scope.
Notation "∃ᵣᶜ[ B , B' ] , φ" := (PExCR B B' φ) (at level 97, φ at level 97, right associativity) : prop_scope.
(* quantifiers over terms; the bound variable is var_val 0 in φ *)
Notation "∀ᵥ A , φ" := (PAllV A φ) (at level 97, φ at level 97, right associativity) : prop_scope.
Notation "∃ᵥ A , φ" := (PExV A φ) (at level 97, φ at level 97, right associativity) : prop_scope.
(* quantifiers over value types X and computation types X̲; the bound variable is var_vty 0 / var_cty 0 *)
Notation "∀ₜᵥ , φ" := (PAllT φ) (at level 97, φ at level 97, right associativity) : prop_scope.
Notation "∃ₜᵥ , φ" := (PExT φ) (at level 97, φ at level 97, right associativity) : prop_scope.
Notation "∀ₜᶜ , φ" := (PAllCT φ) (at level 97, φ at level 97, right associativity) : prop_scope.
Notation "∃ₜᶜ , φ" := (PExCT φ) (at level 97, φ at level 97, right associativity) : prop_scope.

Open Scope prop_scope.

(* ---------- Well-formed relations and propositions ---------- *)

(* Γ; Θ ⊢ᵣ ρ : Rel_v[A, A']     Γ; Θ ⊢ᵣ ρ̲ : Rel_c[B̲, B̲']     Γ; Θ ⊢ₚ φ
   A comprehension binds x then y, so its body lives in A' :: A :: Γ (y = var 0).
   Computation relations bind thunks: their body lives in U B̲' :: U B̲ :: Γ. *)

Local Set Warnings "-postfix-notation-not-level-1".     (* the notations end in ] *)

Reserved Notation "Γ ; Θ ⊢ᵣ ρ : 'Rel_v' [ A , A' ]"
  (at level 70, Θ at next level, ρ at next level).
Reserved Notation "Γ ; Θ ⊢ᵣ ρ : 'Rel_c' [ B , B' ]"
  (at level 70, Θ at next level, ρ at next level).
Reserved Notation "Γ ; Θ ⊢ₚ φ"
  (at level 70, Θ at next level, φ at level 98).

Inductive wf_vrel : list vty -> rctx -> vrel -> vty -> vty -> Prop :=
| WR_Var Γ Θ i A A' :
    nth_error (θv Θ) i = Some (A, A') ->
    Γ; Θ ⊢ᵣ var_vrel i : Rel_v[A, A']
| WR_Comp Γ Θ A A' φ :
    A' :: A :: Γ; Θ ⊢ₚ φ ->
    Γ; Θ ⊢ᵣ VComp A A' φ : Rel_v[A, A']

with wf_crel : list vty -> rctx -> crel -> cty -> cty -> Prop :=
| WRC_Var Γ Θ i B B' :
    nth_error (θc Θ) i = Some (B, B') ->
    Γ; Θ ⊢ᵣ var_crel i : Rel_c[B, B']
| WRC_Comp Γ Θ B B' φ :
    TU B' :: TU B :: Γ; Θ ⊢ₚ φ ->
    Γ; Θ ⊢ᵣ CComp B B' φ : Rel_c[B, B']

with wf_prop : list vty -> rctx -> prop -> Prop :=
| WP_False Γ Θ :
    Γ; Θ ⊢ₚ ⊥
| WP_And Γ Θ φ ψ :  Γ; Θ ⊢ₚ φ -> Γ; Θ ⊢ₚ ψ -> Γ; Θ ⊢ₚ φ ∧ ψ
| WP_Or Γ Θ φ ψ :   Γ; Θ ⊢ₚ φ -> Γ; Θ ⊢ₚ ψ -> Γ; Θ ⊢ₚ φ ∨ ψ
| WP_Imp Γ Θ φ ψ :  Γ; Θ ⊢ₚ φ -> Γ; Θ ⊢ₚ ψ -> Γ; Θ ⊢ₚ φ ⇒ ψ
| WP_EqV Γ Θ A V W :
    Γ ⊢ᵛ V : A -> Γ ⊢ᵛ W : A ->
    Γ; Θ ⊢ₚ V =ᵥ[A] W
| WP_EqC Γ Θ B M N :
    Γ ∣ None ⊢ᶜ M : B -> Γ ∣ None ⊢ᶜ N : B ->
    Γ; Θ ⊢ₚ M =ᶜ[B] N
| WP_RelV Γ Θ ρ A A' V W :
    Γ; Θ ⊢ᵣ ρ : Rel_v[A, A'] -> Γ ⊢ᵛ V : A -> Γ ⊢ᵛ W : A' ->
    Γ; Θ ⊢ₚ PRelV ρ V W
| WP_RelC Γ Θ ρ B B' M N :
    Γ; Θ ⊢ᵣ ρ : Rel_c[B, B'] -> Γ ∣ None ⊢ᶜ M : B -> Γ ∣ None ⊢ᶜ N : B' ->
    Γ; Θ ⊢ₚ PRelC ρ M N
| WP_AllV Γ Θ A φ :  A :: Γ; Θ ⊢ₚ φ -> Γ; Θ ⊢ₚ ∀ᵥ A, φ
| WP_ExV Γ Θ A φ :   A :: Γ; Θ ⊢ₚ φ -> Γ; Θ ⊢ₚ ∃ᵥ A, φ
| WP_AllT Γ Θ φ :    shiftV Γ; rctx_shiftV Θ ⊢ₚ φ -> Γ; Θ ⊢ₚ ∀ₜᵥ, φ
| WP_ExT Γ Θ φ :     shiftV Γ; rctx_shiftV Θ ⊢ₚ φ -> Γ; Θ ⊢ₚ ∃ₜᵥ, φ
| WP_AllCT Γ Θ φ :   shiftC Γ; rctx_shiftC Θ ⊢ₚ φ -> Γ; Θ ⊢ₚ ∀ₜᶜ, φ
| WP_ExCT Γ Θ φ :    shiftC Γ; rctx_shiftC Θ ⊢ₚ φ -> Γ; Θ ⊢ₚ ∃ₜᶜ, φ
| WP_AllR Γ Θ A A' φ :   Γ; rctx_extV A A' Θ ⊢ₚ φ -> Γ; Θ ⊢ₚ ∀ᵣᵥ[A, A'], φ
| WP_ExR Γ Θ A A' φ :    Γ; rctx_extV A A' Θ ⊢ₚ φ -> Γ; Θ ⊢ₚ ∃ᵣᵥ[A, A'], φ
| WP_AllCR Γ Θ B B' φ :  Γ; rctx_extC B B' Θ ⊢ₚ φ -> Γ; Θ ⊢ₚ ∀ᵣᶜ[B, B'], φ
| WP_ExCR Γ Θ B B' φ :   Γ; rctx_extC B B' Θ ⊢ₚ φ -> Γ; Θ ⊢ₚ ∃ᵣᶜ[B, B'], φ

where "Γ ; Θ ⊢ᵣ ρ : 'Rel_v' [ A , A' ]" := (wf_vrel Γ Θ ρ A A')
and   "Γ ; Θ ⊢ᵣ ρ : 'Rel_c' [ B , B' ]" := (wf_crel Γ Θ ρ B B')
and   "Γ ; Θ ⊢ₚ φ" := (wf_prop Γ Θ φ).

(* the equality relation at A:  (x:A, y:A). x =_A y *)
Definition eqV (A : vty) : vrel := VComp A A (var_val 1 =ᵥ[A] var_val 0).

(* the equality relation at B̲, over thunks:  (x:U B̲, y:U B̲). force x =ᶜ[B̲] force y *)
Definition eqC (B : cty) : crel := CComp B B (Force (var_val 1) =ᶜ[B] Force (var_val 0)).

Example eqV_wf Γ Θ A : Γ; Θ ⊢ᵣ eqV A : Rel_v[A, A].
Proof. repeat econstructor. Qed.

(* ∀x:B. x =_B x *)
Example refl_bool_wf Γ Θ : Γ; Θ ⊢ₚ ∀ᵥ TBool, var_val 0 =ᵥ[TBool] var_val 0.
Proof. repeat econstructor. Qed.

(* ---------- Relational interpretation of types ---------- *)

(* relV A ρ  and  relC B̲ ρ  are bodies: propositions with two extra term variables,
   x = var_val 1 and y = var_val 0, in front of the context of the environment ρ.
     relV A ρ   relates  x : A[ρ_L]  and  y : A[ρ_R]
     relC B̲ ρ   relates thunks  x : U B̲[ρ_L]  and  y : U B̲[ρ_R]  through  force x, force y
   V[A]ρ(V, W) is then  instP_val2 (relV A ρ) V W. *)

(* the two sides of a type under ρ *)
Definition tLv (ρ : renv) (A : vty) : vty := subst_vty (tyL ρ) (ctyL ρ) A.
Definition tRv (ρ : renv) (A : vty) : vty := subst_vty (tyR ρ) (ctyR ρ) A.
Definition tLc (ρ : renv) (B : cty) : cty := subst_cty (tyL ρ) (ctyL ρ) B.
Definition tRc (ρ : renv) (B : cty) : cty := subst_cty (tyR ρ) (ctyR ρ) B.

Definition sh2 (n : nat) : nat := S (S n).

(* ρ under  ∀Y. ∀Z. ∀R : Rel_v[Y, Z]  with  X ↦ (Y, Z, R):  Y = var_vty 1, Z = var_vty 0, R = var_vrel 0 *)
Definition extV (ρ : renv) : renv := REnv
  (scons (var_vty 1) (fun n => ren_vty sh2 id (tyL ρ n)))
  (scons (var_vty 0) (fun n => ren_vty sh2 id (tyR ρ n)))
  (fun n => ren_cty sh2 id (ctyL ρ n))
  (fun n => ren_cty sh2 id (ctyR ρ n))
  (scons (var_vrel 0) (fun n => ren_vrel sh2 id id shift id (relv ρ n)))
  (fun n => ren_crel sh2 id id shift id (relc ρ n)).

(* ρ under  ∀Y̲. ∀Z̲. ∀R̲ : Rel_c[Y̲, Z̲]  with  X̲ ↦ (Y̲, Z̲, R̲) *)
Definition extC (ρ : renv) : renv := REnv
  (fun n => ren_vty id sh2 (tyL ρ n))
  (fun n => ren_vty id sh2 (tyR ρ n))
  (scons (var_cty 1) (fun n => ren_cty id sh2 (ctyL ρ n)))
  (scons (var_cty 0) (fun n => ren_cty id sh2 (ctyR ρ n)))
  (fun n => ren_vrel id sh2 id id shift (relv ρ n))
  (scons (var_crel 0) (fun n => ren_crel id sh2 id id shift (relc ρ n))).

(* the identity environment: every type variable is itself, related by equality *)
Definition eqEnv : renv := REnv
  var_vty var_vty var_cty var_cty
  (fun X => eqV (var_vty X)) (fun X => eqC (var_cty X)).

(* put a, b in for x, y of a body, and shift its outer term variables past k binders *)
Definition inst2 (φ : prop) (a b : val) (k : nat) : prop :=
  subst_prop var_vty var_cty (scons b (scons a (fun n => var_val (k + n)))) var_vrel var_crel φ.

Fixpoint relV (A : vty) (ρ : renv) {struct A} : prop :=
  match A with
  | var_vty X => PRelV (ren_vrel id id sh2 id id (relv ρ X)) (var_val 1) (var_val 0)
  | TZero => var_val 1 =ᵥ[TZero] var_val 0
  | TBool => var_val 1 =ᵥ[TBool] var_val 0
  | TNat  => var_val 1 =ᵥ[TNat] var_val 0
  | TU B  => relC B ρ
  | TProd A1 A2 =>
      (* ∃ e1 e2 e3 e4. x = (e1, e2) ∧ y = (e3, e4) ∧ V[A1](e1, e3) ∧ V[A2](e2, e4);
         under the four binders x = 5, y = 4, e1 = 3, e2 = 2, e3 = 1, e4 = 0 *)
      ∃ᵥ tLv ρ A1, ∃ᵥ tLv ρ A2, ∃ᵥ tRv ρ A1, ∃ᵥ tRv ρ A2,
        (var_val 5 =ᵥ[TProd (tLv ρ A1) (tLv ρ A2)] Pair (var_val 3) (var_val 2)) ∧
        (var_val 4 =ᵥ[TProd (tRv ρ A1) (tRv ρ A2)] Pair (var_val 1) (var_val 0)) ∧
        inst2 (relV A1 ρ) (var_val 3) (var_val 1) 6 ∧
        inst2 (relV A2 ρ) (var_val 2) (var_val 0) 6
  end

with relC (B : cty) (ρ : renv) {struct B} : prop :=
  match B with
  | var_cty X => PRelC (ren_crel id id sh2 id id (relc ρ X)) (Force (var_val 1)) (Force (var_val 0))
  | TObs => Force (var_val 1) =ᶜ[TObs] Force (var_val 0)
  | TArr A B =>
      (* ∀ v w. V[A](v, w) ⇒ C[B](force x v, force y w);   x = 3, y = 2, v = 1, w = 0 *)
      ∀ᵥ tLv ρ A, ∀ᵥ tRv ρ A,
        inst2 (relV A ρ) (var_val 1) (var_val 0) 4 ⇒
        inst2 (relC B ρ) (Thunk (App (Force (var_val 3)) (var_val 1)))
                         (Thunk (App (Force (var_val 2)) (var_val 0))) 4
  | TAll B =>
      (* ∀Y Z. ∀R : Rel_v[Y, Z]. C[B]ρ[X ↦ (Y, Z, R)](force x [Y], force y [Z]) *)
      ∀ₜᵥ, ∀ₜᵥ, ∀ᵣᵥ[var_vty 1, var_vty 0],
        inst2 (relC B (extV ρ)) (Thunk (TApp (Force (var_val 1)) (var_vty 1)))
                                (Thunk (TApp (Force (var_val 0)) (var_vty 0))) 2
  | TCAll B =>
      (* ∀Y̲ Z̲. ∀R̲ : Rel_c[Y̲, Z̲]. C[B]ρ[X̲ ↦ (Y̲, Z̲, R̲)](force x [Y̲], force y [Z̲]) *)
      ∀ₜᶜ, ∀ₜᶜ, ∀ᵣᶜ[var_cty 1, var_cty 0],
        inst2 (relC B (extC ρ)) (Thunk (CApp (Force (var_val 1)) (var_cty 1)))
                                (Thunk (CApp (Force (var_val 0)) (var_cty 0))) 2
  end.

(* ---------- Derivations ---------- *)

Reserved Notation "Γ ; Θ ∣ Φ ⊢ₗ φ"
  (at level 70, Θ at next level, Φ at next level, φ at level 98).

(* Γ and Θ are indices: the quantifier rules will extend and shift them *)
Inductive deriv : list vty -> rctx -> list prop -> prop -> Prop :=
| D_Hyp Γ Θ Φ φ :
    In φ Φ ->
    Γ; Θ ∣ Φ ⊢ₗ φ
| D_FalseE Γ Θ Φ φ :
    Γ; Θ ∣ Φ ⊢ₗ ⊥ ->
    Γ; Θ ∣ Φ ⊢ₗ φ
| D_AndI Γ Θ Φ φ ψ :
    Γ; Θ ∣ Φ ⊢ₗ φ -> Γ; Θ ∣ Φ ⊢ₗ ψ ->
    Γ; Θ ∣ Φ ⊢ₗ φ ∧ ψ
| D_AndE1 Γ Θ Φ φ ψ :
    Γ; Θ ∣ Φ ⊢ₗ φ ∧ ψ ->
    Γ; Θ ∣ Φ ⊢ₗ φ
| D_AndE2 Γ Θ Φ φ ψ :
    Γ; Θ ∣ Φ ⊢ₗ φ ∧ ψ ->
    Γ; Θ ∣ Φ ⊢ₗ ψ
| D_OrI1 Γ Θ Φ φ ψ :
    Γ; Θ ∣ Φ ⊢ₗ φ ->
    Γ; Θ ∣ Φ ⊢ₗ φ ∨ ψ
| D_OrI2 Γ Θ Φ φ ψ :
    Γ; Θ ∣ Φ ⊢ₗ ψ ->
    Γ; Θ ∣ Φ ⊢ₗ φ ∨ ψ
| D_OrE Γ Θ Φ φ ψ χ :
    Γ; Θ ∣ Φ ⊢ₗ φ ∨ ψ ->
    Γ; Θ ∣ φ :: Φ ⊢ₗ χ ->
    Γ; Θ ∣ ψ :: Φ ⊢ₗ χ ->
    Γ; Θ ∣ Φ ⊢ₗ χ
| D_ImpI Γ Θ Φ φ ψ :
    Γ; Θ ∣ φ :: Φ ⊢ₗ ψ ->
    Γ; Θ ∣ Φ ⊢ₗ φ ⇒ ψ
| D_ImpE Γ Θ Φ φ ψ :
    Γ; Θ ∣ Φ ⊢ₗ φ ⇒ ψ ->
    Γ; Θ ∣ Φ ⊢ₗ φ ->
    Γ; Θ ∣ Φ ⊢ₗ ψ
(* quantifiers over terms *)
| D_AllVI Γ Θ Φ A φ :
    A :: Γ; Θ ∣ map lift_val Φ ⊢ₗ φ ->
    Γ; Θ ∣ Φ ⊢ₗ ∀ᵥ A, φ
| D_AllVE Γ Θ Φ A φ V :
    Γ; Θ ∣ Φ ⊢ₗ ∀ᵥ A, φ ->
    Γ ⊢ᵛ V : A ->
    Γ; Θ ∣ Φ ⊢ₗ instP_val φ V
| D_ExVI Γ Θ Φ A φ V :
    Γ ⊢ᵛ V : A ->
    Γ; Θ ∣ Φ ⊢ₗ instP_val φ V ->
    Γ; Θ ∣ Φ ⊢ₗ ∃ᵥ A, φ
| D_ExVE Γ Θ Φ A φ ψ :
    Γ; Θ ∣ Φ ⊢ₗ ∃ᵥ A, φ ->
    A :: Γ; Θ ∣ φ :: map lift_val Φ ⊢ₗ lift_val ψ ->
    Γ; Θ ∣ Φ ⊢ₗ ψ
(* quantifiers over value types *)
| D_AllTI Γ Θ Φ φ :
    shiftV Γ; rctx_shiftV Θ ∣ map lift_vty Φ ⊢ₗ φ ->
    Γ; Θ ∣ Φ ⊢ₗ ∀ₜᵥ, φ
| D_AllTE Γ Θ Φ φ A :
    Γ; Θ ∣ Φ ⊢ₗ ∀ₜᵥ, φ ->
    Γ; Θ ∣ Φ ⊢ₗ instP_vty φ A
| D_ExTI Γ Θ Φ φ A :
    Γ; Θ ∣ Φ ⊢ₗ instP_vty φ A ->
    Γ; Θ ∣ Φ ⊢ₗ ∃ₜᵥ, φ
| D_ExTE Γ Θ Φ φ ψ :
    Γ; Θ ∣ Φ ⊢ₗ ∃ₜᵥ, φ ->
    shiftV Γ; rctx_shiftV Θ ∣ φ :: map lift_vty Φ ⊢ₗ lift_vty ψ ->
    Γ; Θ ∣ Φ ⊢ₗ ψ
(* quantifiers over computation types *)
| D_AllCTI Γ Θ Φ φ :
    shiftC Γ; rctx_shiftC Θ ∣ map lift_cty Φ ⊢ₗ φ ->
    Γ; Θ ∣ Φ ⊢ₗ ∀ₜᶜ, φ
| D_AllCTE Γ Θ Φ φ B :
    Γ; Θ ∣ Φ ⊢ₗ ∀ₜᶜ, φ ->
    Γ; Θ ∣ Φ ⊢ₗ instP_cty φ B
| D_ExCTI Γ Θ Φ φ B :
    Γ; Θ ∣ Φ ⊢ₗ instP_cty φ B ->
    Γ; Θ ∣ Φ ⊢ₗ ∃ₜᶜ, φ
| D_ExCTE Γ Θ Φ φ ψ :
    Γ; Θ ∣ Φ ⊢ₗ ∃ₜᶜ, φ ->
    shiftC Γ; rctx_shiftC Θ ∣ φ :: map lift_cty Φ ⊢ₗ lift_cty ψ ->
    Γ; Θ ∣ Φ ⊢ₗ ψ
(* quantifiers over value relations *)
| D_AllRI Γ Θ Φ A A' φ :
    Γ; rctx_extV A A' Θ ∣ map lift_vrel Φ ⊢ₗ φ ->
    Γ; Θ ∣ Φ ⊢ₗ ∀ᵣᵥ[A, A'], φ
| D_AllRE Γ Θ Φ A A' φ ρ :
    Γ; Θ ∣ Φ ⊢ₗ ∀ᵣᵥ[A, A'], φ ->
    Γ; Θ ⊢ᵣ ρ : Rel_v[A, A'] ->
    Γ; Θ ∣ Φ ⊢ₗ instP_vrel φ ρ
| D_ExRI Γ Θ Φ A A' φ ρ :
    Γ; Θ ⊢ᵣ ρ : Rel_v[A, A'] ->
    Γ; Θ ∣ Φ ⊢ₗ instP_vrel φ ρ ->
    Γ; Θ ∣ Φ ⊢ₗ ∃ᵣᵥ[A, A'], φ
| D_ExRE Γ Θ Φ A A' φ ψ :
    Γ; Θ ∣ Φ ⊢ₗ ∃ᵣᵥ[A, A'], φ ->
    Γ; rctx_extV A A' Θ ∣ φ :: map lift_vrel Φ ⊢ₗ lift_vrel ψ ->
    Γ; Θ ∣ Φ ⊢ₗ ψ
(* quantifiers over computation relations: they range over relations that relate ℧ to ℧ *)
| D_AllCRI Γ Θ Φ B B' φ :
    Γ; rctx_extC B B' Θ ∣ PRelC (var_crel 0) (Err B) (Err B') :: map lift_crel Φ ⊢ₗ φ ->
    Γ; Θ ∣ Φ ⊢ₗ ∀ᵣᶜ[B, B'], φ
| D_AllCRE Γ Θ Φ B B' φ ρ :
    Γ; Θ ∣ Φ ⊢ₗ ∀ᵣᶜ[B, B'], φ ->
    Γ; Θ ⊢ᵣ ρ : Rel_c[B, B'] ->
    Γ; Θ ∣ Φ ⊢ₗ PRelC ρ (Err B) (Err B') ->
    Γ; Θ ∣ Φ ⊢ₗ instP_crel φ ρ
| D_ExCRI Γ Θ Φ B B' φ ρ :
    Γ; Θ ⊢ᵣ ρ : Rel_c[B, B'] ->
    Γ; Θ ∣ Φ ⊢ₗ PRelC ρ (Err B) (Err B') ->
    Γ; Θ ∣ Φ ⊢ₗ instP_crel φ ρ ->
    Γ; Θ ∣ Φ ⊢ₗ ∃ᵣᶜ[B, B'], φ
| D_ExCRE Γ Θ Φ B B' φ ψ :
    Γ; Θ ∣ Φ ⊢ₗ ∃ᵣᶜ[B, B'], φ ->
    Γ; rctx_extC B B' Θ ∣ φ :: PRelC (var_crel 0) (Err B) (Err B') :: map lift_crel Φ ⊢ₗ lift_crel ψ ->
    Γ; Θ ∣ Φ ⊢ₗ ψ
(* equality *)
| D_ReflV Γ Θ Φ A V :
    Γ ⊢ᵛ V : A ->
    Γ; Θ ∣ Φ ⊢ₗ V =ᵥ[A] V
| D_ReflC Γ Θ Φ B M :
    Γ ∣ None ⊢ᶜ M : B ->
    Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[B] M
| D_SubstV Γ Θ Φ A V W φ :                  (* V = W and φ[V/x] give φ[W/x] *)
    Γ; Θ ∣ Φ ⊢ₗ V =ᵥ[A] W ->
    Γ; Θ ∣ Φ ⊢ₗ instP_val φ V ->
    Γ; Θ ∣ Φ ⊢ₗ instP_val φ W
| D_ThunkCong Γ Θ Φ B M N :
    Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[B] N ->
    Γ; Θ ∣ Φ ⊢ₗ Thunk M =ᵥ[TU B] Thunk N
(* comprehension: ((x,y). φ)(V, W) is φ[V/x, W/y]; computation relations bind thunks *)
| D_CompVI Γ Θ Φ A A' φ V W :
    Γ; Θ ∣ Φ ⊢ₗ instP_val2 φ V W ->
    Γ; Θ ∣ Φ ⊢ₗ PRelV (VComp A A' φ) V W
| D_CompVE Γ Θ Φ A A' φ V W :
    Γ; Θ ∣ Φ ⊢ₗ PRelV (VComp A A' φ) V W ->
    Γ; Θ ∣ Φ ⊢ₗ instP_val2 φ V W
| D_CompCI Γ Θ Φ B B' φ M N :
    Γ; Θ ∣ Φ ⊢ₗ instP_val2 φ (Thunk M) (Thunk N) ->
    Γ; Θ ∣ Φ ⊢ₗ PRelC (CComp B B' φ) M N
| D_CompCE Γ Θ Φ B B' φ M N :
    Γ; Θ ∣ Φ ⊢ₗ PRelC (CComp B B' φ) M N ->
    Γ; Θ ∣ Φ ⊢ₗ instP_val2 φ (Thunk M) (Thunk N)
(* equational theory: β is reduction *)
| D_Step Γ Θ Φ B M M' :
    Γ ∣ None ⊢ᶜ M : B ->
    M ↦ M' ->
    Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[B] M'
(* η, with the original term on the left *)
| D_EtaU Γ Θ Φ B V :
    Γ ⊢ᵛ V : TU B ->
    Γ; Θ ∣ Φ ⊢ₗ V =ᵥ[TU B] Thunk (Force V)
| D_EtaArr Γ Θ Φ A B M :                     (* M = λx:A. M x *)
    Γ ∣ None ⊢ᶜ M : TArr A B ->
    Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[TArr A B] Lam A (App (ren_comp id id shift M) (var_val 0))
| D_EtaAll Γ Θ Φ B M :                       (* M = ΛX. M[X] *)
    Γ ∣ None ⊢ᶜ M : TAll B ->
    Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[TAll B] TLam (TApp (ren_comp shift id id M) (var_vty 0))
| D_EtaCAll Γ Θ Φ B M :                      (* M = ΛX̲. M[X̲] *)
    Γ ∣ None ⊢ᶜ M : TCAll B ->
    Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[TCAll B] CLam (CApp (ren_comp id shift id M) (var_cty 0))
(* ξ: congruence under binders *)
| D_XiLam Γ Θ Φ A B M N :
    A :: Γ; Θ ∣ map lift_val Φ ⊢ₗ M =ᶜ[B] N ->
    Γ; Θ ∣ Φ ⊢ₗ Lam A M =ᶜ[TArr A B] Lam A N
| D_XiTLam Γ Θ Φ B M N :
    shiftV Γ; rctx_shiftV Θ ∣ map lift_vty Φ ⊢ₗ M =ᶜ[B] N ->
    Γ; Θ ∣ Φ ⊢ₗ TLam M =ᶜ[TAll B] TLam N
| D_XiCLam Γ Θ Φ B M N :
    shiftC Γ; rctx_shiftC Θ ∣ map lift_cty Φ ⊢ₗ M =ᶜ[B] N ->
    Γ; Θ ∣ Φ ⊢ₗ CLam M =ᶜ[TCAll B] CLam N
(* thunks reflect computation equality *)
| D_ThunkInj Γ Θ Φ B M N :
    Γ; Θ ∣ Φ ⊢ₗ Thunk M =ᵥ[TU B] Thunk N ->
    Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[B] N
(* induction *)
| D_IndB Γ Θ Φ φ :
    Γ; Θ ∣ Φ ⊢ₗ instP_val φ VTrue ->
    Γ; Θ ∣ Φ ⊢ₗ instP_val φ VFalse ->
    Γ; Θ ∣ Φ ⊢ₗ ∀ᵥ TBool, φ
| D_IndN Γ Θ Φ φ :
    Γ; Θ ∣ Φ ⊢ₗ instP_val φ VZ ->
    TNat :: Γ; Θ ∣ φ :: map lift_val Φ ⊢ₗ instP_succ φ ->
    Γ; Θ ∣ Φ ⊢ₗ ∀ᵥ TNat, φ
(* distinctness *)
| D_TrueNeFalse Γ Θ Φ :
    Γ; Θ ∣ Φ ⊢ₗ ¬ (VTrue =ᵥ[TBool] VFalse)
| D_ZNeS Γ Θ Φ V :
    Γ; Θ ∣ Φ ⊢ₗ ¬ (VZ =ᵥ[TNat] VS V)
| D_SInj Γ Θ Φ V W :
    Γ; Θ ∣ Φ ⊢ₗ VS V =ᵥ[TNat] VS W ->
    Γ; Θ ∣ Φ ⊢ₗ V =ᵥ[TNat] W
(* identity extension: at the identity environment, the relational interpretation is equality *)
| D_IdExtV Γ Θ Φ A V W :
    Γ ⊢ᵛ V : A -> Γ ⊢ᵛ W : A ->
    Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV A eqEnv) V W ⟺ V =ᵥ[A] W
| D_IdExtC Γ Θ Φ B V W :
    Γ ⊢ᵛ V : TU B -> Γ ⊢ᵛ W : TU B ->
    Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relC B eqEnv) V W ⟺ Force V =ᶜ[B] Force W
where "Γ ; Θ ∣ Φ ⊢ₗ φ" := (deriv Γ Θ Φ φ).

(* ---------- Structural lemmas ---------- *)

Lemma weaken Γ Θ Φ Φ' φ :
  Γ; Θ ∣ Φ ⊢ₗ φ -> incl Φ Φ' -> Γ; Θ ∣ Φ' ⊢ₗ φ.
Proof.
  intros H; revert Φ'; induction H; intros Φ' Hincl.
  - apply D_Hyp; auto.
  - apply D_FalseE; auto.
  - apply D_AndI; auto.
  - eapply D_AndE1; eauto.
  - eapply D_AndE2; eauto.
  - apply D_OrI1; auto.
  - apply D_OrI2; auto.
  - eapply D_OrE; [ eauto | apply IHderiv2 | apply IHderiv3 ];
      apply incl_cons; [ left; reflexivity | | left; reflexivity | ];
      apply incl_tl; assumption.
  - apply D_ImpI. apply IHderiv. apply incl_cons; [left; reflexivity | apply incl_tl; assumption].
  - eapply D_ImpE; eauto.
  - apply D_AllVI. apply IHderiv. apply incl_map; assumption.
  - eapply D_AllVE; eauto.
  - eapply D_ExVI; eauto.
  - eapply D_ExVE; [ eauto | apply IHderiv2 ].
    apply incl_cons; [ left; reflexivity | apply incl_tl, incl_map; assumption ].
  - apply D_AllTI. apply IHderiv. apply incl_map; assumption.
  - apply D_AllTE; auto.
  - eapply D_ExTI; eauto.
  - eapply D_ExTE; [ eauto | apply IHderiv2 ].
    apply incl_cons; [ left; reflexivity | apply incl_tl, incl_map; assumption ].
  - apply D_AllCTI. apply IHderiv. apply incl_map; assumption.
  - apply D_AllCTE; auto.
  - eapply D_ExCTI; eauto.
  - eapply D_ExCTE; [ eauto | apply IHderiv2 ].
    apply incl_cons; [ left; reflexivity | apply incl_tl, incl_map; assumption ].
  - apply D_AllRI. apply IHderiv. apply incl_map; assumption.
  - eapply D_AllRE; eauto.
  - eapply D_ExRI; eauto.
  - eapply D_ExRE; [ eauto | apply IHderiv2 ].
    apply incl_cons; [ left; reflexivity | apply incl_tl, incl_map; assumption ].
  - apply D_AllCRI. apply IHderiv.
    apply incl_cons; [ left; reflexivity | apply incl_tl, incl_map; assumption ].
  - eapply D_AllCRE; eauto.
  - eapply D_ExCRI; eauto.
  - eapply D_ExCRE; [ eauto | apply IHderiv2 ].
    apply incl_cons; [ left; reflexivity | ].
    apply incl_cons; [ right; left; reflexivity | apply incl_tl, incl_tl, incl_map; assumption ].
  - apply D_ReflV; auto.
  - apply D_ReflC; auto.
  - eapply D_SubstV; eauto.
  - apply D_ThunkCong; auto.
  - apply D_CompVI; auto.
  - eapply D_CompVE; eauto.
  - apply D_CompCI; auto.
  - eapply D_CompCE; eauto.
  - eapply D_Step; eauto.
  - apply D_EtaU; auto.
  - apply D_EtaArr; auto.
  - apply D_EtaAll; auto.
  - apply D_EtaCAll; auto.
  - apply D_XiLam. apply IHderiv. apply incl_map; assumption.
  - apply D_XiTLam. apply IHderiv. apply incl_map; assumption.
  - apply D_XiCLam. apply IHderiv. apply incl_map; assumption.
  - apply D_ThunkInj; auto.
  - apply D_IndB; auto.
  - apply D_IndN; [ auto | apply IHderiv2 ].
    apply incl_cons; [ left; reflexivity | apply incl_tl, incl_map; assumption ].
  - apply D_TrueNeFalse.
  - apply D_ZNeS.
  - apply D_SInj; auto.
  - apply D_IdExtV; auto.
  - apply D_IdExtC; auto.
Qed.

Lemma cut Γ Θ Φ φ ψ :
  Γ; Θ ∣ Φ ⊢ₗ φ -> Γ; Θ ∣ φ :: Φ ⊢ₗ ψ -> Γ; Θ ∣ Φ ⊢ₗ ψ.
Proof. intros H1 H2. eapply D_ImpE; [ apply D_ImpI; exact H2 | exact H1 ]. Qed.

(* ---------- Rules for the derived connectives ---------- *)

Lemma D_TrueI Γ Θ Φ : Γ; Θ ∣ Φ ⊢ₗ ⊤.
Proof. apply D_ImpI, D_Hyp; left; reflexivity. Qed.

Lemma D_NotI Γ Θ Φ φ : Γ; Θ ∣ φ :: Φ ⊢ₗ ⊥ -> Γ; Θ ∣ Φ ⊢ₗ ¬ φ.
Proof. apply D_ImpI. Qed.

Lemma D_NotE Γ Θ Φ φ : Γ; Θ ∣ Φ ⊢ₗ ¬ φ -> Γ; Θ ∣ Φ ⊢ₗ φ -> Γ; Θ ∣ Φ ⊢ₗ ⊥.
Proof. apply D_ImpE. Qed.

Lemma D_IffI Γ Θ Φ φ ψ :
  Γ; Θ ∣ φ :: Φ ⊢ₗ ψ -> Γ; Θ ∣ ψ :: Φ ⊢ₗ φ -> Γ; Θ ∣ Φ ⊢ₗ φ ⟺ ψ.
Proof. intros H1 H2. apply D_AndI; apply D_ImpI; assumption. Qed.

(* ---------- Sanity examples ---------- *)

Example and_comm Γ Θ φ ψ :
  Γ; Θ ∣ [φ ∧ ψ] ⊢ₗ ψ ∧ φ.
Proof.
  apply D_AndI.
  - eapply D_AndE2, D_Hyp; left; reflexivity.
  - eapply D_AndE1, D_Hyp; left; reflexivity.
Qed.

Example curry Γ Θ φ ψ χ :
  Γ; Θ ∣ [] ⊢ₗ (φ ∧ ψ ⇒ χ) ⟺ (φ ⇒ ψ ⇒ χ).
Proof.
  apply D_IffI.
  - apply D_ImpI, D_ImpI. eapply D_ImpE.
    + apply D_Hyp; right; right; left; reflexivity.
    + apply D_AndI; apply D_Hyp; [right; left | left]; reflexivity.
  - apply D_ImpI. eapply D_ImpE; [eapply D_ImpE|].
    + apply D_Hyp; right; left; reflexivity.
    + eapply D_AndE1, D_Hyp; left; reflexivity.
    + eapply D_AndE2, D_Hyp; left; reflexivity.
Qed.

(* ---------- Term quantifier examples ---------- *)

(* a hypothesis that does not mention x holds for all x *)
Example all_vacuous Γ Θ A ψ :
  Γ; Θ ∣ [ψ] ⊢ₗ ∀ᵥ A, lift_val ψ.
Proof. apply D_AllVI, D_Hyp; left; reflexivity. Qed.

(* ... and back, given an inhabitant of A *)
Example all_elim_vacuous Γ Θ A ψ V :
  Γ ⊢ᵛ V : A ->
  Γ; Θ ∣ [∀ᵥ A, lift_val ψ] ⊢ₗ ψ.
Proof.
  intros HV.
  assert (H : Γ; Θ ∣ [∀ᵥ A, lift_val ψ] ⊢ₗ instP_val (lift_val ψ) V)
    by (eapply D_AllVE; [ apply D_Hyp; left; reflexivity | exact HV ]).
  rewrite inst_lift_val in H. exact H.
Qed.

(* an existential over x of something not mentioning x needs no witness to use *)
Example ex_vacuous Γ Θ A ψ :
  Γ; Θ ∣ [∃ᵥ A, lift_val ψ] ⊢ₗ ψ.
Proof.
  eapply D_ExVE; [ apply D_Hyp; left; reflexivity | ].
  apply D_Hyp; left; reflexivity.
Qed.

(* ∀ gives ∃ when A is inhabited *)
Example all_ex Γ Θ A φ V :
  Γ ⊢ᵛ V : A ->
  Γ; Θ ∣ [∀ᵥ A, φ] ⊢ₗ ∃ᵥ A, φ.
Proof.
  intros HV. eapply D_ExVI; [ exact HV | ].
  eapply D_AllVE; [ apply D_Hyp; left; reflexivity | exact HV ].
Qed.

(* ---------- Type quantifier examples ---------- *)

(* a hypothesis that does not mention X holds for all X *)
Example allT_vacuous Γ Θ ψ :
  Γ; Θ ∣ [ψ] ⊢ₗ ∀ₜᵥ, lift_vty ψ.
Proof. apply D_AllTI, D_Hyp; left; reflexivity. Qed.

(* ... and back: types need no inhabitant, any type will do *)
Example allT_elim_vacuous Γ Θ ψ :
  Γ; Θ ∣ [∀ₜᵥ, lift_vty ψ] ⊢ₗ ψ.
Proof.
  assert (H : Γ; Θ ∣ [∀ₜᵥ, lift_vty ψ] ⊢ₗ instP_vty (lift_vty ψ) TBool)
    by (apply D_AllTE, D_Hyp; left; reflexivity).
  rewrite inst_lift_vty in H. exact H.
Qed.

Example exT_vacuous Γ Θ ψ :
  Γ; Θ ∣ [∃ₜᵥ, lift_vty ψ] ⊢ₗ ψ.
Proof.
  eapply D_ExTE; [ apply D_Hyp; left; reflexivity | ].
  apply D_Hyp; left; reflexivity.
Qed.

Example allCT_elim_vacuous Γ Θ ψ :
  Γ; Θ ∣ [∀ₜᶜ, lift_cty ψ] ⊢ₗ ψ.
Proof.
  assert (H : Γ; Θ ∣ [∀ₜᶜ, lift_cty ψ] ⊢ₗ instP_cty (lift_cty ψ) TObs)
    by (apply D_AllCTE, D_Hyp; left; reflexivity).
  rewrite inst_lift_cty in H. exact H.
Qed.


(* ---------- Relation quantifier examples ---------- *)

(* instantiate a value-relation quantifier with the equality relation *)
Example allR_eq Γ Θ A φ :
  Γ; Θ ∣ [∀ᵣᵥ[A, A], φ] ⊢ₗ instP_vrel φ (eqV A).
Proof. eapply D_AllRE; [ apply D_Hyp; left; reflexivity | apply eqV_wf ]. Qed.

Example allR_elim_vacuous Γ Θ A ψ :
  Γ; Θ ∣ [∀ᵣᵥ[A, A], lift_vrel ψ] ⊢ₗ ψ.
Proof.
  assert (H : Γ; Θ ∣ [∀ᵣᵥ[A, A], lift_vrel ψ] ⊢ₗ instP_vrel (lift_vrel ψ) (eqV A))
    by apply allR_eq.
  rewrite inst_lift_vrel in H. exact H.
Qed.

(* every computation relation in range relates ℧ to ℧ *)
Example allCR_points Γ Θ B :
  Γ; Θ ∣ [] ⊢ₗ ∀ᵣᶜ[B, B], PRelC (var_crel 0) (Err B) (Err B).
Proof. apply D_AllCRI, D_Hyp; left; reflexivity. Qed.

(* ---------- Equality: derived rules ---------- *)

(* x =ᵥ[A] V and V =ᵥ[A] x, with V outside the binder for x *)
Definition eq_to (A : vty) (V : val) : prop := var_val 0 =ᵥ[A] ren_val id id shift V.
Definition eq_from (A : vty) (V : val) : prop := ren_val id id shift V =ᵥ[A] var_val 0.

Lemma inst_eq_to A V W : instP_val (eq_to A V) W = (W =ᵥ[A] V).
Proof. unfold instP_val, eq_to. cbn. asimpl. unfold core.funcomp. now asimpl. Qed.
Lemma inst_eq_from A V W : instP_val (eq_from A V) W = (V =ᵥ[A] W).
Proof. unfold instP_val, eq_from. cbn. asimpl. unfold core.funcomp. now asimpl. Qed.

Lemma symV Γ Θ Φ A V W :
  Γ ⊢ᵛ V : A ->
  Γ; Θ ∣ Φ ⊢ₗ V =ᵥ[A] W ->
  Γ; Θ ∣ Φ ⊢ₗ W =ᵥ[A] V.
Proof.
  intros HV H.
  assert (H0 : Γ; Θ ∣ Φ ⊢ₗ instP_val (eq_to A V) V) by (rewrite inst_eq_to; apply D_ReflV, HV).
  pose proof (D_SubstV _ _ _ _ _ _ _ H H0) as H1. rewrite inst_eq_to in H1. exact H1.
Qed.

Lemma transV Γ Θ Φ A U V W :
  Γ; Θ ∣ Φ ⊢ₗ U =ᵥ[A] V ->
  Γ; Θ ∣ Φ ⊢ₗ V =ᵥ[A] W ->
  Γ; Θ ∣ Φ ⊢ₗ U =ᵥ[A] W.
Proof.
  intros H1 H2.
  assert (H0 : Γ; Θ ∣ Φ ⊢ₗ instP_val (eq_from A U) V) by (rewrite inst_eq_from; exact H1).
  pose proof (D_SubstV _ _ _ _ _ _ _ H2 H0) as H3. rewrite inst_eq_from in H3. exact H3.
Qed.

(* force V =ᶜ[B] force x, with V outside the binder for x *)
Definition force_eq (B : cty) (V : val) : prop :=
  Force (ren_val id id shift V) =ᶜ[B] Force (var_val 0).

Lemma inst_force_eq B V W : instP_val (force_eq B V) W = (Force V =ᶜ[B] Force W).
Proof. unfold instP_val, force_eq. cbn. asimpl. unfold core.funcomp. now asimpl. Qed.

Lemma forceCong Γ Θ Φ B V W :
  Γ ⊢ᵛ V : TU B ->
  Γ; Θ ∣ Φ ⊢ₗ V =ᵥ[TU B] W ->
  Γ; Θ ∣ Φ ⊢ₗ Force V =ᶜ[B] Force W.
Proof.
  intros HV H.
  assert (H0 : Γ; Θ ∣ Φ ⊢ₗ instP_val (force_eq B V) V)
    by (rewrite inst_force_eq; apply D_ReflC; constructor; exact HV).
  pose proof (D_SubstV _ _ _ _ _ _ _ H H0) as H1. rewrite inst_force_eq in H1. exact H1.
Qed.

(* ---------- Comprehension: the equality relations ---------- *)

Lemma inst_eqV A V W : instP_val2 (var_val 1 =ᵥ[A] var_val 0) V W = (V =ᵥ[A] W).
Proof. unfold instP_val2. cbn. asimpl. reflexivity. Qed.

(* (eqV A)(V, W) iff V =ᵥ[A] W *)
Lemma eqV_intro Γ Θ Φ A V W :
  Γ; Θ ∣ Φ ⊢ₗ V =ᵥ[A] W -> Γ; Θ ∣ Φ ⊢ₗ PRelV (eqV A) V W.
Proof. intros H. apply D_CompVI. rewrite inst_eqV. exact H. Qed.

Lemma eqV_elim Γ Θ Φ A V W :
  Γ; Θ ∣ Φ ⊢ₗ PRelV (eqV A) V W -> Γ; Θ ∣ Φ ⊢ₗ V =ᵥ[A] W.
Proof. intros H. apply D_CompVE in H. rewrite inst_eqV in H. exact H. Qed.


Example eqC_wf Γ Θ B : Γ; Θ ⊢ᵣ eqC B : Rel_c[B, B].
Proof. repeat econstructor. Qed.

(* ---------- Equational theory: derived rules ---------- *)

Lemma betaForce Γ Θ Φ B M :
  Γ ∣ None ⊢ᶜ M : B -> Γ; Θ ∣ Φ ⊢ₗ Force (Thunk M) =ᶜ[B] M.
Proof.
  intros HM. eapply D_Step; [ apply T_Force, T_Thunk, HM | apply S_Base; constructor ].
Qed.

Lemma symC Γ Θ Φ B M N :
  Γ ∣ None ⊢ᶜ M : B ->
  Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[B] N -> Γ; Θ ∣ Φ ⊢ₗ N =ᶜ[B] M.
Proof. intros HM H. apply D_ThunkInj. apply symV; [ apply T_Thunk, HM | apply D_ThunkCong, H ]. Qed.

Lemma transC Γ Θ Φ B M N P :
  Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[B] N -> Γ; Θ ∣ Φ ⊢ₗ N =ᶜ[B] P -> Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[B] P.
Proof. intros H1 H2. apply D_ThunkInj. eapply transV; apply D_ThunkCong; eassumption. Qed.

(* substitution of equal computations, at a variable of type U B̲ *)
Lemma substC Γ Θ Φ B M N φ :
  Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[B] N ->
  Γ; Θ ∣ Φ ⊢ₗ instP_val φ (Thunk M) ->
  Γ; Θ ∣ Φ ⊢ₗ instP_val φ (Thunk N).
Proof. intros H H0. eapply D_SubstV; [ apply D_ThunkCong, H | exact H0 ]. Qed.

(* (eqC B̲)(M, N) iff M =ᶜ[B̲] N *)
Lemma inst_eqC B M N :
  instP_val2 (Force (var_val 1) =ᶜ[B] Force (var_val 0)) (Thunk M) (Thunk N)
  = (Force (Thunk M) =ᶜ[B] Force (Thunk N)).
Proof. unfold instP_val2. cbn. asimpl. reflexivity. Qed.

Lemma eqC_intro Γ Θ Φ B M N :
  Γ ∣ None ⊢ᶜ M : B -> Γ ∣ None ⊢ᶜ N : B ->
  Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[B] N -> Γ; Θ ∣ Φ ⊢ₗ PRelC (eqC B) M N.
Proof.
  intros HM HN H. apply D_CompCI. rewrite inst_eqC.
  eapply transC; [ apply betaForce, HM | ].
  eapply transC; [ exact H | ].
  apply symC; [ apply T_Force, T_Thunk, HN | apply betaForce, HN ].
Qed.

Lemma eqC_elim Γ Θ Φ B M N :
  Γ ∣ None ⊢ᶜ M : B -> Γ ∣ None ⊢ᶜ N : B ->
  Γ; Θ ∣ Φ ⊢ₗ PRelC (eqC B) M N -> Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[B] N.
Proof.
  intros HM HN H. apply D_CompCE in H. rewrite inst_eqC in H.
  eapply transC; [ apply symC; [ apply T_Force, T_Thunk, HM | apply betaForce, HM ] | ].
  eapply transC; [ exact H | apply betaForce, HN ].
Qed.

(* application congruence:  M = N gives M V = N V *)
Definition app_eq (B : cty) (M : comp) (V : val) : prop :=
  App (ren_comp id id shift M) (ren_val id id shift V) =ᶜ[B]
  App (Force (var_val 0)) (ren_val id id shift V).

Lemma inst_app_eq B M V W : instP_val (app_eq B M V) W = (App M V =ᶜ[B] App (Force W) V).
Proof. unfold instP_val, app_eq. cbn. asimpl. unfold core.funcomp. now asimpl. Qed.

Lemma appCong Γ Θ Φ A B M N V :
  Γ ∣ None ⊢ᶜ M : TArr A B -> Γ ∣ None ⊢ᶜ N : TArr A B -> Γ ⊢ᵛ V : A ->
  Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[TArr A B] N ->
  Γ; Θ ∣ Φ ⊢ₗ App M V =ᶜ[B] App N V.
Proof.
  intros HM HN HV H.
  assert (HsM : Γ; Θ ∣ Φ ⊢ₗ App (Force (Thunk M)) V =ᶜ[B] App M V)
    by (eapply D_Step; [ eapply T_App; [ apply T_Force, T_Thunk, HM | exact HV ]
                       | apply S_App, S_Base; constructor ]).
  assert (HsN : Γ; Θ ∣ Φ ⊢ₗ App (Force (Thunk N)) V =ᶜ[B] App N V)
    by (eapply D_Step; [ eapply T_App; [ apply T_Force, T_Thunk, HN | exact HV ]
                       | apply S_App, S_Base; constructor ]).
  assert (H0 : Γ; Θ ∣ Φ ⊢ₗ instP_val (app_eq B M V) (Thunk M)).
  { rewrite inst_app_eq. apply symC; [ eapply T_App; [ apply T_Force, T_Thunk, HM | exact HV ] | exact HsM ]. }
  pose proof (substC _ _ _ _ _ _ _ H H0) as H1. rewrite inst_app_eq in H1.
  eapply transC; [ exact H1 | exact HsN ].
Qed.

(* extensionality: equal on a fresh argument gives equal *)
Lemma funextArr Γ Θ Φ A B M N :
  Γ ∣ None ⊢ᶜ M : TArr A B -> Γ ∣ None ⊢ᶜ N : TArr A B ->
  A :: Γ; Θ ∣ map lift_val Φ ⊢ₗ
    App (ren_comp id id shift M) (var_val 0) =ᶜ[B] App (ren_comp id id shift N) (var_val 0) ->
  Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[TArr A B] N.
Proof.
  intros HM HN H.
  eapply transC; [ apply D_EtaArr, HM | ].
  eapply transC; [ apply D_XiLam, H | ].
  apply symC; [ exact HN | apply D_EtaArr, HN ].
Qed.

Lemma funextAll Γ Θ Φ B M N :
  Γ ∣ None ⊢ᶜ M : TAll B -> Γ ∣ None ⊢ᶜ N : TAll B ->
  shiftV Γ; rctx_shiftV Θ ∣ map lift_vty Φ ⊢ₗ
    TApp (ren_comp shift id id M) (var_vty 0) =ᶜ[B] TApp (ren_comp shift id id N) (var_vty 0) ->
  Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[TAll B] N.
Proof.
  intros HM HN H.
  eapply transC; [ apply D_EtaAll, HM | ].
  eapply transC; [ apply D_XiTLam, H | ].
  apply symC; [ exact HN | apply D_EtaAll, HN ].
Qed.

Lemma funextCAll Γ Θ Φ B M N :
  Γ ∣ None ⊢ᶜ M : TCAll B -> Γ ∣ None ⊢ᶜ N : TCAll B ->
  shiftC Γ; rctx_shiftC Θ ∣ map lift_cty Φ ⊢ₗ
    CApp (ren_comp id shift id M) (var_cty 0) =ᶜ[B] CApp (ren_comp id shift id N) (var_cty 0) ->
  Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[TCAll B] N.
Proof.
  intros HM HN H.
  eapply transC; [ apply D_EtaCAll, HM | ].
  eapply transC; [ apply D_XiCLam, H | ].
  apply symC; [ exact HN | apply D_EtaCAll, HN ].
Qed.

(* ---------- Induction examples ---------- *)

(* every boolean is true or false *)
Example bool_cases Γ Θ Φ :
  Γ; Θ ∣ Φ ⊢ₗ ∀ᵥ TBool, (var_val 0 =ᵥ[TBool] VTrue) ∨ (var_val 0 =ᵥ[TBool] VFalse).
Proof.
  apply D_IndB; cbn.
  - apply D_OrI1, D_ReflV; constructor.
  - apply D_OrI2, D_ReflV; constructor.
Qed.

(* every natural is z or a successor *)
Example nat_cases Γ Θ Φ :
  Γ; Θ ∣ Φ ⊢ₗ ∀ᵥ TNat, (var_val 0 =ᵥ[TNat] VZ) ∨ (∃ᵥ TNat, var_val 1 =ᵥ[TNat] VS (var_val 0)).
Proof.
  apply D_IndN; cbn.
  - apply D_OrI1, D_ReflV; constructor.
  - apply D_OrI2. eapply D_ExVI with (V := var_val 0); [ constructor; reflexivity | ]. cbn.
    apply D_ReflV. constructor. constructor. reflexivity.
Qed.

(* s x ≠ x *)
Example succ_ne_self Γ Θ Φ :
  Γ; Θ ∣ Φ ⊢ₗ ∀ᵥ TNat, ¬ (VS (var_val 0) =ᵥ[TNat] var_val 0).
Proof.
  apply D_IndN; cbn.
  - (* ¬ (s z = z) *)
    apply D_ImpI. eapply D_ImpE; [ apply (D_ZNeS _ _ _ VZ) | ].
    apply symV; [ repeat constructor | apply D_Hyp; left; reflexivity ].
  - (* from ¬ (s x = x), get ¬ (s (s x) = s x) *)
    apply D_ImpI. eapply D_ImpE; [ apply D_Hyp; right; left; reflexivity | ].
    apply D_SInj, D_Hyp; left; reflexivity.
Qed.

(* ---------- Relational interpretation and identity extension: consequences ---------- *)

(* ---------- Checks at the identity environment ---------- *)

Example relV_bool : relV TBool eqEnv = (var_val 1 =ᵥ[TBool] var_val 0).
Proof. reflexivity. Qed.

Example relC_obs : relC TObs eqEnv = (Force (var_val 1) =ᶜ[TObs] Force (var_val 0)).
Proof. reflexivity. Qed.

(* at B, identity extension is provable outright: the interpretation already is equality *)
Example idext_bool Γ Θ Φ V W :
  Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV TBool eqEnv) V W ⟺ V =ᵥ[TBool] W.
Proof. apply D_IffI; apply D_Hyp; left; reflexivity. Qed.

(* ---------- Abstraction: every term is related to itself ---------- *)

Lemma abs_val Γ Θ Φ A V :
  Γ ⊢ᵛ V : A ->
  Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV A eqEnv) V V.
Proof.
  intros HV. eapply D_ImpE; [ eapply D_AndE2, D_IdExtV; exact HV | apply D_ReflV, HV ].
Qed.

Lemma abs_comp Γ Θ Φ B M :
  Γ ∣ None ⊢ᶜ M : B ->
  Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relC B eqEnv) (Thunk M) (Thunk M).
Proof.
  intros HM. eapply D_ImpE; [ eapply D_AndE2, D_IdExtC; apply T_Thunk, HM | ].
  apply D_ReflC, T_Force, T_Thunk, HM.
Qed.

(* ---------- Unfolding the relational interpretation ---------- *)

(* V[τ]ρ(V, W) for each type former τ: what the body becomes once x, y are V, W.
   Inner bodies stay as inst2 (relV _ _) a b k: the component relation at a, b,
   with its outer term variables shifted past the k binders in between. *)

(* V shifted past the binders a clause introduces *)
Definition lift2 (V : val) : val := ren_val id id shift (ren_val id id shift V).
Definition lift4 (V : val) : val := lift2 (lift2 V).
Definition liftT2 (V : val) : val := ren_val id id id (ren_val shift id id (ren_val shift id id V)).
Definition liftC2 (V : val) : val := ren_val id id id (ren_val id shift id (ren_val id shift id V)).

Ltac unf_tac :=
  unfold instP_val2; (simpl relV || simpl relC); unfold inst2; cbn [subst_prop];
  rewrite ?substSubst_prop;
  repeat first [ reflexivity
               | apply ext_prop; intros [|[|?]]; reflexivity
               | apply idSubst_vty; intros; reflexivity
               | f_equal ].

Lemma unf_var ρ X V W :
  instP_val2 (relV (var_vty X) ρ) V W = PRelV (relv ρ X) V W.
Proof.
  unfold instP_val2. simpl relV. cbn [subst_prop]. f_equal.
  rewrite renSubst_vrel. apply idSubst_vrel; intros; reflexivity.
Qed.

Lemma unf_zero ρ V W : instP_val2 (relV TZero ρ) V W = (V =ᵥ[TZero] W).
Proof. reflexivity. Qed.
Lemma unf_bool ρ V W : instP_val2 (relV TBool ρ) V W = (V =ᵥ[TBool] W).
Proof. reflexivity. Qed.
Lemma unf_nat ρ V W : instP_val2 (relV TNat ρ) V W = (V =ᵥ[TNat] W).
Proof. reflexivity. Qed.

Lemma unf_U ρ B V W : instP_val2 (relV (TU B) ρ) V W = instP_val2 (relC B ρ) V W.
Proof. reflexivity. Qed.

Lemma unf_prod ρ A1 A2 V W :
  instP_val2 (relV (TProd A1 A2) ρ) V W =
  (∃ᵥ tLv ρ A1, ∃ᵥ tLv ρ A2, ∃ᵥ tRv ρ A1, ∃ᵥ tRv ρ A2,
     (lift4 V =ᵥ[TProd (tLv ρ A1) (tLv ρ A2)] Pair (var_val 3) (var_val 2)) ∧
     (lift4 W =ᵥ[TProd (tRv ρ A1) (tRv ρ A2)] Pair (var_val 1) (var_val 0)) ∧
     inst2 (relV A1 ρ) (var_val 3) (var_val 1) 4 ∧
     inst2 (relV A2 ρ) (var_val 2) (var_val 0) 4).
Proof. unf_tac. Qed.

Lemma unf_cvar ρ X V W :
  instP_val2 (relC (var_cty X) ρ) V W = PRelC (relc ρ X) (Force V) (Force W).
Proof.
  unfold instP_val2. simpl relC. cbn [subst_prop]. f_equal.
  rewrite renSubst_crel. apply idSubst_crel; intros; reflexivity.
Qed.

Lemma unf_obs ρ V W : instP_val2 (relC TObs ρ) V W = (Force V =ᶜ[TObs] Force W).
Proof. reflexivity. Qed.

Lemma unf_arr ρ A B V W :
  instP_val2 (relC (TArr A B) ρ) V W =
  (∀ᵥ tLv ρ A, ∀ᵥ tRv ρ A,
     inst2 (relV A ρ) (var_val 1) (var_val 0) 2 ⇒
     inst2 (relC B ρ) (Thunk (App (Force (lift2 V)) (var_val 1)))
                      (Thunk (App (Force (lift2 W)) (var_val 0))) 2).
Proof. unf_tac. Qed.

Lemma unf_all ρ B V W :
  instP_val2 (relC (TAll B) ρ) V W =
  (∀ₜᵥ, ∀ₜᵥ, ∀ᵣᵥ[var_vty 1, var_vty 0],
     inst2 (relC B (extV ρ)) (Thunk (TApp (Force (liftT2 V)) (var_vty 1)))
                             (Thunk (TApp (Force (liftT2 W)) (var_vty 0))) 0).
Proof. unf_tac. Qed.

Lemma unf_call ρ B V W :
  instP_val2 (relC (TCAll B) ρ) V W =
  (∀ₜᶜ, ∀ₜᶜ, ∀ᵣᶜ[var_cty 1, var_cty 0],
     inst2 (relC B (extC ρ)) (Thunk (CApp (Force (liftC2 V)) (var_cty 1)))
                             (Thunk (CApp (Force (liftC2 W)) (var_cty 0))) 0).
Proof. unf_tac. Qed.

(* ---------- Rewriting inside computation relations ---------- *)

(* A computation relation is applied to forced thunks, R̲(force (thunk M), force (thunk N)),
   which is how unf_cvar presents it. An equation M = M' rewrites under it through the thunk. *)

(* R̲(force x, N) and R̲(M, force x), with r, M, N outside the binder for x *)
Definition crel_atL (r : crel) (N : comp) : prop :=
  PRelC (ren_crel id id shift id id r) (Force (var_val 0)) (ren_comp id id shift N).
Definition crel_atR (r : crel) (M : comp) : prop :=
  PRelC (ren_crel id id shift id id r) (ren_comp id id shift M) (Force (var_val 0)).

Lemma inst_crel_atL r N V : instP_val (crel_atL r N) V = PRelC r (Force V) N.
Proof.
  unfold instP_val, crel_atL. cbn [subst_prop subst_comp]. f_equal.
  - rewrite renSubst_crel. apply idSubst_crel; intros; reflexivity.
  - rewrite renSubst_comp. apply idSubst_comp; intros; reflexivity.
Qed.

Lemma inst_crel_atR r M V : instP_val (crel_atR r M) V = PRelC r M (Force V).
Proof.
  unfold instP_val, crel_atR. cbn [subst_prop subst_comp]. f_equal.
  - rewrite renSubst_crel. apply idSubst_crel; intros; reflexivity.
  - rewrite renSubst_comp. apply idSubst_comp; intros; reflexivity.
Qed.

Lemma crelRespL Γ Θ Φ B r M M' N :
  Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[B] M' ->
  Γ; Θ ∣ Φ ⊢ₗ PRelC r (Force (Thunk M)) N ->
  Γ; Θ ∣ Φ ⊢ₗ PRelC r (Force (Thunk M')) N.
Proof.
  intros Heq H.
  assert (H0 : Γ; Θ ∣ Φ ⊢ₗ instP_val (crel_atL r N) (Thunk M)) by (rewrite inst_crel_atL; exact H).
  pose proof (D_SubstV _ _ _ _ _ _ _ (D_ThunkCong _ _ _ _ _ _ Heq) H0) as H1.
  rewrite inst_crel_atL in H1. exact H1.
Qed.

Lemma crelRespR Γ Θ Φ B r M N N' :
  Γ; Θ ∣ Φ ⊢ₗ N =ᶜ[B] N' ->
  Γ; Θ ∣ Φ ⊢ₗ PRelC r M (Force (Thunk N)) ->
  Γ; Θ ∣ Φ ⊢ₗ PRelC r M (Force (Thunk N')).
Proof.
  intros Heq H.
  assert (H0 : Γ; Θ ∣ Φ ⊢ₗ instP_val (crel_atR r M) (Thunk N)) by (rewrite inst_crel_atR; exact H).
  pose proof (D_SubstV _ _ _ _ _ _ _ (D_ThunkCong _ _ _ _ _ _ Heq) H0) as H1.
  rewrite inst_crel_atR in H1. exact H1.
Qed.

(* ---------- Weakening for the relational interpretation ---------- *)

Scheme vty_mut := Induction for vty Sort Prop
  with cty_mut := Induction for cty Sort Prop.
Combined Scheme ty_mut from vty_mut, cty_mut.

(* two environments that agree pointwise *)
Definition renv_eq (ρ ρ' : renv) : Prop :=
  (forall n, tyL ρ n = tyL ρ' n) /\ (forall n, tyR ρ n = tyR ρ' n) /\
  (forall n, ctyL ρ n = ctyL ρ' n) /\ (forall n, ctyR ρ n = ctyR ρ' n) /\
  (forall n, relv ρ n = relv ρ' n) /\ (forall n, relc ρ n = relc ρ' n).

Lemma extV_eq ρ ρ' : renv_eq ρ ρ' -> renv_eq (extV ρ) (extV ρ').
Proof.
  intros (E1 & E2 & E3 & E4 & E5 & E6).
  repeat split; intros [|n]; cbn; try reflexivity;
    first [ rewrite E1 | rewrite E2 | rewrite E3 | rewrite E4 | rewrite E5 | rewrite E6 ]; reflexivity.
Qed.

Lemma extC_eq ρ ρ' : renv_eq ρ ρ' -> renv_eq (extC ρ) (extC ρ').
Proof.
  intros (E1 & E2 & E3 & E4 & E5 & E6).
  repeat split; intros [|n]; cbn; try reflexivity;
    first [ rewrite E1 | rewrite E2 | rewrite E3 | rewrite E4 | rewrite E5 | rewrite E6 ]; reflexivity.
Qed.

Lemma tLv_eq ρ ρ' A : renv_eq ρ ρ' -> tLv ρ A = tLv ρ' A.
Proof. intros (E1 & _ & E3 & _). apply ext_vty; assumption. Qed.
Lemma tRv_eq ρ ρ' A : renv_eq ρ ρ' -> tRv ρ A = tRv ρ' A.
Proof. intros (_ & E2 & _ & E4 & _). apply ext_vty; assumption. Qed.

(* pointwise-equal environments give the same interpretation *)
Lemma rel_ext :
  (forall A ρ ρ', renv_eq ρ ρ' -> relV A ρ = relV A ρ') /\
  (forall B ρ ρ', renv_eq ρ ρ' -> relC B ρ = relC B ρ').
Proof.
  apply ty_mut; intros; cbn.
  - (* X *) destruct H as (_ & _ & _ & _ & E5 & _). rewrite E5. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - (* U *) apply H, H0.
  - (* × *) rewrite (tLv_eq _ _ v H1), (tLv_eq _ _ v0 H1), (tRv_eq _ _ v H1), (tRv_eq _ _ v0 H1),
              (H _ _ H1), (H0 _ _ H1). reflexivity.
  - (* X̲ *) destruct H as (_ & _ & _ & _ & _ & E6). rewrite E6. reflexivity.
  - reflexivity.
  - (* → *) rewrite (tLv_eq _ _ v H1), (tRv_eq _ _ v H1), (H _ _ H1), (H0 _ _ H1). reflexivity.
  - (* ∀X *) rewrite (H _ _ (extV_eq _ _ H0)). reflexivity.
  - (* ∀X̲ *) rewrite (H _ _ (extC_eq _ _ H0)). reflexivity.
Qed.

(* an environment reindexed by a renaming of type variables *)
Definition renv_comp (ρ : renv) (ξv ξc : nat -> nat) : renv := REnv
  (fun n => tyL ρ (ξv n)) (fun n => tyR ρ (ξv n))
  (fun n => ctyL ρ (ξc n)) (fun n => ctyR ρ (ξc n))
  (fun n => relv ρ (ξv n)) (fun n => relc ρ (ξc n)).

Lemma tLv_tren ρ ξv ξc A : tLv ρ (ren_vty ξv ξc A) = tLv (renv_comp ρ ξv ξc) A.
Proof. unfold tLv. rewrite renSubst_vty. apply ext_vty; intros; reflexivity. Qed.
Lemma tRv_tren ρ ξv ξc A : tRv ρ (ren_vty ξv ξc A) = tRv (renv_comp ρ ξv ξc) A.
Proof. unfold tRv. rewrite renSubst_vty. apply ext_vty; intros; reflexivity. Qed.

(* renaming inside the type = reindexing the environment *)
Lemma rel_tren :
  (forall A ρ ξv ξc, relV (ren_vty ξv ξc A) ρ = relV A (renv_comp ρ ξv ξc)) /\
  (forall B ρ ξv ξc, relC (ren_cty ξv ξc B) ρ = relC B (renv_comp ρ ξv ξc)).
Proof.
  apply ty_mut; intros; cbn.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - (* U *) apply H.
  - (* × *) rewrite !tLv_tren, !tRv_tren, H, H0. reflexivity.
  - reflexivity.
  - reflexivity.
  - (* → *) rewrite tLv_tren, tRv_tren, H, H0. reflexivity.
  - (* ∀X *) rewrite H. erewrite (proj2 rel_ext c _ (extV (renv_comp ρ ξv ξc)));
      [ reflexivity | repeat split; intros [|n]; reflexivity ].
  - (* ∀X̲ *) rewrite H. erewrite (proj2 rel_ext c _ (extC (renv_comp ρ ξv ξc)));
      [ reflexivity | repeat split; intros [|n]; reflexivity ].
Qed.

(* an environment with every stored type and relation renamed *)
Definition renv_ren (ρ : renv) (ξvty ξcty ξval ξvrel ξcrel : nat -> nat) : renv := REnv
  (fun n => ren_vty ξvty ξcty (tyL ρ n)) (fun n => ren_vty ξvty ξcty (tyR ρ n))
  (fun n => ren_cty ξvty ξcty (ctyL ρ n)) (fun n => ren_cty ξvty ξcty (ctyR ρ n))
  (fun n => ren_vrel ξvty ξcty ξval ξvrel ξcrel (relv ρ n))
  (fun n => ren_crel ξvty ξcty ξval ξvrel ξcrel (relc ρ n)).

Lemma tLv_ren ρ ξvty ξcty ξval ξvrel ξcrel A :
  ren_vty ξvty ξcty (tLv ρ A) = tLv (renv_ren ρ ξvty ξcty ξval ξvrel ξcrel) A.
Proof. unfold tLv. rewrite substRen_vty. apply ext_vty; intros; reflexivity. Qed.
Lemma tRv_ren ρ ξvty ξcty ξval ξvrel ξcrel A :
  ren_vty ξvty ξcty (tRv ρ A) = tRv (renv_ren ρ ξvty ξcty ξval ξvrel ξcrel) A.
Proof. unfold tRv. rewrite substRen_vty. apply ext_vty; intros; reflexivity. Qed.

Lemma extV_ren ρ ξvty ξcty ξval ξvrel ξcrel :
  renv_eq (renv_ren (extV ρ) (up_ren (up_ren ξvty)) ξcty ξval (up_ren ξvrel) ξcrel)
          (extV (renv_ren ρ ξvty ξcty ξval ξvrel ξcrel)).
Proof.
  repeat split; intros [|n]; cbn; try reflexivity;
    first [ rewrite !renRen_vty; apply extRen_vty
          | rewrite !renRen_cty; apply extRen_cty
          | rewrite !renRen_vrel; apply extRen_vrel
          | rewrite !renRen_crel; apply extRen_crel ];
    intros; reflexivity.
Qed.

Lemma extC_ren ρ ξvty ξcty ξval ξvrel ξcrel :
  renv_eq (renv_ren (extC ρ) ξvty (up_ren (up_ren ξcty)) ξval ξvrel (up_ren ξcrel))
          (extC (renv_ren ρ ξvty ξcty ξval ξvrel ξcrel)).
Proof.
  repeat split; intros [|n]; cbn; try reflexivity;
    first [ rewrite !renRen_vty; apply extRen_vty
          | rewrite !renRen_cty; apply extRen_cty
          | rewrite !renRen_vrel; apply extRen_vrel
          | rewrite !renRen_crel; apply extRen_crel ];
    intros; reflexivity.
Qed.

(* close  ren (subst σ φ) = subst σ' (ren ζ φ)  by composing and comparing pointwise *)
Ltac ren_inst :=
  unfold inst2; rewrite substRen_prop, renSubst_prop; apply ext_prop; intros [|[|?]]; reflexivity.

(* renaming the context (keeping x, y) = renaming the environment *)
Lemma rel_ren :
  (forall A ρ ξvty ξcty ξval ξvrel ξcrel,
     ren_prop ξvty ξcty (up_ren (up_ren ξval)) ξvrel ξcrel (relV A ρ)
     = relV A (renv_ren ρ ξvty ξcty ξval ξvrel ξcrel)) /\
  (forall B ρ ξvty ξcty ξval ξvrel ξcrel,
     ren_prop ξvty ξcty (up_ren (up_ren ξval)) ξvrel ξcrel (relC B ρ)
     = relC B (renv_ren ρ ξvty ξcty ξval ξvrel ξcrel)).
Proof.
  apply ty_mut; intros; cbn.
  - (* X *) f_equal. rewrite !renRen_vrel. apply extRen_vrel; intros; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - (* U *) apply H.
  - (* × *)
    rewrite !(tLv_ren _ _ _ ξval ξvrel ξcrel), !(tRv_ren _ _ _ ξval ξvrel ξcrel),
            <- (H ρ ξvty ξcty ξval ξvrel ξcrel), <- (H0 ρ ξvty ξcty ξval ξvrel ξcrel).
    repeat f_equal; ren_inst.
  - (* X̲ *) f_equal. rewrite !renRen_crel. apply extRen_crel; intros; reflexivity.
  - reflexivity.
  - (* → *)
    rewrite (tLv_ren _ _ _ ξval ξvrel ξcrel), (tRv_ren _ _ _ ξval ξvrel ξcrel),
            <- (H ρ ξvty ξcty ξval ξvrel ξcrel), <- (H0 ρ ξvty ξcty ξval ξvrel ξcrel).
    repeat f_equal; ren_inst.
  - (* ∀X *)
    rewrite <- (proj2 rel_ext c _ _ (extV_ren ρ ξvty ξcty ξval ξvrel ξcrel)),
            <- (H (extV ρ) (up_ren (up_ren ξvty)) ξcty ξval (up_ren ξvrel) ξcrel).
    repeat f_equal; ren_inst.
  - (* ∀X̲ *)
    rewrite <- (proj2 rel_ext c _ _ (extC_ren ρ ξvty ξcty ξval ξvrel ξcrel)),
            <- (H (extC ρ) ξvty (up_ren (up_ren ξcty)) ξval ξvrel (up_ren ξcrel)).
    repeat f_equal; ren_inst.
Qed.

(* ---------- β for reduction sequences ---------- *)

(* a typed computation equals anything it reduces to; preservation types the intermediate steps *)
Lemma eq_steps Γ Θ Φ B M M' :
  Γ ∣ None ⊢ᶜ M : B -> M ↦* M' -> Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[B] M'.
Proof.
  intros HT HS; induction HS.
  - apply D_ReflC, HT.
  - eapply transC; [ eapply D_Step; eassumption | apply IHHS, (preservation _ _ _ _ _ HT H) ].
Qed.

(* ---------- ret preserves relatedness ---------- *)

(* the shift past two computation-type binders and one computation-relation binder *)
Definition liftF (φ : prop) : prop := ren_prop id sh2 id id shift φ.

(* C[F A]ρ(X, Y) in clean form *)
Definition FRel (A : vty) (ρ : renv) (X Y : val) : prop :=
  ∀ₜᶜ, ∀ₜᶜ, ∀ᵣᶜ[var_cty 1, var_cty 0],
  ∀ᵥ TU (TArr (ren_vty id sh2 (tLv ρ A)) (var_cty 1)),
  ∀ᵥ TU (TArr (ren_vty id sh2 (tRv ρ A)) (var_cty 0)),
    (∀ᵥ ren_vty id sh2 (tLv ρ A), ∀ᵥ ren_vty id sh2 (tRv ρ A),
       inst2 (liftF (relV A ρ)) (var_val 1) (var_val 0) 4 ⇒
       PRelC (var_crel 0) (Force (Thunk (App (Force (var_val 3)) (var_val 1))))
                          (Force (Thunk (App (Force (var_val 2)) (var_val 0)))))
    ⇒ PRelC (var_crel 0)
         (Force (Thunk (App (Force (Thunk (CApp (Force (lift2 (liftC2 X))) (var_cty 1)))) (var_val 1))))
         (Force (Thunk (App (Force (Thunk (CApp (Force (lift2 (liftC2 Y))) (var_cty 0)))) (var_val 0)))).

Lemma tLv_extC_shift ρ A : tLv (extC ρ) (ren_vty id shift A) = ren_vty id sh2 (tLv ρ A).
Proof. rewrite tLv_tren. unfold tLv. rewrite substRen_vty. apply ext_vty; intros; reflexivity. Qed.
Lemma tRv_extC_shift ρ A : tRv (extC ρ) (ren_vty id shift A) = ren_vty id sh2 (tRv ρ A).
Proof. rewrite tRv_tren. unfold tRv. rewrite substRen_vty. apply ext_vty; intros; reflexivity. Qed.

Lemma tLv_FK ρ A :
  tLv (extC ρ) (TU (TArr (ren_vty id shift A) (var_cty 0))) = TU (TArr (ren_vty id sh2 (tLv ρ A)) (var_cty 1)).
Proof.
  change (TU (TArr (tLv (extC ρ) (ren_vty id shift A)) (var_cty 1)) = TU (TArr (ren_vty id sh2 (tLv ρ A)) (var_cty 1))).
  rewrite tLv_extC_shift. reflexivity.
Qed.
Lemma tRv_FK ρ A :
  tRv (extC ρ) (TU (TArr (ren_vty id shift A) (var_cty 0))) = TU (TArr (ren_vty id sh2 (tRv ρ A)) (var_cty 0)).
Proof.
  change (TU (TArr (tRv (extC ρ) (ren_vty id shift A)) (var_cty 0)) = TU (TArr (ren_vty id sh2 (tRv ρ A)) (var_cty 0))).
  rewrite tRv_extC_shift. reflexivity.
Qed.

Lemma relV_extC_shift ρ A :
  relV (ren_vty id shift A) (extC ρ) = ren_prop id sh2 (up_ren (up_ren id)) id shift (relV A ρ).
Proof.
  rewrite (proj1 rel_tren), (proj1 rel_ren). apply (proj1 rel_ext).
  repeat split; intros n; reflexivity.
Qed.

Lemma unf_F A ρ X Y : instP_val2 (relC (FTy A) ρ) X Y = FRel A ρ X Y.
Proof.
  unfold FTy, FRel, liftF. rewrite unf_call.
  repeat (unfold inst2; cbn [relC relV subst_prop subst_vty subst_cty subst_vrel subst_crel subst_val subst_comp]).
  rewrite relV_extC_shift.
  rewrite ?instId'_vty, ?tLv_extC_shift, ?tRv_extC_shift.
  rewrite ?substSubst_prop, ?renSubst_prop.
  rewrite tLv_FK, tRv_FK.
  repeat first [ reflexivity
               | apply ext_prop; intros [|[|?]]; reflexivity
               | apply idSubst_vty; intros; reflexivity
               | f_equal ].
Qed.

(* V typed in Γ stays typed past two computation-type binders and two term binders *)
Lemma lift_typed Γ T T1 T2 V :
  Γ ⊢ᵛ V : T -> T1 :: T2 :: shiftC (shiftC Γ) ⊢ᵛ lift2 (liftC2 V) : ren_vty id sh2 T.
Proof.
  intros HV.
  pose proof (proj1 typed_tren _ _ _ HV id shift) as H1.
  pose proof (proj1 typed_tren _ _ _ H1 id shift) as H2.
  replace (ren_vty id sh2 T) with (ren_vty id shift (ren_vty id shift T))
    by (rewrite renRen_vty; apply extRen_vty; intros; reflexivity).
  unfold lift2, liftC2. rewrite rinstId'_val.
  apply (proj1 typed_ren) with (Γ := (T2 :: shiftC (shiftC Γ))%list) (ξ := shift);
    [ apply (proj1 typed_ren) with (Γ := shiftC (shiftC Γ)) (ξ := shift); [ exact H2 | ] | ];
    intros x B E; exact E.
Qed.

(* ret V is typed at F T *)
Lemma Ret_typed Γ T V : Γ ⊢ᵛ V : T -> Γ ⊢ᵛ Thunk (Ret T V) : TU (FTy T).
Proof.
  intros HV. unfold Ret, FTy. apply T_Thunk, T_CLam, T_Lam.
  eapply T_App; [ apply T_Force, T_Var; reflexivity | ].
  replace (ren_val id shift shift V) with (ren_val id id shift (ren_val id shift id V))
    by (rewrite renRen_val; apply extRen_val; intros; reflexivity).
  apply (proj1 typed_ren) with (Γ := shiftC Γ); [ apply (proj1 typed_tren), HV | intros x B E; exact E ].
Qed.

(* lifting ret V is ret of the lifted V *)
Lemma lift_Ret T V : lift2 (liftC2 (Thunk (Ret T V))) = Thunk (Ret (ren_vty id sh2 T) (lift2 (liftC2 V))).
Proof.
  unfold lift2, liftC2, Ret. cbn [ren_val ren_comp ren_vty ren_cty].
  rewrite !renRen_vty, !renRen_val.
  repeat match goal with
         | |- ren_vty _ _ ?t = ren_vty _ _ ?t => apply extRen_vty; intros; reflexivity
         | |- ren_val _ _ _ ?t = ren_val _ _ _ ?t => apply extRen_val; intros; reflexivity
         | |- _ => f_equal
         end.
Qed.

(* ret X [Y̲] k  ↦*  k X *)
Lemma ret_steps T X Bv n :
  App (Force (Thunk (CApp (Force (Thunk (Ret T X))) Bv))) (var_val n) ↦* App (Force (var_val n)) X.
Proof.
  eapply St_step; [ apply S_App, S_Base, B_Force | ].
  eapply St_step; [ apply S_App, S_CApp, S_Base, B_Force | ].
  eapply St_step; [ apply S_App, S_Base, B_CLam | ].
  unfold substTC. cbn [subst_comp].
  eapply St_step; [ apply S_Base, B_Lam | ].
  unfold substV. cbn [subst_comp].
  match goal with |- ?X1 ↦* ?Y1 => assert (E : X1 = Y1) end.
  { f_equal. rewrite renSubst_val, substSubst_val. apply idSubst_val; intros; reflexivity. }
  rewrite E. apply St_refl.
Qed.

(* instantiating the body of F T at B̲ *)
Lemma instC_FTy T B : instC (TArr (TU (TArr (ren_vty id shift T) (var_cty 0))) (var_cty 0)) B
                      = TArr (TU (TArr T B)) B.
Proof.
  unfold instC. cbn [subst_cty subst_vty]. rewrite renSubst_vty.
  repeat f_equal. apply idSubst_vty; intros; reflexivity.
Qed.

(* ret X [B̲] k is typed at B̲ when k : U(T → B̲) *)
Lemma ret_app_typed Γ T X B n :
  Γ ⊢ᵛ X : T -> List.nth_error Γ n = Some (TU (TArr T B)) ->
  Γ ∣ None ⊢ᶜ App (Force (Thunk (CApp (Force (Thunk (Ret T X))) B))) (var_val n) : B.
Proof.
  intros HX Hn. eapply T_App; [ | apply T_Var, Hn ].
  apply T_Force, T_Thunk. eapply T_CApp'; [ apply T_Force, Ret_typed, HX | apply instC_FTy ].
Qed.

(* instantiating a variable just shifted in, at the value level *)
Lemma subst_ren_cancel X Y : subst_val var_vty var_cty (scons Y var_val) (ren_val id id shift X) = X.
Proof. rewrite renSubst_val. apply idSubst_val; intros; reflexivity. Qed.

Lemma ret_rel Γ Θ Φ A ρ V W :
  Γ ⊢ᵛ V : tLv ρ A -> Γ ⊢ᵛ W : tRv ρ A ->
  Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV A ρ) V W ->
  Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relC (FTy A) ρ) (Thunk (Ret (tLv ρ A) V)) (Thunk (Ret (tRv ρ A) W)).
Proof.
  intros HV HW HP.
  (* carry the premise along as a hypothesis *)
  eapply D_ImpE; [ | exact HP ]. apply D_ImpI.
  (* unfold C[F A] and introduce Y̲, Z̲, R̲ (with R̲(℧,℧)), k, k', and the hypothesis Hk on k, k' *)
  rewrite unf_F. unfold FRel.
  apply D_AllCTI, D_AllCTI, D_AllCRI, D_AllVI, D_AllVI, D_ImpI.
  match goal with |- deriv ?G ?T (?h :: ?F) _ =>
    pose proof (D_Hyp G T (h :: F) h (or_introl eq_refl)) as Hk end.
  (* instantiate Hk at the lifted V and W *)
  apply (D_AllVE _ _ _ _ _ (lift2 (liftC2 V))) in Hk; [ | apply lift_typed, HV ].
  unfold instP_val in Hk. cbn [subst_prop] in Hk. rewrite instId'_vty in Hk.
  apply (D_AllVE _ _ _ _ _ (lift2 (liftC2 W))) in Hk; [ | apply lift_typed, HW ].
  unfold instP_val in Hk. cbn [subst_prop subst_crel subst_val subst_comp] in Hk.
  (* its premise is the original premise, lifted past the binders *)
  match type of Hk with deriv ?G ?T ?F (PImp ?P1 ?Q1) =>
    assert (EP : P1 = lift_val (lift_val (lift_crel (lift_cty (lift_cty (instP_val2 (relV A ρ) V W)))))) end.
  { unfold lift_val, lift_crel, lift_cty, instP_val2, inst2, liftF.
    rewrite ?substSubst_prop, ?renSubst_prop, ?substRen_prop, ?renRen_prop.
    apply ext_prop; intros [|[|?]]; cbn; try reflexivity.
    rewrite subst_ren_cancel. reflexivity. }
  rewrite EP in Hk. clear EP.
  (* discharge it from the hypotheses: the lifted premise is the third hypothesis *)
  match type of Hk with deriv ?G ?T ?F (PImp ?P1 ?Q1) =>
    assert (HP' : deriv G T F P1) by (apply D_Hyp; cbn; right; right; left; reflexivity) end.
  pose proof (D_ImpE _ _ _ _ _ Hk HP') as HQ. clear Hk HP'.
  cbn in HQ. rewrite subst_ren_cancel in HQ.
  (* reduce ret V [Y̲] k to k V and ret W [Z̲] k' to k' W, under R̲ *)
  rewrite !lift_Ret.
  eapply (crelRespL _ _ _ (var_cty 1) _ (App (Force (var_val 1)) (lift2 (liftC2 V)))).
  { apply symC; [ apply ret_app_typed; [ apply lift_typed, HV | reflexivity ] | ].
    apply eq_steps; [ apply ret_app_typed; [ apply lift_typed, HV | reflexivity ] | apply ret_steps ]. }
  eapply (crelRespR _ _ _ (var_cty 0) _ _ (App (Force (var_val 0)) (lift2 (liftC2 W)))).
  { apply symC; [ apply ret_app_typed; [ apply lift_typed, HW | reflexivity ] | ].
    apply eq_steps; [ apply ret_app_typed; [ apply lift_typed, HW | reflexivity ] | apply ret_steps ]. }
  exact HQ.
Qed.

(* ---------- Relations respect computation equality ---------- *)

(* φ with its x fixed by a variable and y := W:  instP_val (rel_atL φ W) X = φ(X, W) *)
Definition rel_atL (φ : prop) (W : val) : prop :=
  subst_prop var_vty var_cty (scons (ren_val id id shift W) (scons (var_val 0) (fun n => var_val (S n))))
             var_vrel var_crel φ.
Definition rel_atR (φ : prop) (V : val) : prop :=
  subst_prop var_vty var_cty (scons (var_val 0) (scons (ren_val id id shift V) (fun n => var_val (S n))))
             var_vrel var_crel φ.

Lemma inst_rel_atL φ W X : instP_val (rel_atL φ W) X = instP_val2 φ X W.
Proof.
  unfold instP_val, rel_atL, instP_val2. rewrite substSubst_prop.
  apply ext_prop; intros [|[|?]]; cbn; try reflexivity. apply subst_ren_cancel.
Qed.
Lemma inst_rel_atR φ V X : instP_val (rel_atR φ V) X = instP_val2 φ V X.
Proof.
  unfold instP_val, rel_atR, instP_val2. rewrite substSubst_prop.
  apply ext_prop; intros [|[|?]]; cbn; try reflexivity. apply subst_ren_cancel.
Qed.

Lemma relRespL Γ Θ Φ B φ M M' W :
  Γ; Θ ∣ Φ ⊢ₗ M =ᶜ[B] M' ->
  Γ; Θ ∣ Φ ⊢ₗ instP_val2 φ (Thunk M) W ->
  Γ; Θ ∣ Φ ⊢ₗ instP_val2 φ (Thunk M') W.
Proof.
  intros Heq H. rewrite <- inst_rel_atL in H |- *.
  eapply D_SubstV; [ apply D_ThunkCong, Heq | exact H ].
Qed.

Lemma relRespR Γ Θ Φ B φ V N N' :
  Γ; Θ ∣ Φ ⊢ₗ N =ᶜ[B] N' ->
  Γ; Θ ∣ Φ ⊢ₗ instP_val2 φ V (Thunk N) ->
  Γ; Θ ∣ Φ ⊢ₗ instP_val2 φ V (Thunk N').
Proof.
  intros Heq H. rewrite <- inst_rel_atR in H |- *.
  eapply D_SubstV; [ apply D_ThunkCong, Heq | exact H ].
Qed.
