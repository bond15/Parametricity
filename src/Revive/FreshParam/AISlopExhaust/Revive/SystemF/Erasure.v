(* Def 2: erasure ⌊e⌋ deletes types from a System F term.
     ⌊x⌋ = x            ⌊λx:τ.e⌋ = λ.⌊e⌋        ⌊e₁ e₂⌋ = ⌊e₁⌋ ⌊e₂⌋
     ⌊ΛX.e⌋ = λ.⌊e⌋↑    ⌊e [τ]⌋ = ⌊e⌋ true      booleans and if map to themselves
   A type abstraction becomes a thunk, so it stays a value under call-by-value.
   The thunk binds a term variable that ⌊e⌋ does not use, so ⌊e⌋ is shifted past it. *)

Require Import Revive.gen.unscoped.
From Revive.SystemF Require Export SystemF Untyped.

Fixpoint erase (e : tm) : utm :=
  match e with
  | var_tm x => var_utm x
  | Lam _ e => ULam (erase e)
  | App e1 e2 => UApp (erase e1) (erase e2)
  | TLam e => ULam (ren_utm shift (erase e))
  | TApp e _ => UApp (erase e) UTru
  | Tru => UTru
  | Fls => UFls
  | If e e1 e2 => UIf (erase e) (erase e1) (erase e2)
  end.

Notation "⌊ e ⌋" := (erase e).

(* ⌊ΛX. λx:X. x⌋ = λ. λ. 0 *)
Example erase_poly_id : ⌊ poly_id ⌋ = ULam (ULam (var_utm 0)).
Proof. reflexivity. Qed.
