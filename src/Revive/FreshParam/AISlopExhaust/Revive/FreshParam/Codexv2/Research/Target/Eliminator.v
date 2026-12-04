(* A strict precomposition first enters its thunk, possibly under fresh
   binders and eliminations. A stack precomposition additionally requires
   that the arguments subsequently passed to that thunk do not contain it. *)
From Stdlib Require Import Bool PeanoNat.
From Revive.FreshParam Require Import Syntax.

Fixpoint mentions (i : nat) (v : vl) : bool :=
  match v with
  | var_vl j => Nat.eqb i j
  | VPair v w | VInj v w => mentions i v || mentions i w
  | VThunk m => mentions_in i m
  | _ => false end
with mentions_in (i : nat) (m : cm) : bool :=
  match m with
  | Force v | Halt v => mentions i v
  | App m v => mentions_in i m || mentions i v
  | Lam _ m | Fix _ m | New _ m => mentions_in (S i) m
  | TLamV m | TLamC m | TAppV m _ | TAppC m _ => mentions_in i m
  | RecB v m n => mentions i v || mentions_in i m || mentions_in i n
  | RecProd v m => mentions i v || mentions_in (S (S i)) m
  | RecOSum r v m n => mentions i r || mentions i v || mentions_in (S i) m || mentions_in i n
  | Err => false end.

Fixpoint same_type (A B:vty) {struct A}: {A=B}+{A<>B}
with same_comp (C D:cty) {struct C}: {C=D}+{C<>D}.
Proof. decide equality;auto using Nat.eq_dec. decide equality;auto using Nat.eq_dec. Defined.

Fixpoint probe (linear : bool) (i : nat) (m : cm) : bool :=
  match m with
  | Force (var_vl j) => Nat.eqb i j
  | App m v => probe linear i m && negb (linear && mentions i v)
  | TAppV m _ | TAppC m _ => probe linear i m
  | New A (App (TAppV (Force (var_vl j)) B) (var_vl k)) =>
       if same_type A B then Nat.eqb j (S i) && Nat.eqb k 0 else false
  | _ => false end.
