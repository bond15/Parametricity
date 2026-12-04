(* The response-dependent dictionary at an abstract representation type.
   The shared carrier D contains handles. A decoder's optional result has
   Church type forall B. U (A -> B) -> U B -> B. *)
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Derived.

Local Definition X := var_vty 0.
Local Definition Z := var_cty 0.
Definition option_of A :=
 TAllC (TArr (TU (TArr (ren_vty id shift A) Z)) (TArr (TU Z) Z)).
Definition dictionary A D := TProd (TU (TArr A (FTy D))) (TU (TArr D (option_of A))).
Definition allocate D := TU (TAllV (FTy (dictionary X (ren_vty shift id D)))).
