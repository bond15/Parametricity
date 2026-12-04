(* Higher-order assertions over the type-erased method algebra. Their
   interpretation is independent of every implicit result annotation. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Erase.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import ErasedAlgebra Language.
Import ListNotations.

(* The logical binders retain all their types. Only the programs inside a
   value application or equality have already been compiled to realizers. *)
Inductive assertion :=
| LogicalVar (i:nat) | ValueLambda (A:vty) (p:assertion) | ValueApp (p:assertion) (x:uv)
| LogicalLambda (t:lty) (p:assertion) | LogicalApp (p q:assertion)
| Equal (A:vty) (x y:uv) | Implies (p q:assertion)
| AllValues (A:vty) (p:assertion) | AllLogical (t:lty) (p:assertion)
| AllVTypes (p:assertion) | AllCTypes (p:assertion) | Admissible (B C:cty) (p:assertion).
Fixpoint erase x := match x with
 | var_ltm i=>LogicalVar i | LLamV A p=>ValueLambda A (erase p) | LAppV p x=>ValueApp (erase p) (erv x)
 | LLamL t p=>LogicalLambda t (erase p) | LAppL p q=>LogicalApp (erase p) (erase q)
 | PEq A x y=>Equal A (erv x) (erv y) | PImp p q=>Implies (erase p) (erase q)
 | PAllV A p=>AllValues A (erase p) | PAllL t p=>AllLogical t (erase p)
 | PAllTV p=>AllVTypes (erase p) | PAllTC p=>AllCTypes (erase p) | PAdm B C p=>Admissible B C (erase p)
 end.
Fixpoint direct e G x := match x with
 | var_ltm i=>LogicalVar i | LLamV A p=>ValueLambda (hV e A) (direct e (A::G) p)
 | LAppV p x=>ValueApp (direct e G p) (val (free G) x)
 | LLamL t p=>LogicalLambda (hL e t) (direct e G p) | LAppL p q=>LogicalApp (direct e G p) (direct e G q)
 | PEq A x y=>Equal (hV e A) (val (free G) x) (val (free G) y) | PImp p q=>Implies (direct e G p) (direct e G q)
 | PAllV A p=>AllValues (hV e A) (direct e (A::G) p) | PAllL t p=>AllLogical (hL e t) (direct e G p)
 | PAllTV p=>AllVTypes (direct (liftV e) (shiftV G) p) | PAllTC p=>AllCTypes (direct (liftC e) (shiftC G) p)
 | PAdm B C p=>Admissible (hC e B) (hC e C) (direct e G p)
 end.
Theorem annotation_independence e G p q : formula e G p q -> erase q=direct e G p.
Proof. induction 1;cbn [erase direct];f_equal;eauto using value_compiler. Qed.

Print Assumptions annotation_independence.
