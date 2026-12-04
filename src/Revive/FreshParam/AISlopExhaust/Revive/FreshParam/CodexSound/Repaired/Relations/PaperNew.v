(* The Church-typed fresh-case operation from the paper, specialized to
   the result type Obs, exposes the scoped allocation in OneWorld.supplier. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Derived OpSem.
From Revive.FreshParam.CodexSound.Repaired Require Import OneWorld.
Import ListNotations.

Definition paper_supplier :=
  TLamV (Lam (client x) (App (TAppC (newF x) TObs) (var_vl 0))).

Lemma paper_supplier_type : FPL ∣ [] ∣ [] ⊢c paper_supplier : TAllV (TArr (client x) TObs).
Proof.
  apply T_TLamV, T_Lam; [exact I|]. eapply T_App with (A:=client x).
  - unfold client. rewrite <- (FTy_inst (TCase x) TObs).
    apply T_TAppC; [exact I|apply T_NewF].
  - apply T_Var; reflexivity.
Qed.

Theorem suppliers_reach_same_allocation h b :
  let k := always b in
  let scoped := New TBool (App (Force k) (var_vl 0)) in
  steps h (App (TAppV paper_supplier TBool) k) h scoped /\
  steps h (supply k) h scoped.
Proof.
  destruct b; cbn zeta; split; unfold supply, supplier, paper_supplier,
    newF, always, bit, client, key, x.
  all: eapply St_step; [apply S_App, S_BetaV|].
  all: eapply St_step; [apply S_Beta|].
  all: try apply St_refl.
  all: eapply St_step; [apply S_App, S_BetaC|].
  all: eapply St_step; [apply S_Beta|apply St_refl].
Qed.

Print Assumptions paper_supplier_type.
Print Assumptions suppliers_reach_same_allocation.
