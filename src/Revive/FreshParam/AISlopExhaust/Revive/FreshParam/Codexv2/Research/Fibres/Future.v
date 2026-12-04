(* A native value quantifier that tests only syntactically closed values
   at the current store is not stable along allocation. *)
From Stdlib Require Import List Lia PeanoNat.
From Revive.FreshParam Require Import PLRules Translate.
Import ListNotations.
Definition extends (w w':list vty) := exists suffix,w'=w++suffix.
Lemma future_refl w : extends w w.
Proof. exists [];now rewrite app_nil_r. Qed.
Lemma future_trans w u k : extends w u -> extends u k -> extends w k.
Proof. intros [s ->] [t ->];exists (s++t);symmetry;apply app_assoc. Qed.
Definition here w A (P:list vty->vl->Prop) := forall v,FPL ∣ w ∣ [] ⊢v v:A -> P w v.
Definition always w A P := forall u,extends w u -> here u A P.
Lemma always_future w u A P : extends w u -> always w A P -> always u A P.
Proof. intros E H k T;apply H;eapply future_trans;eassumption. Qed.
Lemma no_names A : here [] (TCase A) (fun _ _=>False).
Proof.
 intros v V;inversion V;subst;match goal with E:nth_error [] ?n=Some _ |- _=>destruct n;discriminate end.
Qed.
Lemma new_name w A : FPL ∣ w++[A] ∣ [] ⊢v VName (length w):TCase A.
Proof. apply T_Name;[reflexivity|now rewrite nth_error_app2,Nat.sub_diag by lia]. Qed.
Theorem new_refutes_pointwise w A : ~always w (TCase A) (fun _ _=>False).
Proof. intros H;apply (H (w++[A]) (ex_intro _ [A] eq_refl) (VName (length w)) (new_name w A)). Qed.
Corollary here_not_monotone A : here [] (TCase A) (fun _ _=>False) /\
 ~here [A] (TCase A) (fun _ _=>False).
Proof. split;[apply no_names|intros H;apply (H (VName 0));apply T_Name;reflexivity]. Qed.
Print Assumptions here_not_monotone.
