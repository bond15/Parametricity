(* The closed native types form a concrete choice of both quantifier
   domains. Closing substitutions preserve this choice even for open
   native type expressions containing Case and the open sum. *)
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Fibres Require Import TypeQuantifiers FutureTypes.
Definition closed (k:kind) : ty k -> Prop := match k with
 | positive=>groundV | negative=>groundC end.

Lemma grounding a : (forall i,groundV (pos a i)) -> (forall i,groundC (neg a i)) ->
 forall k t,closed k (eval_type k a t).
Proof.
 intros V N [|] t f g;cbn [eval_type];rewrite ?substSubst_vty,?substSubst_cty;
 [apply ext_vty|apply ext_cty];intro i;[apply V|apply N|apply V|apply N].
Qed.
Definition closed_native := Collection closed (fun a V N k t _=>grounding a V N k t).
Theorem contains_cases A : member closed_native positive A -> member closed_native positive (TCase A).
Proof. intros T f g;cbn;now rewrite T. Qed.
Theorem contains_open_sums : member closed_native positive TOSum.
Proof. intros f g;reflexivity. Qed.
Theorem closed_substitution k a t : admits closed_native a -> member closed_native k (eval_type k a t).
Proof. intros [L R];exact (grounding a L R k t). Qed.
Theorem native_value_quantifier w A : member closed_native positive A ->
 ~Future.always w A (fun _ _=>False).
Proof. apply all_closed_indices_inhabited. Qed.
Print Assumptions closed_substitution.
Print Assumptions native_value_quantifier.
