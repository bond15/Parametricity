(* Which native types can make “X has no values” true after every finite
   allocation? Precisely those with a free positive variable at a product
   leaf. Case types, open sums, and thunks are independently inhabitable. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Safety.
From Revive.FreshParam.Codexv2.Research.Fibres Require Import Future OpenIndex EmptyInput.
Import ListNotations.

Fixpoint possible (A:vty) : Prop := match A with
 | var_vty _ => False
 | TProd a b => possible a /\ possible b
 | _ => True end.

Lemma runtime_shape A w v : FPL ∣ w ∣ [] ⊢v v:A -> possible A.
Proof.
 revert w v;induction A;intros w v V;cbn;try exact I;
 inversion V;subst;try match goal with E:nth_error [] ?i=Some _ |- _=>destruct i;discriminate end.
 split;[eapply IHA1|eapply IHA2];eassumption.
Qed.

Theorem eventually_inhabited A : possible A -> forall w,
 exists u v,extends w u /\ FPL ∣ u ∣ [] ⊢v v:A.
Proof.
 induction A;cbn;intros P w.
 - contradiction.
 - exists w,VTru;split;[apply future_refl|constructor].
 - destruct P as [L R];destruct (IHA1 L w) as [u [x [Wu X]]];destruct (IHA2 R u) as [k [y [Uk Y]]].
   exists k,(VPair x y);split;[eapply future_trans;eassumption|apply T_Pair;[|exact Y]].
   destruct Uk as [s ->];apply (proj1 (typed_store FPL)),X.
 - exists w,(VThunk Err);split;[apply future_refl|apply T_Thunk,T_Err;exact I].
 - exists (w++[A]),(VName (length w));split;[exists [A];reflexivity|apply new_name].
 - exists (w++[TBool]),(VInj (VName (length w)) VTru);split;[exists [TBool];reflexivity|].
   apply T_Inj with (A:=TBool);[reflexivity|apply new_name|constructor].
Qed.

Theorem complete_for_runtime_values w A :
 (exists u v,extends w u /\ FPL ∣ u ∣ [] ⊢v v:A) <-> possible A.
Proof. split;[intros [u [v [_ V]]];exact (runtime_shape _ _ _ V)|intro P;apply eventually_inhabited,P]. Qed.

(* This definition of groundness is invariant under the chosen de Bruijn
   presentation. It only requires invariance under native substitutions. *)
Definition groundV A := forall (a:nat->vty) (b:nat->cty),subst_vty a b A=A.
Definition groundC B := forall (a:nat->vty) (b:nat->cty),subst_cty a b B=B.
Lemma closed_possible A : groundV A -> possible A.
Proof.
 intros G;rewrite <-(G (fun _=>TBool) (fun _=>TObs));clear G.
 induction A;cbn;auto.
Qed.
Theorem all_closed_indices_inhabited w A : groundV A -> ~always w A (fun _ _=>False).
Proof.
 intros G H;destruct (eventually_inhabited A (closed_possible A G) w) as [u [v [Wu V]]].
 exact (H u Wu v V).
Qed.
Theorem closed_future_reading : forall A,groundV A -> future_reading A.
Proof. intros A G E;exact (False_rect _ (all_closed_indices_inhabited [] A G E)). Qed.

Print Assumptions complete_for_runtime_values.
Print Assumptions closed_future_reading.
