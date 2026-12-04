(* An internal PL derivation of a necessary law for interpreting a source
   assumption of type U(F X). X and Q are arbitrary free type variables.
   The two logical variables/endpoints are explicit in the binders below. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules PLExamples Derived.
Import ListNotations.
Open Scope prop_scope.

Definition X : vty := var_vty 0.
Definition Q : cty := var_cty 0.
Definition G := [TU (TArr X Q); TU (FTy X)].
Definition D := [CRel Q Q].
Definition R := var_ltm 0.
Ltac formation :=
 first [solve [ltc] | solve [tc] | solve [reflexivity] |
   solve [eapply L_AppV; [|tc]; formation] |
   solve [eapply L_AppV; [ltc|]; formation] |
   solve [eapply L_AppV; formation] | solve [constructor; formation]].
Definition related_cont := ∀ᵥ X, ∀ᵥ X,
 (var_vl 1 =[X] var_vl 0) ⇒
 appC R (App (Force (var_vl 2)) (var_vl 1)) (App (Force (var_vl 2)) (var_vl 0)).
Definition invocation := App (TAppC (Force (var_vl 1)) Q) (var_vl 0).

Theorem church_elimination :
  G ⨾ D ⨾ [] ⊩ CompRel Q Q R ⇒ related_cont ⇒ appC R invocation invocation.
Proof.
 apply D_ImpI,D_ImpI.
 set (phi := [related_cont; CompRel Q Q R]).
 set (op := Force (var_vl 1)).
 assert (H : G ⨾ D ⨾ phi ⊩ appC (relC (FTy X) eqEnv) op op).
 { apply (D_IffE2 _ _ _ _ (PEqC (FTy X) op op));
    [apply D_IdExtC; unfold op,G; tc | unfold op,G;formation | apply D_Refl;unfold op,G;tc]. }
 norm H.
 pose proof (D_AllTCE _ _ _ _ Q H eq_refl) as H1. norm H1.
 pose proof (D_AllTCE _ _ _ _ Q H1 eq_refl) as H2. norm H2.
 pose proof (D_AllLE _ _ _ _ _ R H2 ltac:(unfold R,D;ltc)) as H3. norm H3.
 assert (Hcr : G ⨾ D ⨾ phi ⊩ CompRel Q Q R) by (apply D_Hyp;unfold phi;auto using in_eq,in_cons).
 pose proof (D_ImpE _ _ _ _ _ H3 Hcr) as H4.
 pose proof (D_AllVE _ _ _ _ _ (var_vl 0) H4 ltac:(unfold G;tc)) as H5. norm H5.
 pose proof (D_AllVE _ _ _ _ _ (var_vl 0) H5 ltac:(unfold G;tc)) as H6. norm H6.
 set (u := App (Force (VThunk (TAppC (Force (VThunk op)) Q))) (var_vl 0)).
 assert (Hu : G ⨾ D ⨾ phi ⊩ appC R u u).
 { eapply D_ImpE; [exact H6|]. apply D_Hyp. left;reflexivity. }
 assert (E : G ⨾ D ⨾ phi ⊩ PEqC Q u invocation).
 { eapply eq_trans; [unfold u; apply (force_thunk_app _ _ _ _ _ (TU (TArr X Q)));unfold G,op;tc| |unfold G,u,op;tc].
   eapply D_CongApp; [|unfold G;tc].
   change (G ⨾ D ⨾ phi ⊩ PEqC (cinst (TArr (TU (TArr X (var_cty 0))) (var_cty 0)) Q)
      (TAppC (Force (VThunk op)) Q) (TAppC op Q)).
   apply D_CongTAppC; [apply D_BetaU;unfold G,op;tc|reflexivity]. }
 exact (D_Subst G D phi (TU Q) (VThunk u) (VThunk invocation)
   (app2 R (var_vl 0) (var_vl 0)) ltac:(unfold G,D,R;ltc) E Hu).
Qed.
Print Assumptions church_elimination.
