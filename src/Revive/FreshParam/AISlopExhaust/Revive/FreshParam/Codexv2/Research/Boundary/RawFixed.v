(* A split image cannot be imposed as a unary predicate on every raw
   translation: even the closed polymorphic identity on thunks fails it. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests Translate.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel.
Import ListNotations.
Definition poly := TAllV TObs.
Definition source := Lam (TU poly) (Force (var_vl 0)).
Definition kind := TArr (TU poly) poly.
Lemma source_typed : PL ∣ [] ∣ [] ⊢c source : kind.
Proof. constructor;[reflexivity|constructor;constructor;reflexivity]. Qed.
Definition check_case := VThunk (TLamV (Lam (TCase (var_vty 0))
 (RecOSum (var_vl 0) (VInj (var_vl 1) VTru) (Halt VTru) (Halt VFls)))).
Definition ask := CAppR (Lam (TU (trC kind))
 (New TBool (App (TAppV (App (Force (var_vl 1)) check_case) TBool) (var_vl 0))))
 (VCThunk CHole).
Lemma ask_typed : ctx_typed FPL ask [] (trC kind).
Proof.
 eapply CT_AppR;[|apply VCT_Thunk,CT_Hole]. apply T_Lam;[exact I|apply T_New;[reflexivity|]].
 eapply (T_App _ _ _ _ _ (TCase TBool));[|apply T_Var;reflexivity].
 eapply (T_TAppV _ _ _ _ (TArr (TCase (var_vty 0)) TObs) TBool);[exact I|].
 eapply (T_App _ _ _ _ _ (TU (trC poly)));[apply T_Force,T_Var;reflexivity|].
 apply T_Thunk,T_TLamV,T_Lam;[exact I|].
 eapply (T_RecOSum _ _ _ _ _ _ _ (var_vty 0));[reflexivity|apply T_Var;reflexivity| |constructor;constructor|constructor;constructor].
 eapply (T_Inj _ _ _ _ _ TBool);[reflexivity|constructor;reflexivity|constructor].
Qed.
Lemma raw_answers : halts (cplug ask (trc source)) VTru /\ halts (cplug ask (WG [] kind (trc source))) VFls.
Proof. split;eexists;run. Qed.
Theorem raw_translation_not_fixed :
 ~ ctx_equiv FPL [] (WG [] kind (trc source)) (trc source) (trC kind).
Proof.
 intros [_ [_ Test]]. destruct (Test _ ask_typed) as [Beh _].
 destruct raw_answers as [R W]. apply (proj2 (Beh VTru)) in R. discriminate (halts_det _ _ _ R W).
Qed.
Corollary raw_fixed_underivable : ~equation [] (trC kind) (WG [] kind (trc source)) (trc source).
Proof. intro H. apply raw_translation_not_fixed. apply sound,H. Qed.
Print Assumptions raw_fixed_underivable.
