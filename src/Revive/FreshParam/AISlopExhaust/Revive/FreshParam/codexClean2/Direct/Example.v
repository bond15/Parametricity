(* An older open-sum packet carrying a thunk crosses an allocation at the
   abstract negative type U(X -> Obs). Its matching decoder is itself sent
   and recovered through the new key. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived CtxEquiv.
From Revive.FreshParam.codexClean2.Direct Require Import Placement.
Import ListNotations.

Definition old := TU TObs.
Definition x := var_vty 0.
Definition neg A := TU (TArr A TObs).
Definition body_type := TArr (neg x) (TArr x TObs).
Definition body := Lam (neg x) (Lam x (New (neg x)
  (RecOSum (var_vl 0) (VInj (var_vl 0) (var_vl 2))
           (App (Force (var_vl 0)) (var_vl 2)) Err))).
Definition generic := TLamV body.
Definition decoder := VThunk (Lam TOSum (RecOSum (var_vl 1) (var_vl 0)
   (Force (var_vl 0)) Err)).
Definition packet := VInj (var_vl 0) (var_vl 1).
Definition outer := Lam old (New old
  (App (App (TAppV generic TOSum) decoder) packet)).
Definition client := CAppR outer (VCThunk CHole).

Ltac placed_typing := repeat first [reflexivity|eapply place_var|apply place_force|apply place_thunk
  |apply place_lam|apply place_err|eapply place_match|eapply place_inj|eapply place_new|eapply place_app].
Lemma generic_at m n P : term_at [] TObs m n P [] generic generic (TAllV body_type).
Proof.
 unfold generic;apply place_allv. eapply change_term with (Q:=neg x);[reflexivity|reflexivity|].
 unfold body,body_type,x,neg;placed_typing.
Qed.
Lemma placed_client m n : term_at [] TObs m n old [] (cplug client m) (cplug client n) TObs.
Proof.
 cbn [cplug vplug client]. eapply place_app with (A:=old);[|apply place_thunk,place_hole].
 unfold outer;apply place_lam,place_new;[reflexivity|].
 eapply place_app with (A:=TOSum);[|unfold packet; placed_typing].
 eapply place_app with (A:=neg TOSum);[|unfold decoder,neg;placed_typing].
 change (term_at [] TObs m n old [TCase old;old] (TAppV generic TOSum) (TAppV generic TOSum) (vinst body_type TOSum)).
 apply place_instv. change (term_at [] TObs m n old [TCase old;old]
   (ren_cm id id shift (ren_cm id id shift generic)) (ren_cm id id shift (ren_cm id id shift generic)) (TAllV body_type)).
 apply weaken_term,weaken_term,generic_at.
Qed.
Ltac native_typing := repeat first [reflexivity|exact I|eapply T_Var|apply T_Force|apply T_Thunk|eapply T_Lam
  |apply T_Err|eapply T_RecOSum|eapply T_Inj|eapply T_New|eapply T_App].
Lemma typed_client : ctx_typed FPL client [] TObs.
Proof.
 unfold ctx_typed,client;eapply CT_AppR with (A:=old);[|constructor;constructor].
 unfold outer;eapply T_Lam;[exact I|];eapply T_New;[reflexivity|].
 eapply T_App with (A:=TOSum);[|unfold packet;native_typing].
 eapply T_App with (A:=neg TOSum);[|unfold decoder,neg;native_typing].
 change (ctyped FPL [] [TCase old;old] (TAppV generic TOSum) (vinst body_type TOSum)).
 apply T_TAppV;[exact I|]. unfold generic,body,body_type; apply T_TLamV; native_typing.
Qed.
Lemma admits_placement : placed_context [] TObs client.
Proof. exists old;apply placed_client. Qed.

Lemma respects_equations m n : [] ⊢PLc m : TObs -> [] ⊢PLc n : TObs ->
  [] ⨾ [] ⨾ [] ⊩ PEqC TObs m n -> same_outcome (cplug client m) (cplug client n).
Proof. intros; eapply placement_transfer;try eassumption; [constructor|reflexivity|apply typed_client|apply admits_placement]. Qed.
Ltac one_step := solve [apply S_Force|apply S_Beta|apply S_BetaV|apply S_New|apply S_Match|apply S_App;one_step].
Lemma evaluates_true : steps [] (cplug client (Halt VTru)) [old;neg TOSum] (Halt VTru).
Proof. unfold client,outer,packet,decoder,generic,body,neg,old,x;cbn.
 repeat (eapply St_step;[one_step|cbn]);apply St_refl. Qed.
Print Assumptions respects_equations.
