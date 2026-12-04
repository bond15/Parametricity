(* A source eta proof is instantiated with the very native client that
   distinguishes the two bare translations at the explicitly keyed type. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules CtxEquiv OblTests Translate.
From Revive.FreshParam.Codexv2.Research.Obstructions Require RawTranslation.
From Revive.FreshParam.Codexv2.Research.Parametric Require Local Captured.
From Revive.FreshParam.Codexv2.Research.Consequence Require RawImports Paper.
Import ListNotations.
Definition poly := TAllV TObs.
Definition f := Force (var_vl 0).
Definition eta_f := TLamV (TAppV (ren_cm unscoped.shift id id f) (var_vty 0)).
Definition inputs := [TU poly].
Definition saved := [TCase TBool].
Definition module_value := VThunk (Local.seal eqB).
Theorem eta_with_captured_key :
 ctx_equiv FPL saved (vsubst1 f module_value) (vsubst1 eta_f module_value) poly.
Proof.
 apply (RawImports.linked_equality inputs saved [module_value] poly f eta_f).
 - intros [|[|i]] T Q;try discriminate;injection Q as <-;reflexivity.
 - apply T_Force,T_Var;reflexivity.
 - unfold inputs,eta_f,poly,f;tc.
 - apply D_EtaTV,T_Force,T_Var;reflexivity.
 - apply RawImports.sealed_import;[exact eqB_typed|constructor].
Qed.
Theorem original_client :
 ~ctx_equiv FPL [] (trc RawTranslation.lhs) (trc RawTranslation.rhs) (trC RawTranslation.B) /\
 ctx_equiv FPL [] (WG [] RawTranslation.B (trc RawTranslation.lhs))
                   (WG [] RawTranslation.B (trc RawTranslation.rhs)) (trC RawTranslation.B).
Proof.
 split;[exact RawTranslation.raw_separation|].
 apply (Paper.wrapped_transfer [] RawTranslation.B);[intros [] T E;discriminate|
 exact (proj1 RawTranslation.pair_typed)|exact (proj2 RawTranslation.pair_typed)|exact RawTranslation.source_derivation].
Qed.
Theorem both_wrapped_answers_false :
 halts (cplug RawTranslation.client (WG [] RawTranslation.B (trc RawTranslation.lhs))) VFls /\
 halts (cplug RawTranslation.client (WG [] RawTranslation.B (trc RawTranslation.rhs))) VFls.
Proof.
 split;[exact RawTranslation.wrapped_lhs_false|].
 destruct (proj2 original_client) as [_ [_ H]].
 apply (proj1 (proj1 (H _ RawTranslation.client_typed) VFls)),RawTranslation.wrapped_lhs_false.
Qed.
Print Assumptions eta_with_captured_key.
Print Assumptions original_client.
Print Assumptions both_wrapped_answers_false.
