(* The native proof of admissibility of the very unary equation in Unary.v.
   The joint build gives the larger archived assertion grammar its own Rocq
   module; program syntax is shared literally between the two developments. *)
From Stdlib Require Import List.
From Revive.FreshParam.Codexv2.Research.NativeProof.Archive Require Import FPLLogic.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import ModalChurch.
From Revive.FreshParam.Codexv2.Research.Parametric Require ChurchTest.
Import ListNotations.
Definition predicate := LLamV (TU ChurchTest.answer)
  (Revive.FreshParam.Codexv2.Research.NativeProof.Archive.PLLogic.PEqC TObs once_test twice_test).
Theorem accepted D H : fderiv [] D H (AdmU ChurchTest.answer predicate).
Proof. apply F_AdmUEq;[apply (proj1 (probes_typed []))|apply (proj2 (probes_typed []))]. Qed.
Print Assumptions accepted.
