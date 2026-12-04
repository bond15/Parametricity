(* The same closed equality that the unary target derives is underivable
   in the repository's actual PL logic. The argument uses only native PL
   adequacy at Obs, tested by the empty closing program context. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLLogic Adequacy OblTests.
Import ListNotations.

Theorem different_halts_not_provable : ~ ([] ⨾ [] ⨾ [] ⊩ PEqC TObs (Halt VTru) (Halt VFls)).
Proof.
 intro D;assert (M:[] ⊢PLc Halt VTru:TObs) by (apply T_Halt,T_True).
 assert (N:[] ⊢PLc Halt VFls:TObs) by (apply T_Halt,T_False).
 destruct (adequacy _ _ _ _ M N D) as [_ [_ C]].
 destruct (C CHole (CT_Hole PL [] TObs)) as [E _].
 assert (Y:halts (Halt VTru) VTru) by (exists [];constructor).
 assert (F:halts (Halt VFls) VFls) by (exists [];constructor).
 discriminate (halts_det _ _ _ (proj1 (E VTru) Y) F).
Qed.
Print Assumptions different_halts_not_provable.
