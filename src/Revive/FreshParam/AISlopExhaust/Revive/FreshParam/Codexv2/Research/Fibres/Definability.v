(* The universal and arrow clauses of relC at the Church-dictionary
   interface. A Henkin interpretation that only admits source-definable
   arguments loses a native observation, independently of which binary
   relations on those arguments are chosen. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLRules Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import OpenCharacterization.
From Revive.FreshParam.Codex.Pure Require Contexts.
From Revive.FreshParam.Codex.Operational Require Import ChurchDictionary.
Import ListNotations.

Definition invoke m Y f := App (TAppV m Y) f.
Lemma probe_typed Y f : plV Y=true -> [] ⊢PLv f:TU(provider Y) ->
 ctx_typed PL (CAppL (CTAppV CHole Y) f) [] interface.
Proof.
 intros Y0 F;eapply CT_AppL with (A:=TU (provider Y));[|exact F].
 rewrite <-Contexts.inst_domain;eapply CT_TAppV;[exact Y0|constructor].
Qed.
Lemma one_program_argument Y f : plV Y=true -> [] ⊢PLv f:TU(provider Y) ->
 same_outcome (invoke (roundtrip VTru) Y f) (invoke (roundtrip VFls) Y f).
Proof. intros P V;exact (proj2 (proj2 Contexts.source_contextual) _ (probe_typed _ _ P V)). Qed.

Section henkin.
Variable labels : vty->vty->Type.
Variable providers : forall Y Z, labels Y Z->vl->vl->Prop.
Definition universal_clause m n :=
 forall Y Z,plV Y=true -> plV Z=true -> forall (r:labels Y Z) f g,
 [] ⊢PLv f:TU(provider Y) -> [] ⊢PLv g:TU(provider Z) ->
 providers Y Z r f g -> same_outcome (invoke m Y f) (invoke n Z g).
Theorem change_right : universal_clause (roundtrip VTru) (roundtrip VTru) ->
 universal_clause (roundtrip VTru) (roundtrip VFls).
Proof.
 intros H Y Z Y0 Z0 r f g F G E;eapply outcome_trans.
 - exact (H Y Z Y0 Z0 r f g F G E).
 - exact (one_program_argument Z g Z0 G).
Qed.
Theorem no_identity_extension :
 ~ (forall m n,[] ⊢PLc m:interface -> [] ⊢PLc n:interface ->
  universal_clause m n <-> ctx_equiv FPL [] (WG [] interface (trc m)) (WG [] interface (trc n)) (trC interface)).
Proof.
 intros X;pose proof (X _ _ roundtrip_typed_true roundtrip_typed_true) as Refl.
 assert (U:universal_clause (roundtrip VTru) (roundtrip VTru)).
 { apply Refl,ctx_equiv_refl,(WG_typed [] [] interface);exact (proj2 tr_typed _ _ _ _ roundtrip_typed_true). }
 apply separates_roundtrips,(X _ _ roundtrip_typed_true roundtrip_typed_false),change_right,U.
Qed.
End henkin.
Print Assumptions no_identity_extension.
