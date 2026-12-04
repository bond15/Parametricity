(* A representation-independent derivation about two arbitrary native FPL
   programs is sound for the actual name generator and all native clients. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv PLLogic.
From Revive.FreshParam.Codex.Bridge Require Import
 Algebra AbstractAlgebra NativeAlgebra AlgebraAdequacy AlgebraContexts.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.ScriptReplay Require Import
 Soundness CaseTypes Emission RawTerms TypedInterface LiteralTransfer.
From Revive.FreshParam.Codex.Abstraction.Conservativity Require Transfer Link.
From Revive.FreshParam.Codexv2.Research.Consequence Require Certificate Linking.
Import ListNotations.

Lemma install p q : output [generator] TObs p q ->
 output [] TObs (insert_native p) (insert_native q).
Proof.
 intros H ρ γ δ W G. unfold insert_native.
 set (g:=fun i=>emitV (AlgebraAdequacy.arguments i)).
 assert (E:realizes AlgebraAdequacy.arguments g) by (intro;reflexivity).
 rewrite !(proj2 emits_sub _ _ _ _ _ E), !substSubst_uc.
 apply (H ρ);[exact W|].
 intros [|[|i]] A T;try discriminate. injection T as <-.
 assert (V:=proj1 self _ _ _ _ (native_typed [] []) eq_refl).
 assert (Dom:=rawV_dom _ _ _ _ _ _ _ V W G).
 split;[exact (V ρ γ δ W G)|exact Dom].
Qed.

Lemma ground p q : FPL ∣ [] ∣ [] ⊢c p : TObs -> FPL ∣ [] ∣ [] ⊢c q : TObs ->
 output [] TObs p q -> agree_observations [] p [] q.
Proof.
 intros P Q E o. rewrite (Transfer.ground_characterization p P o),(Transfer.ground_characterization q Q o).
 unfold Link.recognized. split;intros (s & S & T);exists s;split;[exact S| |exact S|];
   apply (same_scripts _ _ E s o),T.
Qed.

Theorem sound_link Γ B m n :
 FPL ∣ [] ∣ Γ ⊢c m:B -> FPL ∣ [] ∣ Γ ⊢c n:B ->
 Linking.computations Γ B m n -> ctx_equiv FPL Γ m n B.
Proof.
 intros M N L. split;[exact M|split;[exact N|]]. intros C K.
 destruct (proj1 (Linking.contexts _ _ _ _ L) C [] TObs K) as (u & v & R & [U Tu] & [V Tv]).
 pose proof (proj1 (plug_typed _ _ _ _ M) C [] TObs K) as CM.
 pose proof (proj1 (plug_typed _ _ _ _ N) C [] TObs K) as CN.
 apply (Link.same_terminal _ _ CM CN). intro o.
 rewrite (observation_sim _ _ CM U o),(observation_sim _ _ CN V o).
 apply ground;[apply inserted_typed,Tu|apply inserted_typed,Tv|apply install,R].
Qed.

Theorem sound_certificate Γ B m n p q :
 FPL ∣ [] ∣ Γ ⊢c m : B -> FPL ∣ [] ∣ Γ ⊢c n : B ->
 component Γ B m p -> component Γ B n q ->
 map compiled_type Γ ++ [abstract_generator] ⨾ [] ⨾ [] ⊩
   PEqC (compiled_result B) (comp schematic p) (comp schematic q) ->
 ctx_equiv FPL Γ m n B.
Proof.
 intros M N P Q D;apply sound_link;[exact M|exact N|].
 exists p,q;split;[exact (Certificate.component_pair _ _ _ _ _ _ P Q D)|auto].
Qed.
Print Assumptions sound_link.
Print Assumptions sound_certificate.
