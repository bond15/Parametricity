(* The compiled program operations preserve the open native program
   relation. The generator is an ordinary term variable during linking. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Derived Translate.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codex.ScriptReplay Require Import
 Soundness CaseTypes Emission RawTerms TypedInterface.
Import ListNotations.

Ltac expand := unfold input,output in *;cbn [emitV emitC handleV handleC handleG] in *;
 rewrite ?VG,?CG,?hvinst,?hcinst in *.
Lemma pair Γ A B x y u v : input Γ A x y -> input Γ B u v -> input Γ (TProd A B) (VPair x u) (VPair y v).
Proof. expand;apply v_pair. Qed.
Lemma thunk Γ B m n : output Γ B m n -> input Γ (TU B) (VThunk m) (VThunk n).
Proof. expand;apply v_thunk. Qed.
Lemma force Γ B v w : input Γ (TU B) v w -> output Γ B (Force v) (Force w).
Proof. expand;apply c_force. Qed.
Lemma lam Γ A B m n : output (A::Γ) B m n -> output Γ (TArr A B) (Lam A m) (Lam A n).
Proof. expand;apply c_lam. Qed.
Lemma app Γ A B f g v w : output Γ (TArr A B) f g -> input Γ A v w -> output Γ B (App f v) (App g w).
Proof. expand;eapply c_app. Qed.
Lemma types Γ B m n : output (shiftV Γ) B m n -> output Γ (TAllV B) (TLamV m) (TLamV n).
Proof. expand;apply c_tlamV. Qed.
Lemma vinst_rule Γ B m n A : output Γ (TAllV B) m n -> output Γ (vinst B A) (TAppV m A) (TAppV n A).
Proof. expand;apply c_tappV. Qed.
Lemma ctypes Γ B m n : output (shiftC Γ) B m n -> output Γ (TAllC B) (TLamC m) (TLamC n).
Proof. expand;apply c_tlamC. Qed.
Lemma cinst_rule Γ B m n A : output Γ (TAllC B) m n -> output Γ (cinst B A) (TAppC m A) (TAppC n A).
Proof. expand;apply c_tappC. Qed.
Lemma choose_branch Γ B v w a b c d : input Γ TBool v w -> output Γ B a b -> output Γ B c d ->
 output Γ B (RecB v a c) (RecB w b d).
Proof. expand;apply c_recB. Qed.
Lemma unpack Γ A B C x y m n : input Γ (TProd A B) x y -> output (B::A::Γ) C m n ->
 output Γ C (RecProd x m) (RecProd y n).
Proof. expand;eapply c_recProd. Qed.
Lemma halt Γ v w : input Γ TBool v w -> output Γ TObs (Halt v) (Halt w).
Proof. expand;apply c_halt. Qed.
Lemma fixpoint Γ B m n : output (TU B::Γ) B m n -> output Γ B (Fix B m) (Fix B n).
Proof. expand;apply c_fix. Qed.
Lemma weaken Γ Δ r A v w : (forall i,nth_error Δ (r i)=nth_error Γ i) -> input Γ A v w ->
 input Δ A (ren_vl id id r v) (ren_vl id id r w).
Proof. intros E H. expand. rewrite !(proj1 emits_ren). apply raw_weaken with (G:=map handleV Γ);[|exact H].
 intro i;unfold handleG;rewrite !nth_error_map,E;reflexivity. Qed.

Lemma bind_rule Γ A B f g m n : output Γ (FTy A) f g -> output (A::Γ) B m n ->
 output Γ B (bind A B f m) (bind A B g n).
Proof. intros F N;unfold bind. eapply app;[|apply thunk,lam,N].
 rewrite <-(FTy_inst A B). apply cinst_rule,F. Qed.
Lemma pack_rule Γ X s t v w : input Γ (methods X) s t -> input Γ X v w ->
 input Γ payload (pack s v) (pack t w).
Proof. intros K V. unfold pack. apply thunk. eapply unpack;[exact K|].
 eapply app;[apply force,input_var;reflexivity|eapply weaken;[reflexivity|exact V]]. Qed.
Lemma dispatch_rule Γ X B s t p q k k' n n' :
 input Γ (methods X) s t -> input Γ payload p q -> output (X::Γ) B k k' -> output Γ B n n' ->
 output Γ B (dispatch X B s p k n) (dispatch X B t q k' n').
Proof.
 intros S P K N. unfold dispatch,dispatch0. eapply unpack;[exact S|].
 apply bind_rule;[apply force;eapply weaken;[reflexivity|exact P]|].
 eapply app;[|eapply weaken;[reflexivity|apply thunk,N]].
 eapply app;[|eapply weaken;[reflexivity|apply thunk,lam,K]].
 rewrite <-(Algebra.option_inst X B). apply cinst_rule.
 eapply app;[apply force,input_var;reflexivity|apply input_var;reflexivity].
Qed.
Lemma generate_rule Γ X B g h m n :
 input Γ generator g h -> output (methods X::Γ) B m n ->
 output Γ B (generate g X B m) (generate h X B n).
Proof.
 intros G M. unfold generate;apply bind_rule;[|exact M].
 rewrite <-gen_inst. apply vinst_rule,force,G.
Qed.
Print Assumptions dispatch_rule.
