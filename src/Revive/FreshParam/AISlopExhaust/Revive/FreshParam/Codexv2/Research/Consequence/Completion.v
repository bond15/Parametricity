(* Forgetting certificates permits two different proof representatives at a
   shared intermediate program. The least equivalence closing this change
   of representation already respects every native program constructor. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLLogic CtxEquiv.
From Revive.FreshParam.Codexv2.Research.Boundary Require AllContexts Kernel Values.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Presentation.
From Revive.FreshParam.Codexv2.Research.Consequence Require Import Realization.
From Revive.FreshParam.Codexv2.Research.Consequence Require Linked.
Import ListNotations.

Theorem contexts Γ B m n : theorem_at Γ B m n ->
 (forall C Δ D,FPL ∣ Γ ⊢ B ⇝c C : Δ ⊢ D -> theorem_at Δ D (cplug C m) (cplug C n)) /\
 (forall C Δ A,FPL ∣ Γ ⊢ B ⇝v C : Δ ⊢ A ->
       Presentation.exports presents Δ [] [] (PEq A (vplug C m) (vplug C n))).
Proof.
 intros (u & v & M & N & E)%programs;split;intros C Δ A T.
 - apply programs;exists (cplug C u),(cplug C v);split;[|split].
   + eapply Kernel.context_rule;eassumption.
   + eapply Kernel.context_rule;eassumption.
   + eapply AllContexts.computation_context;eassumption.
 - exists [],(PEq A (vplug C u) (vplug C v));split;[constructor|split].
   + constructor;eapply Values.value_plug;eassumption.
   + eapply AllContexts.value_context;eassumption.
Qed.

Inductive path Γ B : cm -> cm -> Prop :=
| present m n : theorem_at Γ B m n -> path Γ B m n
| reverse m n : path Γ B m n -> path Γ B n m
| append m n k : path Γ B m n -> path Γ B n k -> path Γ B m k.

Theorem congruence Γ B m n : path Γ B m n -> forall C Δ D,
 FPL ∣ Γ ⊢ B ⇝c C : Δ ⊢ D -> path Δ D (cplug C m) (cplug C n).
Proof.
 induction 1;intros C Δ D T.
 - apply present;exact (proj1 (contexts _ _ _ _ H) _ _ _ T).
 - apply reverse,IHpath,T.
 - eapply append;[apply IHpath1,T|apply IHpath2,T].
Qed.
Lemma include_present Γ B m n : theorem_at Γ B m n -> Linked.equation Γ B m n.
Proof.
 intros (u & v & M & N & D)%programs;eapply Linked.trans;[apply Linked.native,M|].
 eapply Linked.trans;[|apply Linked.sym,Linked.native,N].
 apply Linked.uniform;[exact (proj1 (proj2 (Kernel.sound _ _ _ _ M)))|exact (proj1 (proj2 (Kernel.sound _ _ _ _ N)))|exact D].
Qed.
Theorem least_congruence Γ B m n : Linked.equation Γ B m n <-> path Γ B m n.
Proof.
 split.
 - induction 1.
   + apply present,programs;do 2 eexists;split;[apply Kernel.reflexivity_rule; eassumption|].
     split;[apply Kernel.reflexivity_rule; eassumption|assumption].
   + apply present,native_conversion;assumption.
   + apply reverse;assumption.
   + eapply append;eassumption.
   + eapply congruence;eassumption.
 - induction 1;[apply include_present;assumption|apply Linked.sym;assumption|eapply Linked.trans;eassumption].
Qed.
Theorem sound Γ B m n : path Γ B m n -> ctx_equiv FPL Γ m n B.
Proof. intro P;apply Linked.sound,least_congruence,P. Qed.
Print Assumptions contexts.
Print Assumptions least_congruence.
