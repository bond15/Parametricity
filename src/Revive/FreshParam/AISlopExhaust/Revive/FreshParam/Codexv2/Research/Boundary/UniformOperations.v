(* Ordinary templates for the generic injection and case-split operations.
   Each free variable of a template is an explicit argument. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived Safety.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra NativeAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import ProgramTemplates UniformContexts.
Import ListNotations.

Definition args2 x y := scons x (scons y var_vl).
Definition args4 x y z w := scons x (scons y (scons z (scons w var_vl))).
Lemma args2_slot G A D x y u v : val_eq G A x y -> val_eq G D u v -> slots G [A;D] (args2 x u) (args2 y v).
Proof. intros X U [|[|i]] C K;cbn in K;try (injection K as <-;assumption);destruct i;discriminate. Qed.
Lemma args4_slot G A B C D a a' b b' c c' d d' :
 val_eq G A a a' -> val_eq G B b b' -> val_eq G C c c' -> val_eq G D d d' ->
 slots G [A;B;C;D] (args4 a b c d) (args4 a' b' c' d').
Proof. intros ? ? ? ? [|[|[|[|i]]]] U K;cbn in K;try(injection K as <-;assumption);destruct i;discriminate. Qed.

Lemma pack_congruence G X s t x y : val_eq G (methods X) s t -> val_eq G X x y ->
 val_eq G payload (pack s x) (pack t y).
Proof.
 intros S V. pose (k:=pack (var_vl 0) (var_vl 1)).
 pose proof (template G [methods X; X] (args2 s x) (args2 t y) k payload) as H.
 unfold k in H;rewrite !pack_sub in H;cbn [subst_vl args2 scons] in H. apply H.
 - eapply pack_typed;apply T_Var;reflexivity.
 - apply ordinary_pack;exact I.
 - apply ordinary_pack;[exact (left_ordinary S)|exact (left_ordinary V)].
 - apply ordinary_pack;[exact (right_ordinary S)|exact (right_ordinary V)].
 - intros [|[|i]] K;cbn in K;try lia;reflexivity.
 - apply args2_slot;assumption.
Qed.

Lemma dispatch_values_typed G X B s p yes no :
 [] ∣ G ⊢FPLv s:methods X -> [] ∣ G ⊢FPLv p:payload ->
 [] ∣ G ⊢FPLv yes:TU (TArr X B) -> [] ∣ G ⊢FPLv no:TU B ->
 [] ∣ G ⊢FPLc dispatch0 B s p yes no:B.
Proof.
 intros S P Y N. eapply T_RecProd;[exact S|]. apply T_Bind;[exact I|exact I| |].
 - apply T_Force. eapply wkV; [reflexivity|exact P].
 - eapply T_App; [|eapply wkV;[reflexivity|exact N]].
   eapply T_App; [|eapply wkV;[reflexivity|exact Y]].
   rewrite <-(option_inst X B). apply T_TAppC;[exact I|].
   eapply T_App;[apply T_Force,T_Var;reflexivity|apply T_Var;reflexivity].
Qed.
Lemma dispatch_values_ordinary B s p y n : ordinaryV s -> ordinaryV p -> ordinaryV y -> ordinaryV n ->
 ordinaryC (dispatch0 B s p y n).
Proof. cbn;intros;repeat split;auto;apply (proj1 ordinary_ren);assumption. Qed.
Lemma match_congruence G X B s s' p p' y y' n n' :
 val_eq G (methods X) s s' -> val_eq G payload p p' ->
 val_eq G (TU (TArr X B)) y y' -> val_eq G (TU B) n n' ->
 comp_eq G B (dispatch0 B s p y n) (dispatch0 B s' p' y' n').
Proof.
 intros S P Y N. pose (k:=VThunk (dispatch0 B (var_vl 0) (var_vl 1) (var_vl 2) (var_vl 3))).
 pose proof (template G [methods X;payload;TU (TArr X B);TU B] (args4 s p y n) (args4 s' p' y' n') k (TU B)) as H.
 unfold k in H;cbn [subst_vl] in H;rewrite !dispatch0_sub,!subst_id_cty in H;cbn [subst_vl args4 scons] in H. apply H.
 - apply T_Thunk;eapply dispatch_values_typed;apply T_Var;reflexivity.
 - apply dispatch_values_ordinary;exact I.
 - apply dispatch_values_ordinary;apply left_ordinary in S,P,Y,N;assumption.
 - apply dispatch_values_ordinary;apply right_ordinary in S,P,Y,N;assumption.
 - intros [|[|[|[|i]]]] K;cbn in K;try lia;reflexivity.
 - apply args4_slot;assumption.
Qed.
Print Assumptions match_congruence.
