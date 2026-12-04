(* A module parameter is an ordinary value, a thunk of its curried source
   program. Its native client converts the free variables and result at the
   public interface. This file compares that single client with the paper. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import RealizerTest CloseApply Stacks Hoist
 ContextPath PathAbstraction FreeSlots AdapterSubstitution WrapperSubst OpenAdapters
 Reentry OpenCharacterization Adapters.
From Revive.FreshParam.Codexv2.Research.Boundary Require Kernel Fusion Environments.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Literal.
Import ListNotations.

Definition body G B := cross_program false true G B (apply_args G (Force (var_vl 0))).
Definition client G B := Lam (TU (abstract_type G B)) (RealizerTest.abstract (map trV G) (body G B)).
Definition load G B m := App (client G B) (VThunk (RealizerTest.abstract G m)).
Definition publish G B m := apply_args (map trV G) (load G B m).

Lemma signature G : forall B,abstract_type (map trV G) (trC B)=trC (abstract_type G B).
Proof. induction G as [|A G IH];intro B;[reflexivity|apply (IH (TArr A B))]. Qed.

Lemma curry_typed G : forall K B m,FPL ∣ [] ∣ G++K ⊢c m:B ->
 FPL ∣ [] ∣ K ⊢c RealizerTest.abstract G m:abstract_type G B.
Proof. induction G;intros K B m T;[exact T|apply IHG,T_Lam;[exact I|exact T]]. Qed.

Lemma client_typed G B : Forall (fun A=>plV A=true) G -> plC B=true ->
 FPL ∣ [] ∣ [] ⊢c client G B:TArr (TU (abstract_type G B)) (trC (abstract_type G B)).
Proof.
 intros PG PB;apply T_Lam;[exact I|]. rewrite -signature;apply curry_typed.
 unfold body,cross_program.
 eapply (adapted_variables_typed G false true [] [] [TU (abstract_type G B)]);[|exact PG].
 cbn [app];rewrite plain_map. apply (proj2 adapters_typed B false true);[exact PB|].
 apply apply_args_typed,T_Force,T_Var;reflexivity.
Qed.

Lemma loaded G B m : Literal.pureG G -> G ⊢PLc m:B ->
 FPL ∣ [] ∣ [] ⊢c load G B m:trC (abstract_type G B).
Proof.
 intros PG M;eapply T_App;[apply client_typed;[apply Literal.pure_members,PG|
 exact (proj2 Literal.type_of_source _ _ _ _ M PG)]|].
 apply T_Thunk,curry_typed;rewrite app_nil_r;apply (proj2 Literal.use_source),M.
Qed.

Lemma apply_closed G B f : FPL ∣ [] ∣ [] ⊢c f:abstract_type G B ->
 FPL ∣ [] ∣ G ⊢c apply_args G f:B.
Proof. intro H;pose proof (apply_args_typed G [] B f H) as T;now rewrite app_nil_r in T. Qed.

Lemma publish_typed G B m : Literal.pureG G -> G ⊢PLc m:B ->
 FPL ∣ [] ∣ map trV G ⊢c publish G B m:trC B.
Proof.
 intros PG M;unfold publish;apply apply_closed;rewrite signature;apply loaded;assumption.
Qed.

Lemma frames n v : framed_sub n (terms_under n (install v)).
Proof. induction n;[apply install_framed|exact (framed_under n _ term IHn)]. Qed.

Lemma terms_fixed n z : fixes_types z -> fixes_types (terms_under n z).
Proof. intro Z;induction n;[exact Z|exact (fixes_under _ term IHn)]. Qed.

Lemma curry_sub G z : fixes_types z -> forall m,
 comp z (RealizerTest.abstract G m)=RealizerTest.abstract G (comp (terms_under (length G) z) m).
Proof.
 intro Z;induction G as [|A G IH];intro m;[reflexivity|].
 cbn [length RealizerTest.abstract terms_under]. rewrite IH.
 set (u:=terms_under (length G) z).
 change (RealizerTest.abstract G (Lam (subst_vty (tv u) (WrapperSubst.tc u) A) (comp (lift_slot term u) m))
       = RealizerTest.abstract G (Lam A (comp (lift_slot term u) m))). unfold u.
 rewrite (fixed_vty (terms_under (length G) z) A);[reflexivity|].
 apply terms_fixed,Z.
Qed.

Lemma opened G B m : pure_steps (publish G B m)
 (cross_program false true G B (apply_args G (Force (VThunk (RealizerTest.abstract G m))))).
Proof.
 unfold publish,load,client.
 eapply pure_comp;[apply args_steps; eapply PS_cons;[intro;apply S_Beta|constructor]|].
 change (pure_steps (apply_args (map trV G)
   (comp (install (VThunk (RealizerTest.abstract G m))) (RealizerTest.abstract (map trV G) (body G B))))
   (cross_program false true G B (apply_args G (Force (VThunk (RealizerTest.abstract G m)))))).
 rewrite (curry_sub (map trV G) (install (VThunk (RealizerTest.abstract G m))) ltac:(split;reflexivity)) length_map.
 unfold body;rewrite (crossed_sub (length G) G false true B _ _ ltac:(lia) (frames _ _)).
 rewrite args_sub;apply opened_term.
Qed.

Theorem paper G B m : Literal.pureG G -> G ⊢PLc m:B ->
 ctx_equiv FPL (map trV G) (publish G B m) (WG G B (trc m)) (trC B).
Proof.
 intros PG M;pose proof (Literal.pure_members _ PG) as P.
 pose proof (proj2 Literal.type_of_source _ _ _ _ M PG) as T.
 eapply ctx_equiv_trans;[apply Kernel.sound,Fusion.evaluate;[apply publish_typed;assumption|apply opened]|].
 eapply ctx_equiv_trans;[|apply wrapped_is_open_boundary;assumption].
 apply (cross_congruence false true G B _ _ P T);rewrite plain_map.
 apply Kernel.sound,Fusion.evaluate;[|exact (reopened 0 0 G m)].
 apply apply_closed,T_Force,T_Thunk,curry_typed.
 rewrite app_nil_r;apply (proj2 Literal.use_source),M.
Qed.

Print Assumptions paper.
