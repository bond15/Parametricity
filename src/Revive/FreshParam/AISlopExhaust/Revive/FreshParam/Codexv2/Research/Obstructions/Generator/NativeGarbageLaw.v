(* The actual two-method implementation validates every typed instance
   of the discard equation in the native kernel. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules CtxEquiv Translate.
From Revive.FreshParam.Codex.Bridge Require Import Algebra NativeAlgebra Stacks.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Congruence.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require GarbageLaw.
Import ListNotations.
Local Notation wk := (ren_cm id id unscoped.shift).

Lemma factory_prefix X B m : pure_steps (generate native X B m) (create_key X (VThunk (Lam (methods X) m))).
Proof.
 change (pure_steps (App (TAppC (TAppV (Force (VThunk (TLamV (factory (var_vty 0))))) X) B)
     (VThunk (Lam (methods X) m))) (create_key X (VThunk (Lam (methods X) m)))).
 econstructor;[intro;apply S_App,S_AppC,S_AppV,S_Force|].
 econstructor;[intro;apply S_App,S_AppC,S_BetaV|]. unfold tsubstV;rewrite factory_sub;cbn [subst_vty].
 econstructor;[intro;apply S_App,S_BetaC|]. rewrite specialize_factory.
 econstructor;[intro;apply S_Beta|]. rewrite open_reply;constructor.
Qed.
Lemma constant_result X m : pure_steps
 (App (Force (ren_vl id id unscoped.shift (VThunk (Lam (methods X) (wk m))))) (key X (var_vl 0))) (wk m).
Proof.
 econstructor;[intro;apply S_App,S_Force|]. econstructor;[intro;apply S_Beta|].
 change (pure_steps (subst_cm var_vty var_cty (scons (key X (var_vl 0)) var_vl)
  (ren_cm id id (up_ren unscoped.shift) (wk m))) (wk m)).
 rewrite renRen_cm renSubst_cm. match goal with |- pure_steps ?u (wk m) => replace u with (wk m) end.
 - constructor.
 - rewrite rinstInst'_cm;apply ext_cm;reflexivity.
Qed.
Lemma pure_typed G m n : pure_steps m n -> forall B,FPL ∣ [] ∣ G ⊢c m:B -> FPL ∣ [] ∣ G ⊢c n:B.
Proof. induction 1;intros;[assumption|apply IHpure_steps;eapply preservation;[apply (H [])|eassumption]]. Qed.
Theorem native_discard G X B m : FPL ∣ [] ∣ G ⊢c m:B ->
 equation G B (GarbageLaw.invoke dynamic X B native (wk m)) m.
Proof.
 intro M.
 change (equation G B (generate native X B (wk m)) m).
 assert (GT:FPL ∣ [] ∣ G ⊢c generate native X B (wk m):B).
 { apply generate_typed;[apply native_typed|apply typed_cwk,M]. }
 pose proof (factory_prefix X B (wk m)) as P.
 assert (KT:FPL ∣ [] ∣ G ⊢c create_key X (VThunk (Lam (methods X) (wk m))):B).
 { eapply pure_typed;[exact P|exact GT]. }
 eapply transitivity_rule;[apply lred;[exact GT|exact KT|exact P]|].
 eapply transitivity_rule;[eapply (context_rule _ _ _ _ (CNew X CHole))|].
 - inversion KT;subst;eapply lred;[eassumption|apply typed_cwk,M|apply constant_result].
 - apply CT_New;[reflexivity|constructor].
 - apply equation_rule;[apply T_New;[reflexivity|apply typed_cwk,M]|exact M|apply drop].
Qed.
Print Assumptions native_discard.
