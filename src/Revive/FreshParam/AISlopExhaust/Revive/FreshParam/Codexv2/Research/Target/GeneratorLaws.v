(* The free allocator has ordinary PL dictionary inhabitants. One concrete
   allocator always returns a dictionary and hence discards unused names.
   Its two methods signal error. Native hit on its output is observably false. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules OblTests Erase.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra.
Import ListNotations.
Definition forged := VPair (VThunk Err) (VThunk Err).
Definition forged_gen := value schematic (VThunk (TLamV (ret (methods (var_vty 0)) forged))).
Lemma forged_gen_typed : [] ⊢PLv forged_gen : abstract_generator.
Proof.
 set (D:=TProd (TU(TArr (var_vty 0) (FTy(var_vty 1)))) (TU(TArr (var_vty 1) (optional(var_vty 0))))).
 change ([] ⊢PLv VThunk(TLamV(ret D forged)):TU(TAllV(FTy D))).
 constructor;constructor;apply T_Ret;[reflexivity|]. repeat constructor.
Qed.

(* This is the generated constructor, parameterized by its allocator and
   the type annotations that the earlier typed elaboration supplies. *)
Definition allocate g A B D body := bind D B (TAppV (Force g) A) body.
Definition ignore body := ren_cm id id shift body.
Lemma retired L A B D body : steps L (allocate forged_gen A B D body) L (vsubst1 body forged).
Proof.
 unfold allocate,forged_gen,bind,ret. do 6 (eapply St_step;[solve [repeat econstructor]|cbn]). unfold vsubst1. cbn [subst_cm subst_vl]. asimpl. apply St_refl.
Qed.
Theorem forged_weakening L A B D m : steps L (allocate forged_gen A B D (ignore m)) L m.
Proof. assert (E:vsubst1 (ignore m) forged=m). { unfold vsubst1,ignore;rewrite renSubst_cm;apply idSubst_cm;reflexivity. } rewrite <-E at 2; apply retired. Qed.
Definition body := dispatch TBool TObs (var_vl 0) (pack (var_vl 0) VTru) (Halt VTru) (Halt VFls).
Definition allocated_test := allocate forged_gen TBool TObs (typeV schematic (methods TBool)) (comp schematic body).
Lemma native_hit : halts (New TBool (RecOSum (var_vl 0) (VInj (var_vl 0) VTru) (Halt VTru)(Halt VFls))) VTru.
Proof. exists [TBool];run. Qed.
Lemma pure_failure : errs allocated_test.
Proof. exists [];unfold allocated_test. eapply steps_trans;[apply retired|]. unfold body,dispatch,dispatch0,pack,bind,forged;run. Qed.
Definition native_test := New TBool (RecOSum (var_vl 0) (VInj (var_vl 0) VTru) (Halt VTru)(Halt VFls)).
Definition marked_test := generate (var_vl 0) TBool TObs body.
Lemma exact_elaboration : lowerC (compiler_env []) native_test marked_test.
Proof. apply lc_new,lc_case;repeat constructor. Qed.
Definition run_generated g := vsubst1 (comp schematic marked_test) g.
Lemma same_generated : run_generated forged_gen=allocated_test. Proof. reflexivity. Qed.
Lemma checked_open : [abstract_generator] ⊢PLc comp schematic marked_test:TObs.
Proof. tc. Qed.
Lemma checked_instance : [] ⊢PLc run_generated forged_gen : TObs.
Proof. eapply typed_vsubst1;[exact checked_open|exact forged_gen_typed]. Qed.
Definition obeys_weakening g := forall L A B D m, steps L (allocate g A B D (ignore m)) L m.
Lemma failure_separates : ~ ctx_equiv PL [] (run_generated forged_gen) (Halt VTru) TObs.
Proof. intros [_ [_ E]]. pose proof (proj1 (proj2 (E CHole (CT_Hole PL [] TObs))) ltac:(exact pure_failure)) as Bad.
 destruct Bad as [s Bad];cbn in Bad;inversion Bad;subst;match goal with H:step _ (Halt _) _ _ |- _ => inversion H end.
Qed.
From Revive.FreshParam Require Import Adequacy.
Theorem weakening_does_not_imply_allocated_hit :
 ~ (forall g, [] ⊢PLv g:abstract_generator -> obeys_weakening g ->
      [] ⨾ [] ⨾ [] ⊩ PEqC TObs (run_generated g) (Halt VTru)).
Proof. intro H. apply failure_separates. apply Adequacy.adequacy;[exact checked_instance|repeat constructor|].
 apply H;[exact forged_gen_typed|exact forged_weakening]. Qed.
Print Assumptions weakening_does_not_imply_allocated_hit.
