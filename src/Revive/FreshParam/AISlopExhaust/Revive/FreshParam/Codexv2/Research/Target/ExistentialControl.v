(* The same two module implementations can be separated if installation
   reuses an existing case. The distinguishing client ignores the methods. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv OblTests.
From Revive.FreshParam.Codexv2.Research.Target Require Import Existential.
Import ListNotations.

Definition old_keys := [TCase(carrier false);TCase(carrier true)].
Definition saved_key (d:bool) := var_vl (if d then 1 else 0).
Definition with_old_key d := TLamC(Lam (client interface)
 (App (App (TAppV (Force(var_vl 0)) (ren_vty id shift (carrier d)))
           (ren_vl id shift shift (saved_key d)))
      (ren_vl id shift shift (implementation d)))).
Definition with_fresh_key d := pack interface (carrier d) (implementation d).

Definition test_old := VThunk (TLamV (Lam (TCase(var_vty 0)) (Lam interface
 (RecOSum (var_vl 1) (VInj (var_vl 3) VTru) (Halt VTru) (Halt VFls))))).
Definition probe := CNew (carrier true) (CNew (carrier false)
 (CAppL (CTAppC CHole TObs) test_old)).

Lemma key_typed d : FPL ∣ [] ∣ old_keys ⊢v saved_key d:TCase(carrier d).
Proof. destruct d;apply T_Var;reflexivity. Qed.
Lemma old_pack_typed d : FPL ∣ [] ∣ old_keys ⊢c with_old_key d:exists_type interface.
Proof.
 apply T_TLamC,T_Lam;[exact I|].
 eapply (T_App _ _ _ _ _ (ren_vty id shift (fields interface (carrier d)))).
 - eapply T_App with (A:=TCase(ren_vty id shift (carrier d))).
   + eapply (T_TAppV _ _ _ _ (TArr (TCase (var_vty 0)) (TArr (ren_vty id shift interface) (var_cty 0))));[exact I|apply T_Force,T_Var;reflexivity].
   + destruct d;apply T_Var;reflexivity.
 - destruct d;change (ren_vl id shift shift (implementation true)) with (implementation true) ||
     change (ren_vl id shift shift (implementation false)) with (implementation false);apply typed_implementation.
Qed.
Lemma old_test_typed : FPL ∣ [] ∣ old_keys ⊢v test_old:subst_vty var_vty (scons TObs var_cty) (client interface).
Proof.
 apply T_Thunk,T_TLamV,T_Lam;[exact I|apply T_Lam;[exact I|]].
 eapply T_RecOSum with (A:=var_vty 0);[reflexivity|apply T_Var;reflexivity| |apply T_Halt,T_True|apply T_Halt,T_False].
 eapply T_Inj with (A:=TBool);[reflexivity|apply T_Var;reflexivity|apply T_True].
Qed.
Lemma probe_typed : FPL ∣ old_keys ⊢ exists_type interface ⇝c probe:[] ⊢ TObs.
Proof.
 apply CT_New;[reflexivity|apply CT_New;[reflexivity|]].
 eapply CT_AppL;[|exact old_test_typed].
 eapply (CT_TAppC _ _ _ CHole TObs _ (TArr (client interface) (var_cty 0)));[exact I|constructor].
Qed.
Theorem distinguishing_runs :
 steps [] (cplug probe (with_old_key true)) [carrier true;carrier false] (Halt VTru) /\
 steps [] (cplug probe (with_old_key false)) [carrier true;carrier false] (Halt VFls).
Proof. split;unfold probe,test_old,with_old_key,saved_key,carrier,implementation,reader,state,interface;run. Qed.
Theorem old_keys_distinguish : ~ ctx_equiv FPL old_keys (with_old_key true) (with_old_key false) (exists_type interface).
Proof.
 intros [_ [_ E]];destruct (E probe probe_typed) as [All _];destruct distinguishing_runs as [X Y].
 assert (R:halts (cplug probe (with_old_key false)) VTru) by (apply (proj1 (All VTru));eexists;exact X).
 discriminate (halts_det _ _ _ R (ex_intro _ _ Y)).
Qed.
Theorem fresh_runs :
 steps [] (cplug probe (with_fresh_key true)) [carrier true;carrier false;carrier true] (Halt VFls) /\
 steps [] (cplug probe (with_fresh_key false)) [carrier true;carrier false;carrier false] (Halt VFls).
Proof. split;unfold probe,test_old,with_fresh_key,pack,send,PayloadSyntax.consume,PayloadSyntax.application,carrier,implementation,reader,state,interface;run. Qed.
Theorem fresh_keys_protect : ctx_equiv FPL old_keys (with_fresh_key true) (with_fresh_key false) (exists_type interface).
Proof. apply boolean_and_pair. Qed.
Print Assumptions old_keys_distinguish.
Print Assumptions fresh_keys_protect.
