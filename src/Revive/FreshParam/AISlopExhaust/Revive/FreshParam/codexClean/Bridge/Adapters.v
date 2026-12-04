(* Polarity-directed coercions between the ordinary and explicit-case
   presentations. An inbound universal always discards its caller's tag.
   Calling an explicit-case universal always allocates a new private case. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate Derived.
Import ListNotations.

Definition viewV tagged A := if tagged : bool then trV A else A.
(* the body of ∃X. A in each presentation *)
Definition exBody tagged A := if tagged : bool then exTy (trV A) else A.
Definition viewC tagged B := if tagged : bool then trC B else B.
Definition introV tagged m := if tagged : bool then TLamV (Lam (TCase (var_vty 0)) m) else TLamV m.
Definition elimV introduced called m :=
 let r := if introduced : bool then unscoped.shift else id in
 if called : bool then
   New (var_vty 0) (App (TAppV (ren_cm unscoped.shift id (fun i => S (r i)) m) (var_vty 0)) (var_vl 0))
 else TAppV (ren_cm unscoped.shift id r m) (var_vty 0).

(* the explicit-case package of contents x (a value under λσ), and the ordinary one *)
Definition tagged_pack A x := VPack (ren_vty (up_ren unscoped.shift) id (exTy (trV A))) (var_vty 0)
  (VThunk (Lam (TCase (var_vty 0)) (ret (trV A) x))).
Definition plain_pack A x := VPack (ren_vty (up_ren unscoped.shift) id A) (var_vty 0) x.

(* value adapters are in continuation form; C is the continuation's type *)
Fixpoint adaptV (src dst : bool) A v (C : cty) k := match A with
 | TProd X Y => RecProd v (adaptV src dst X (var_vl 1) C (adaptV src dst Y (var_vl 1) C
       (subst_cm var_vty var_cty
         (scons (VPair (var_vl 1) (var_vl 0)) (fun n => var_vl (S (S (S (S n)))))) k)))
 | TU B => vsubst1 k (VThunk (adaptC src dst B (Force v)))
 | TEx A1 =>
     (* unpack v as ⟨X, p⟩; in the body X = var_vty 0 and p = var_vl 0 *)
     Unpack (exBody src A1) C v
       (match src, dst with
        | true, true =>
            (* explicit to explicit: the wrapper's lazy repack, a fresh case at each force *)
            subst_cm var_vty var_cty
              (scons (VPack (ren_vty (up_ren unscoped.shift) id (exTy (trV A1))) (var_vty 0)
                        (VThunk (Lam (TCase (var_vty 0)) (New (var_vty 0)
                           (bind (trV A1) (FTy (trV A1)) (App (Force (var_vl 2)) (var_vl 0))
                                 (adaptV true true A1 (var_vl 0) (FTy (trV A1)) (ret (trV A1) (var_vl 0))))))))
                     (fun n => var_vl (S n)))
              (ren_cm unscoped.shift id id k)
        | true, false =>
            (* explicit to ordinary: allocate a case and run the package now *)
            New (var_vty 0)
              (bind (trV A1) (ren_cty unscoped.shift id C) (App (Force (var_vl 1)) (var_vl 0))
                 (adaptV true false A1 (var_vl 0) (ren_cty unscoped.shift id C)
                    (subst_cm var_vty var_cty
                       (scons (plain_pack A1 (var_vl 0)) (fun n => var_vl (S (S (S (S n))))))
                       (ren_cm unscoped.shift id id k))))
        | false, d =>
            (* from ordinary contents; an explicit package discards its caller's case *)
            adaptV false d A1 (var_vl 0) (ren_cty unscoped.shift id C)
              (subst_cm var_vty var_cty
                 (scons (if d then tagged_pack A1 (var_vl 1) else plain_pack A1 (var_vl 0))
                        (fun n => var_vl (S (S n))))
                 (ren_cm unscoped.shift id id k))
        end)
 | _ => vsubst1 k v
 end
with adaptC (src dst : bool) B m := match B with
 | TArr A C => Lam (viewV dst A) (adaptV dst src A (var_vl 0)
      (viewC dst C) (adaptC src dst C (App (ren_cm id id (fun i => S (S i)) m) (var_vl 0))))
 | TAllV C => introV dst (adaptC src dst C (elimV dst src m))
 | TAllC C => TLamC (adaptC src dst C (TAppC (ren_cm id unscoped.shift id m) (var_cty 0)))
 | _ => m
 end.

Lemma old_wrapper :
 (forall A v C k, adaptV true true A v C k = Wv A v C k) /\
 (forall B m, adaptC true true B m = Wc B m).
Proof. apply vty_cty_ind; intros; cbn; congruence || now repeat match goal with H : forall _, _ |- _ => rewrite H end. Qed.

Lemma viewV_ex d A : viewV d (TEx A) = TEx (exBody d A).
Proof. destruct d; reflexivity. Qed.

(* substituting a repacked value for the continuation's variable, under unpack's binders *)
Lemma repack_typed S Γ Δ k B T P j :
  FPL ∣ S ∣ T :: Γ ⊢c k : B ->
  FPL ∣ shiftV S ∣ Δ ⊢v P : ren_vty shift id T ->
  (forall n X, nth_error Γ n = Some X -> nth_error Δ (j + n) = Some (ren_vty shift id X)) ->
  FPL ∣ shiftV S ∣ Δ ⊢c subst_cm var_vty var_cty (scons P (fun n => var_vl (j + n))) (ren_cm shift id id k)
    : ren_cty shift id B.
Proof.
  intros Hk HP HΓ.
  pose proof (proj2 (typed_ren FPL) _ _ _ _ Hk shift id id (ren_vty shift id T :: shiftV Γ)) as Hr.
  eapply typed_csubst; [| apply Hr; intros [|x]; cbn; [reflexivity | unfold shiftV; rewrite nth_error_map; reflexivity]].
  intros [|x] X Hx; cbn in Hx; [injection Hx as <-; exact HP |].
  constructor. unfold shiftV in Hx. rewrite nth_error_map in Hx.
  destruct (nth_error Γ x) eqn:E; [injection Hx as <-; apply HΓ; exact E | discriminate].
Qed.

Lemma viewV_pair d A A' : viewV d (TProd A A') = TProd (viewV d A) (viewV d A').
Proof. destruct d;reflexivity. Qed.
Lemma viewV_thunk d B : viewV d (TU B) = TU (viewC d B).
Proof. destruct d;reflexivity. Qed.
Lemma viewC_arr d A B : viewC d (TArr A B) = TArr (viewV d A) (viewC d B).
Proof. destruct d;reflexivity. Qed.
Lemma viewC_allC d B : viewC d (TAllC B) = TAllC (viewC d B).
Proof. destruct d;reflexivity. Qed.

Definition inner_env (tag : bool) Γ := if tag then TCase (var_vty 0) :: shiftV Γ else shiftV Γ.
Lemma intro_typed tag S Γ B m : FPL ∣ shiftV S ∣ inner_env tag Γ ⊢c m : viewC tag B ->
 FPL ∣ S ∣ Γ ⊢c introV tag m : viewC tag (TAllV B).
Proof. intros H;destruct tag;cbn in *; repeat constructor; auto. Qed.
Lemma elim_typed added called S Γ B m : FPL ∣ S ∣ Γ ⊢c m : viewC called (TAllV B) ->
 FPL ∣ shiftV S ∣ inner_env added Γ ⊢c elimV added called m : viewC called B.
Proof.
 intros HM. destruct called.
 - change (FPL ∣ S ∣ Γ ⊢c m : TAllV (TArr (TCase (var_vty 0)) (trC B))) in HM.
   destruct added; cbn [elimV inner_env viewC].
   all: eapply T_New; [reflexivity|].
   all: eapply (T_App _ _ _ _ _ (TCase (var_vty 0))); [|apply T_Var; reflexivity].
   all: rewrite <-(vinst_ren_up (trC B));
   change (TArr (TCase (var_vty 0)) (vinst (ren_cty (up_ren shift) id (trC B)) (var_vty 0)))
      with (vinst (TArr (TCase (var_vty 0)) (ren_cty (up_ren shift) id (trC B))) (var_vty 0));
   eapply T_TAppV; [exact I|].
   all: eapply (proj2 (typed_ren FPL) _ _ _ _ HM shift id); intros i;cbn;unfold shiftV;now rewrite nth_error_map.
 - change (FPL ∣ S ∣ Γ ⊢c m : TAllV B) in HM.
   destruct added;cbn [elimV inner_env viewC]; rewrite <-(vinst_ren_up B).
   all: eapply T_TAppV; [exact I|]. 
   all: eapply (proj2 (typed_ren FPL) _ _ _ _ HM shift id);intros i;cbn;unfold shiftV;now rewrite nth_error_map.
Qed.

Lemma adapters_typed :
 (forall A src dst S Γ v k B, plV A = true ->
   FPL ∣ S ∣ Γ ⊢v v : viewV src A -> FPL ∣ S ∣ viewV dst A :: Γ ⊢c k : B ->
   FPL ∣ S ∣ Γ ⊢c adaptV src dst A v B k : B) /\
 (forall B src dst S Γ m, plC B = true ->
   FPL ∣ S ∣ Γ ⊢c m : viewC src B -> FPL ∣ S ∣ Γ ⊢c adaptC src dst B m : viewC dst B).
Proof.
 apply vty_cty_ind; intros; cbn [adaptV adaptC] in *;
 rewrite ?viewV_pair, ?viewV_thunk, ?viewC_arr, ?viewC_allC in *; cbn [plV plC] in *; try discriminate.
 - destruct src,dst; eapply typed_vsubst1; eassumption.
 - destruct src,dst; eapply typed_vsubst1; eassumption.
 - apply Bool.andb_true_iff in H1 as [HA HB]. eapply T_RecProd; [eassumption|].
   eapply H;[exact HA|constructor;reflexivity|]. eapply H0;[exact HB|constructor;reflexivity|].
   eapply typed_csubst;[|eassumption]. intros [|i] A0 E;cbn in E;[injection E as <-;constructor;constructor;reflexivity|constructor;exact E].
 - eapply typed_vsubst1; [eassumption|]. apply T_Thunk. eapply H;[assumption|econstructor;eassumption].
 - (* ∃ *) rename v into A1, H into IH, v0 into v, H0 into HA, H1 into Hv, H2 into Hk.
   rewrite viewV_ex in Hv, Hk. destruct src, dst.
   + change (FPL ∣ S ∣ Γ ⊢c adaptV true true (TEx A1) v B k : B). rewrite (proj1 old_wrapper).
     apply (proj1 W_typed); assumption.
   + apply T_Unpack with (A := exTy (trV A1)); [exact I | exact Hv |].
     apply T_New; [reflexivity|]. apply T_Bind; [exact I | exact I | |].
     * apply (T_App _ _ _ _ _ (TCase (var_vty 0))); [constructor; constructor; reflexivity | constructor; reflexivity].
     * eapply IH; [exact HA | constructor; reflexivity |].
       eapply (repack_typed _ _ _ _ _ _ _ 4); [exact Hk | |].
       -- unfold plain_pack. apply T_Pack; [exact I|]. rewrite einst_ren_up. constructor. reflexivity.
       -- intros n X E. cbn. unfold shiftV. rewrite nth_error_map, E. reflexivity.
   + apply T_Unpack with (A := A1); [exact I | exact Hv |].
     eapply IH; [exact HA | constructor; reflexivity |].
     eapply (repack_typed _ _ _ _ _ _ _ 2); [exact Hk | |].
     -- unfold tagged_pack. apply T_Pack; [exact I|]. rewrite einst_ren_up.
        apply T_Thunk. apply T_Lam; [exact I|]. apply T_Ret; [exact I|]. constructor. reflexivity.
     -- intros n X E. cbn. unfold shiftV. rewrite nth_error_map, E. reflexivity.
   + apply T_Unpack with (A := A1); [exact I | exact Hv |].
     eapply IH; [exact HA | constructor; reflexivity |].
     eapply (repack_typed _ _ _ _ _ _ _ 2); [exact Hk | |].
     -- unfold plain_pack. apply T_Pack; [exact I|]. rewrite einst_ren_up. constructor. reflexivity.
     -- intros n X E. cbn. unfold shiftV. rewrite nth_error_map, E. reflexivity.
 - destruct src,dst;assumption.
 - destruct src,dst;assumption.
 - apply Bool.andb_true_iff in H1 as [HA HB]. apply T_Lam;[exact I|].
   eapply H;[exact HA|constructor;reflexivity|]. eapply H0;[exact HB|].
   eapply T_App;[|constructor;reflexivity]. eapply typed_cren; [reflexivity|eassumption].
 - eapply intro_typed. eapply H; [assumption|]. apply elim_typed;assumption.
 - constructor. eapply H;[assumption|]. rewrite <-(cinst_ren_up (viewC src c)). eapply T_TAppC;[exact I|].
   eapply (proj2 (typed_ren FPL) _ _ _ _ H1 id shift);intros i;unfold shiftC; now rewrite nth_error_map.
Qed.
Print Assumptions adapters_typed.
