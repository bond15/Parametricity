(* The translation ⟦−⟧ from L_PL to L_FPL, and the wrapping W.
     ⟦∀X. B̲⟧ = ∀X. Case X → ⟦B̲⟧            (every other type former is mapped to itself)
     ⟦ΛX. M⟧ = ΛX. λσ:Case X. ⟦M⟧             (σ unused)
     ⟦M[A]⟧  = new_⟦A⟧ σ. ⟦M⟧[⟦A⟧] σ          (every type application gets a fresh case)
     ⟦∃X. A⟧ = ∃X. U(Case X → F⟦A⟧)           (F A = ∀Y̲. U(A → Y̲) → Y̲, Derived.FTy)
     ⟦pack⟨A', V⟩⟧ = pack⟨⟦A'⟧, thunk (λσ:Case ⟦A'⟧. ret ⟦V⟧)⟩            (σ unused)
     ⟦unpack V as ⟨X, x⟩ in M⟧ = unpack ⟦V⟧ as ⟨X, p⟩ in new_X σ. x ← (force p) σ; ⟦M⟧
                                               (the unpacker allocates a fresh case)
   W is indexed by PL types and acts on FPL terms of the translated type. There are no
   complex values, so wrapping a value is written in continuation form, with the
   continuation's type C̲ (needed to annotate unpack):
     Wv A V C̲ K  =  K[W_A(V)/x]        Wc B̲ M  =  W_B̲(M)
     W_{A × A'}(V) = rec_× V {x, y. (W_A x, W_A' y)}     W_{U B̲}(V) = thunk (W_B̲ (force V))
     W_{A → B̲}(M) = λx. W_B̲ (M (W_A x))                 W_{∀X̲. B̲}(M) = ΛX̲. W_B̲ (M[X̲])
     W_{∀X. B̲}(M) = ΛX. λσ:Case X. W_B̲ (new_X σ'. M[X] σ')         (σ unused, σ' fresh)
     W_{∃X. A}(V) = unpack V as ⟨X, p⟩ in
                      pack⟨X, thunk (λσ:Case X. new_X σ'. x ← (force p) σ'; ret (W_A x))⟩
                                                                  (σ unused, σ' fresh)
   and W_{Γ ⊢ B̲}(M) wraps the result with W_B̲ and every free term variable with its type. *)

From Stdlib Require Import List PeanoNat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export Safety.
From Revive.FreshParam Require Import Derived.
Import ListNotations.

(* ⟦∃X. A⟧ = ∃X. U(Case X → F⟦A⟧), with F Church-encoded (Derived.FTy); the body of the ∃ *)
Definition exTy (A : vty) : vty := TU (TArr (TCase (var_vty 0)) (FTy A)).
Arguments exTy : simpl never.
Arguments FTy : simpl never.

(* ---------- Types ---------- *)

Fixpoint trV (A : vty) : vty :=
  match A with
  | var_vty n => var_vty n
  | TBool => TBool
  | TProd A A' => TProd (trV A) (trV A')
  | TU B => TU (trC B)
  | TCase A => TCase (trV A)
  | TOSum => TOSum
  | TEx A => TEx (exTy (trV A))
  end
with trC (B : cty) : cty :=
  match B with
  | var_cty n => var_cty n
  | TObs => TObs
  | TArr A B => TArr (trV A) (trC B)
  | TAllV B => TAllV (TArr (TCase (var_vty 0)) (trC B))
  | TAllC B => TAllC (trC B)
  end.

Lemma FTy_ren ξv ξc A : ren_cty ξv ξc (FTy A) = FTy (ren_vty ξv ξc A).
Proof.
  unfold FTy. cbn. unfold_ups. do 4 f_equal.
  rewrite !renRen_vty. apply extRen_vty; reflexivity.
Qed.

Lemma FTy_subst τv τc A : subst_cty τv τc (FTy A) = FTy (subst_vty τv τc A).
Proof.
  unfold FTy. cbn. do 4 f_equal.
  rewrite renSubst_vty, substRen_vty. apply ext_vty; intros n; reflexivity.
Qed.

Lemma exTy_ren ξv ξc A : ξv 0 = 0 -> ren_vty ξv ξc (exTy A) = exTy (ren_vty ξv ξc A).
Proof. intros H. unfold exTy. cbn. rewrite H, FTy_ren. reflexivity. Qed.

Lemma exTy_subst τv τc A : τv 0 = var_vty 0 -> subst_vty τv τc (exTy A) = exTy (subst_vty τv τc A).
Proof. intros H. unfold exTy. cbn. rewrite H, FTy_subst. reflexivity. Qed.

Lemma einst_exTy A A' : einst (exTy A) A' = TU (TArr (TCase A') (FTy (einst A A'))).
Proof. unfold einst, exTy. cbn. rewrite FTy_subst. reflexivity. Qed.

Lemma einst_ren_up A : einst (ren_vty (up_ren shift) id A) (var_vty 0) = A.
Proof.
  unfold einst. rewrite renSubst_vty. apply idSubst_vty; [intros [|n] | intros n]; reflexivity.
Qed.

Lemma tr_ren :
  (forall A ξv ξc, trV (ren_vty ξv ξc A) = ren_vty ξv ξc (trV A)) /\
  (forall B ξv ξc, trC (ren_cty ξv ξc B) = ren_cty ξv ξc (trC B)).
Proof.
  apply vty_cty_ind; intros; cbn; unfold_ups; cbn;
    try (rewrite exTy_ren, H; reflexivity); f_equal; auto; f_equal; auto.
Qed.

Lemma tr_subst :
  (forall A τv τc, trV (subst_vty τv τc A) = subst_vty (funcomp trV τv) (funcomp trC τc) (trV A)) /\
  (forall B τv τc, trC (subst_cty τv τc B) = subst_cty (funcomp trV τv) (funcomp trC τc) (trC B)).
Proof.
  apply vty_cty_ind; intros; cbn; f_equal; auto.
  - rewrite exTy_subst, H by reflexivity. f_equal. apply ext_vty.
    + intros [|n]; unfold up_vty_vty, funcomp; cbn; [reflexivity | apply (proj1 tr_ren)].
    + intros n. unfold up_vty_cty, funcomp. apply (proj2 tr_ren).
  - f_equal. rewrite H. apply ext_cty.
    + intros [|n]; unfold up_vty_vty, funcomp; cbn; [reflexivity | apply (proj1 tr_ren)].
    + intros n. unfold up_vty_cty, funcomp. apply (proj2 tr_ren).
  - rewrite H. apply ext_cty.
    + intros n. unfold up_cty_vty, funcomp. apply (proj1 tr_ren).
    + intros [|n]; unfold up_cty_cty, funcomp; cbn; [reflexivity | apply (proj2 tr_ren)].
Qed.

Lemma tr_vinst B A : trC (vinst B A) = vinst (trC B) (trV A).
Proof. unfold vinst. rewrite (proj2 tr_subst). apply ext_cty; [intros [|n] | intros n]; reflexivity. Qed.

Lemma tr_einst A A' : trV (einst A A') = einst (trV A) (trV A').
Proof. unfold einst. rewrite (proj1 tr_subst). apply ext_vty; [intros [|n] | intros n]; reflexivity. Qed.

Lemma tr_cinst B B' : trC (cinst B B') = cinst (trC B) (trC B').
Proof. unfold cinst. rewrite (proj2 tr_subst). apply ext_cty; [intros n | intros [|n]]; reflexivity. Qed.

Lemma map_tr_shiftV Γ : map trV (shiftV Γ) = shiftV (map trV Γ).
Proof. unfold shiftV. rewrite !map_map. apply map_ext. intros. apply (proj1 tr_ren). Qed.

Lemma map_tr_shiftC Γ : map trV (shiftC Γ) = shiftC (map trV Γ).
Proof. unfold shiftC. rewrite !map_map. apply map_ext. intros. apply (proj1 tr_ren). Qed.

(* ---------- Terms ---------- *)

Fixpoint trv (V : vl) : vl :=
  match V with
  | var_vl n => var_vl n
  | VTru => VTru
  | VFls => VFls
  | VPair V W => VPair (trv V) (trv W)
  | VThunk M => VThunk (trc M)
  | VInj s V => VInj (trv s) (trv V)
  | VName n => VName n
  | VPack A A' V =>
      (* pack⟨A', thunk (λσ:Case A'. ret V)⟩, σ unused *)
      VPack (exTy (trV A)) (trV A')
        (VThunk (Lam (TCase (trV A')) (ret (einst (trV A) (trV A')) (ren_vl id id shift (trv V)))))
  end
with trc (M : cm) : cm :=
  match M with
  | Force V => Force (trv V)
  | Lam A M => Lam (trV A) (trc M)
  | App M V => App (trc M) (trv V)
  | TLamV M => TLamV (Lam (TCase (var_vty 0)) (ren_cm id id shift (trc M)))
  | TAppV M A => New (trV A) (App (TAppV (ren_cm id id shift (trc M)) (trV A)) (var_vl 0))
  | TLamC M => TLamC (trc M)
  | TAppC M B => TAppC (trc M) (trC B)
  | RecB V M N => RecB (trv V) (trc M) (trc N)
  | RecProd V M => RecProd (trv V) (trc M)
  | Halt V => Halt (trv V)
  | Err => Err
  | Fix B M => Fix (trC B) (trc M)
  | New A M => New (trV A) (trc M)
  | RecOSum s V M N => RecOSum (trv s) (trv V) (trc M) (trc N)
  | Unpack A B V M =>
      (* unpack V as ⟨X, p⟩ in new_X σ. x ← (force p) σ; M   (the unpacker allocates) *)
      Unpack (exTy (trV A)) (trC B) (trv V)
        (New (var_vty 0)
           (bind (trV A) (ren_cty shift id (trC B)) (App (Force (var_vl 1)) (var_vl 0))
                 (ren_cm id id (up_ren (fun n => S (S n))) (trc M))))
  end.

(* ---------- Typing helpers: term-variable renaming and substitution ---------- *)

Lemma typed_cren L Σ Γ Δ ξ M B :
  (forall x, nth_error Δ (ξ x) = nth_error Γ x) ->
  L ∣ Σ ∣ Γ ⊢c M : B -> L ∣ Σ ∣ Δ ⊢c ren_cm id id ξ M : B.
Proof.
  intros Hξ HM. pose proof (proj2 (typed_ren L) _ _ _ _ HM id id ξ Δ) as H.
  rewrite map_ren_id, rinstId'_cty in H. apply H. intros x. rewrite Hξ.
  destruct (nth_error Γ x); cbn; [rewrite rinstId'_vty |]; reflexivity.
Qed.

Lemma typed_csubst L Σ Γ Δ σ M B :
  (forall x A, nth_error Γ x = Some A -> L ∣ Σ ∣ Δ ⊢v σ x : A) ->
  L ∣ Σ ∣ Γ ⊢c M : B -> L ∣ Σ ∣ Δ ⊢c subst_cm var_vty var_cty σ M : B.
Proof.
  intros Hσ HM. pose proof (proj2 (typed_subst L) _ _ _ _ HM var_vty var_cty σ Δ (okS_id L)) as H.
  rewrite map_subst_id, subst_id_cty in H. apply H.
  intros x A Hx. rewrite subst_id_vty. exact (Hσ x A Hx).
Qed.

Lemma typed_cwk L Σ Γ M B A0 : L ∣ Σ ∣ Γ ⊢c M : B -> L ∣ Σ ∣ A0 :: Γ ⊢c ren_cm id id shift M : B.
Proof. apply typed_cren. reflexivity. Qed.

(* ---------- ⟦−⟧ preserves typing ---------- *)

Theorem tr_typed :
  (forall Σ Γ V A, PL ∣ Σ ∣ Γ ⊢v V : A -> FPL ∣ map trV Σ ∣ map trV Γ ⊢v trv V : trV A) /\
  (forall Σ Γ M B, PL ∣ Σ ∣ Γ ⊢c M : B -> FPL ∣ map trV Σ ∣ map trV Γ ⊢c trc M : trC B).
Proof.
  apply typed_ind; intros; cbn; try discriminate.
  - constructor. rewrite nth_error_map, e. reflexivity.
  - constructor.
  - constructor.
  - constructor; assumption.
  - constructor; assumption.
  - (* pack *) apply T_Pack; [exact I |]. rewrite einst_exTy.
    constructor. constructor; [exact I |]. apply T_Ret; [exact I |].
    apply typed_wk. rewrite <- tr_einst. assumption.
  - constructor; assumption.
  - constructor; [exact I | assumption].
  - econstructor; eassumption.
  - constructor. constructor; [exact I |].
    rewrite <- map_tr_shiftV, <- map_tr_shiftV. apply typed_cwk. assumption.
  - rewrite tr_vinst. constructor; [reflexivity |].
    apply (T_App _ _ _ _ _ (TCase (trV A))); [| constructor; reflexivity].
    change (TArr (TCase (trV A)) (vinst (trC B) (trV A))) with (vinst (TArr (TCase (var_vty 0)) (trC B)) (trV A)).
    constructor; [exact I |]. apply typed_cwk. assumption.
  - constructor. rewrite <- map_tr_shiftC, <- map_tr_shiftC. assumption.
  - rewrite tr_cinst. constructor; [exact I | assumption].
  - constructor; assumption.
  - econstructor; eassumption.
  - constructor; assumption.
  - constructor. exact I.
  - constructor; [exact I | assumption].
  - (* unpack *)
    match goal with HM : FPL ∣ map trV (shiftV Σ) ∣ map trV (A :: shiftV Γ) ⊢c trc M : _ |- _ =>
      cbn [map] in HM; rewrite map_tr_shiftV, map_tr_shiftV, (proj2 tr_ren) in HM end.
    apply T_Unpack with (A := exTy (trV A)); [exact I | assumption |].
    apply T_New; [reflexivity |].
    apply T_Bind; [exact I | exact I | |].
    + apply (T_App _ _ _ _ _ (TCase (var_vty 0))); [constructor; constructor; reflexivity | constructor; reflexivity].
    + eapply typed_cren; [| eassumption]. intros [|x]; reflexivity.
Qed.

(* ---------- Wrapping ---------- *)

Fixpoint Wv (A : vty) (V : vl) (C : cty) (K : cm) : cm :=
  match A with
  | TProd A1 A2 =>
      RecProd V (Wv A1 (var_vl 1) C (Wv A2 (var_vl 1) C
        (subst_cm var_vty var_cty
           (scons (VPair (var_vl 1) (var_vl 0)) (fun n => var_vl (S (S (S (S n)))))) K)))
  | TU B => vsubst1 K (VThunk (Wc B (Force V)))
  | TEx A1 =>
      (* in the body X = var_vty 0 and p = var_vl 0; K's result is the repacked value *)
      Unpack (exTy (trV A1)) C V
        (subst_cm var_vty var_cty
           (scons (VPack (ren_vty (up_ren shift) id (exTy (trV A1))) (var_vty 0)
                     (VThunk (Lam (TCase (var_vty 0)) (New (var_vty 0)
                        (bind (trV A1) (FTy (trV A1)) (App (Force (var_vl 2)) (var_vl 0))
                              (Wv A1 (var_vl 0) (FTy (trV A1)) (ret (trV A1) (var_vl 0))))))))
                  (fun n => var_vl (S n)))
           (ren_cm shift id id K))
  | _ => vsubst1 K V
  end
with Wc (B : cty) (M : cm) : cm :=
  match B with
  | TArr A B =>
      Lam (trV A) (Wv A (var_vl 0) (trC B) (Wc B (App (ren_cm id id (fun n => S (S n)) M) (var_vl 0))))
  | TAllV B =>
      TLamV (Lam (TCase (var_vty 0))
        (Wc B (New (var_vty 0)
          (App (TAppV (ren_cm shift id (fun n => S (S n)) M) (var_vty 0)) (var_vl 0)))))
  | TAllC B => TLamC (Wc B (TAppC (ren_cm id shift id M) (var_cty 0)))
  | _ => M
  end.

(* wrap the free term variable k, of PL type A, throughout M *)
Definition swap0 (k n : nat) : nat := if Nat.eqb n k then 0 else S n.
Definition Wvar (k : nat) (A : vty) (C : cty) (M : cm) : cm := Wv A (var_vl k) C (ren_cm id id (swap0 k) M).

Fixpoint Wvars (k : nat) (Γ : list vty) (C : cty) (M : cm) : cm :=
  match Γ with
  | [] => M
  | A :: Γ => Wvars (S k) Γ C (Wvar k A C M)
  end.

(* W_{Γ ⊢ B̲}(M) *)
Definition WG (Γ : list vty) (B : cty) (M : cm) : cm := Wvars 0 Γ (trC B) (Wc B M).

(* ---------- Wrapping preserves typing ---------- *)

Lemma vinst_ren_up C : vinst (ren_cty (up_ren shift) id C) (var_vty 0) = C.
Proof.
  unfold vinst. rewrite renSubst_cty. apply idSubst_cty; [intros [|n] | intros n]; reflexivity.
Qed.

Lemma cinst_ren_up C : cinst (ren_cty id (up_ren shift) C) (var_cty 0) = C.
Proof.
  unfold cinst. rewrite renSubst_cty. apply idSubst_cty; [intros n | intros [|n]]; reflexivity.
Qed.

(* the repacked value of the wrapper at ∃, given the wrapper at its body *)
Lemma Wpack_typed A1 Σ Δ :
  (forall Σ Δ V K B, FPL ∣ Σ ∣ Δ ⊢v V : trV A1 -> FPL ∣ Σ ∣ trV A1 :: Δ ⊢c K : B ->
     FPL ∣ Σ ∣ Δ ⊢c Wv A1 V B K : B) ->
  FPL ∣ Σ ∣ exTy (trV A1) :: Δ ⊢v
    VPack (ren_vty (up_ren shift) id (exTy (trV A1))) (var_vty 0)
      (VThunk (Lam (TCase (var_vty 0)) (New (var_vty 0)
         (bind (trV A1) (FTy (trV A1)) (App (Force (var_vl 2)) (var_vl 0))
               (Wv A1 (var_vl 0) (FTy (trV A1)) (ret (trV A1) (var_vl 0)))))))
    : TEx (ren_vty (up_ren shift) id (exTy (trV A1))).
Proof.
  intros IH. apply T_Pack; [exact I |]. rewrite einst_ren_up.
  apply T_Thunk. apply T_Lam; [exact I |]. apply T_New; [reflexivity |]. apply T_Bind; [exact I | exact I | |].
  - apply (T_App _ _ _ _ _ (TCase (var_vty 0))); [constructor; constructor; reflexivity | constructor; reflexivity].
  - apply IH; [constructor; reflexivity |]. apply T_Ret; [exact I | constructor; reflexivity].
Qed.

Lemma W_typed :
  (forall A Σ Δ V K B, FPL ∣ Σ ∣ Δ ⊢v V : trV A -> FPL ∣ Σ ∣ trV A :: Δ ⊢c K : B ->
     FPL ∣ Σ ∣ Δ ⊢c Wv A V B K : B) /\
  (forall B Σ Δ M, FPL ∣ Σ ∣ Δ ⊢c M : trC B -> FPL ∣ Σ ∣ Δ ⊢c Wc B M : trC B).
Proof.
  apply vty_cty_ind; intros; cbn; try (eapply typed_vsubst1; eassumption); try assumption.
  - (* A × A' *)
    econstructor; [eassumption |]. apply H; [constructor; reflexivity |].
    apply H0; [constructor; reflexivity |].
    eapply typed_csubst; [| eassumption].
    intros [|x] A0 Hx; cbn in Hx; [injection Hx as <-; constructor; constructor; reflexivity |].
    constructor. exact Hx.
  - (* U B̲ *)
    eapply typed_vsubst1; [eassumption |]. constructor. apply H. constructor. assumption.
  - (* ∃X. A *)
    apply T_Unpack with (A := exTy (trV v)); [exact I | exact H0 |].
    pose proof (proj2 (typed_ren FPL) _ _ _ _ H1 shift id id
                  (TEx (ren_vty (up_ren shift) id (exTy (trV v))) :: shiftV Δ)) as HK.
    eapply typed_csubst; [| apply HK; intros [|x]; [reflexivity | cbn; unfold shiftV; rewrite nth_error_map; reflexivity]].
    intros [|x] A0 Hx; [injection Hx as <- | cbn in Hx].
    + exact (Wpack_typed v _ _ H).
    + constructor. exact Hx.
  - (* A → B̲ *)
    constructor; [exact I |]. apply H; [constructor; reflexivity |].
    apply H0. econstructor; [| constructor; reflexivity].
    eapply typed_cren; [| eassumption]. reflexivity.
  - (* ∀X. B̲ *)
    constructor. constructor; [exact I |]. apply H. constructor; [reflexivity |].
    apply (T_App _ _ _ _ _ (TCase (var_vty 0))); [| constructor; reflexivity].
    rewrite <- (vinst_ren_up (trC c)).
    change (TArr (TCase (var_vty 0)) (vinst (ren_cty (up_ren shift) id (trC c)) (var_vty 0)))
      with (vinst (TArr (TCase (var_vty 0)) (ren_cty (up_ren shift) id (trC c))) (var_vty 0)).
    constructor; [exact I |].
    pose proof (proj2 (typed_ren FPL) _ _ _ _ H0 shift id (fun n => S (S n))
                  (TCase (var_vty 0) :: TCase (var_vty 0) :: shiftV Δ)) as HM.
    apply HM. intros x. cbn. unfold shiftV. rewrite nth_error_map. reflexivity.
  - (* ∀X̲. B̲ *)
    constructor. apply H. rewrite <- (cinst_ren_up (trC c)). constructor; [exact I |].
    pose proof (proj2 (typed_ren FPL) _ _ _ _ H0 id shift id (shiftC Δ)) as HM.
    apply HM. intros x. unfold shiftC. rewrite nth_error_map. reflexivity.
Qed.

Lemma Wvars_typed Σ Δ C : forall Γ k M,
  (forall i A, nth_error Γ i = Some A -> nth_error Δ (k + i) = Some (trV A)) ->
  FPL ∣ Σ ∣ Δ ⊢c M : C -> FPL ∣ Σ ∣ Δ ⊢c Wvars k Γ C M : C.
Proof.
  induction Γ as [|A Γ IH]; intros k M HΓ HM; cbn; [exact HM |].
  apply IH; [intros i A' Hi; pose proof (HΓ (S i) A' Hi) as E; rewrite PeanoNat.Nat.add_succ_r in E; exact E |].
  unfold Wvar. apply (proj1 W_typed).
  - constructor. rewrite <- (PeanoNat.Nat.add_0_r k). exact (HΓ 0 A eq_refl).
  - eapply typed_cren; [| exact HM]. intros x. unfold swap0.
    destruct (Nat.eqb_spec x k) as [-> | Hne]; [| reflexivity].
    cbn. rewrite <- (PeanoNat.Nat.add_0_r k). rewrite (HΓ 0 A eq_refl). reflexivity.
Qed.

Theorem WG_typed Σ Γ B M :
  FPL ∣ Σ ∣ map trV Γ ⊢c M : trC B -> FPL ∣ Σ ∣ map trV Γ ⊢c WG Γ B M : trC B.
Proof.
  intros HM. apply Wvars_typed; [| apply (proj2 W_typed), HM].
  intros i A Hi. cbn. rewrite nth_error_map, Hi. reflexivity.
Qed.

(* the translated, wrapped PL term is a well-typed FPL term *)
Corollary trW_typed Γ M B :
  Γ ⊢PLc M : B -> [] ∣ map trV Γ ⊢FPLc WG Γ B (trc M) : trC B.
Proof. intros H. apply WG_typed. exact (proj2 tr_typed _ _ _ _ H). Qed.
