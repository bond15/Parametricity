(* Representation independence: two flippers.

   A flipper is a hidden bit with an interface
     FLIP(X) := X × (U(X → F X) × U(X → F B))        init, flip, read
   packed into the Church-encoded existential
     ∃X. A  :=  ∀Y̲. U(∀X. A → Y̲) → Y̲.
   Following Kleisli/test.md:
     flip_1 := pack⟨B, (true, not, id)⟩        flip_2 := pack⟨B, (false, not, not)⟩
   Implementation 2 stores the negation of implementation 1's bit. *)

From Stdlib Require Import List.
Require Import Revive.gen.unscoped Revive.PL Revive.Typing Revive.Semantics Revive.Logic.
Import ListNotations.

(* ---------- The Church-encoded existential ---------- *)

(* ∃X. A  :=  ∀Y̲. U(∀X. A → Y̲) → Y̲,   with X = var_vty 0 free in A *)
Definition ExTy (A : vty) : cty :=
  TCAll (TArr (TU (TAll (TArr (ren_vty id shift A) (var_cty 0)))) (var_cty 0)).

(* pack T V  :=  ΛY̲. λk. (force k) [T] V,   for V : A[T/X] *)
Definition pack (A T : vty) (V : val) : comp :=
  CLam (Lam (TU (TAll (TArr (ren_vty id shift A) (var_cty 0))))
            (App (TApp (Force (var_val 0)) (ren_vty id shift T)) (ren_val id shift shift V))).

(* ---------- The flipper interface ---------- *)

(* FLIP(X) := X × (U(X → F X) × U(X → F B)),   X = var_vty 0 *)
Definition FLIP : vty :=
  TProd (var_vty 0) (TProd (TU (TArr (var_vty 0) (FTy (var_vty 0))))
                           (TU (TArr (var_vty 0) (FTy TBool)))).

(* FLIP(B) *)
Definition FLIP_B : vty :=
  TProd TBool (TProd (TU (TArr TBool (FTy TBool))) (TU (TArr TBool (FTy TBool)))).

(* ---------- Two implementations ---------- *)

(* not := λb:B. rec_B b {ret false | ret true} *)
Definition notC : comp := Lam TBool (RecBool (var_val 0) (Ret TBool VFalse) (Ret TBool VTrue)).

(* λb:B. ret b *)
Definition readId : comp := Lam TBool (Ret TBool (var_val 0)).

(* (true, not, id) *)
Definition impl1 : val := Pair VTrue (Pair (Thunk notC) (Thunk readId)).
(* (false, not, not) *)
Definition impl2 : val := Pair VFalse (Pair (Thunk notC) (Thunk notC)).

Definition flipper1 : comp := pack FLIP TBool impl1.
Definition flipper2 : comp := pack FLIP TBool impl2.

(* ---------- Typing checks ---------- *)

Example FLIP_inst : subst_vty (scons TBool var_vty) var_cty FLIP = FLIP_B.
Proof. reflexivity. Qed.

Example notC_typed Γ : Γ ∣ None ⊢ᶜ notC : TArr TBool (FTy TBool).
Proof. unfold notC, Ret; repeat econstructor. Qed.

Example readId_typed Γ : Γ ∣ None ⊢ᶜ readId : TArr TBool (FTy TBool).
Proof. unfold readId, Ret; repeat econstructor. Qed.

Example impl1_typed Γ : Γ ⊢ᵛ impl1 : FLIP_B.
Proof.
  unfold impl1, FLIP_B. apply T_Pair; [ constructor | ].
  apply T_Pair; apply T_Thunk; [ apply notC_typed | apply readId_typed ].
Qed.

Example impl2_typed Γ : Γ ⊢ᵛ impl2 : FLIP_B.
Proof.
  unfold impl2, FLIP_B. apply T_Pair; [ constructor | ].
  apply T_Pair; apply T_Thunk; apply notC_typed.
Qed.

(* the two packages, typed at ∃X. FLIP(X) *)
Ltac pack_typed impl_typed :=
  unfold flipper1, flipper2, pack, ExTy;
  apply T_CLam, T_Lam;
  eapply T_App with (A := FLIP_B);
  [ change (TArr FLIP_B (var_cty 0))
      with (instV (TArr (ren_vty id shift FLIP) (var_cty 0)) TBool);
    apply T_TApp, T_Force, T_Var; reflexivity
  | exact (impl_typed _) ].

Example flipper1_typed Γ : Γ ∣ None ⊢ᶜ flipper1 : ExTy FLIP.
Proof. pack_typed impl1_typed. Qed.

Example flipper2_typed Γ : Γ ∣ None ⊢ᶜ flipper2 : ExTy FLIP.
Proof. pack_typed impl2_typed. Qed.

(* ---------- The hidden relation ---------- *)

(* ⟨not_v⟩ = {(true, false), (false, true)}, as a comprehension *)
Definition Rbody : prop :=
  ((var_val 1 =ᵥ[TBool] VTrue) ∧ (var_val 0 =ᵥ[TBool] VFalse)) ∨
  ((var_val 1 =ᵥ[TBool] VFalse) ∧ (var_val 0 =ᵥ[TBool] VTrue)).
Definition Rflip : vrel := VComp TBool TBool Rbody.

(* X ↦ (B, B, Rflip); every other type variable related by equality *)
Definition ρR : renv := REnv
  (scons TBool var_vty) (scons TBool var_vty) var_cty var_cty
  (scons Rflip (fun X => eqV (var_vty X))) (fun X => eqC (var_cty X)).

Lemma Rflip_tf Γ Θ Φ : Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV (var_vty 0) ρR) VTrue VFalse.
Proof.
  rewrite unf_var. apply D_CompVI.
  change (Γ; Θ ∣ Φ ⊢ₗ ((VTrue =ᵥ[TBool] VTrue) ∧ (VFalse =ᵥ[TBool] VFalse)) ∨
                      ((VTrue =ᵥ[TBool] VFalse) ∧ (VFalse =ᵥ[TBool] VTrue))).
  apply D_OrI1, D_AndI; apply D_ReflV; constructor.
Qed.

Lemma Rflip_ft Γ Θ Φ : Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV (var_vty 0) ρR) VFalse VTrue.
Proof.
  rewrite unf_var. apply D_CompVI.
  change (Γ; Θ ∣ Φ ⊢ₗ ((VFalse =ᵥ[TBool] VTrue) ∧ (VTrue =ᵥ[TBool] VFalse)) ∨
                      ((VFalse =ᵥ[TBool] VFalse) ∧ (VTrue =ᵥ[TBool] VTrue))).
  apply D_OrI2, D_AndI; apply D_ReflV; constructor.
Qed.

(* R(b, b) is impossible *)
Lemma Rflip_tt Γ Θ Φ φ : Γ; Θ ∣ instP_val2 (relV (var_vty 0) ρR) VTrue VTrue :: Φ ⊢ₗ φ.
Proof.
  apply D_FalseE. rewrite unf_var.
  (* unfold R(b, b) by comprehension *)
  assert (H : Γ; Θ ∣ PRelV (relv ρR 0) VTrue VTrue :: Φ ⊢ₗ instP_val2 Rbody VTrue VTrue)
    by (apply (D_CompVE _ _ _ TBool TBool); apply D_Hyp; left; reflexivity).
  change (Γ; Θ ∣ PRelV (relv ρR 0) VTrue VTrue :: Φ ⊢ₗ
            ((VTrue =ᵥ[TBool] VTrue) ∧ (VTrue =ᵥ[TBool] VFalse)) ∨
            ((VTrue =ᵥ[TBool] VFalse) ∧ (VTrue =ᵥ[TBool] VTrue))) in H.
  eapply D_OrE; [ exact H | | ].
  - (* true = true ∧ true = false *)
    eapply D_ImpE; [ apply D_TrueNeFalse | ]. eapply D_AndE2, D_Hyp; left; reflexivity.
  - (* true = false ∧ true = true *)
    eapply D_ImpE; [ apply D_TrueNeFalse | ]. eapply D_AndE1, D_Hyp; left; reflexivity.
Qed.

Lemma Rflip_ff Γ Θ Φ φ : Γ; Θ ∣ instP_val2 (relV (var_vty 0) ρR) VFalse VFalse :: Φ ⊢ₗ φ.
Proof.
  apply D_FalseE. rewrite unf_var.
  (* unfold R(b, b) by comprehension *)
  assert (H : Γ; Θ ∣ PRelV (relv ρR 0) VFalse VFalse :: Φ ⊢ₗ instP_val2 Rbody VFalse VFalse)
    by (apply (D_CompVE _ _ _ TBool TBool); apply D_Hyp; left; reflexivity).
  change (Γ; Θ ∣ PRelV (relv ρR 0) VFalse VFalse :: Φ ⊢ₗ
            ((VFalse =ᵥ[TBool] VTrue) ∧ (VFalse =ᵥ[TBool] VFalse)) ∨
            ((VFalse =ᵥ[TBool] VFalse) ∧ (VFalse =ᵥ[TBool] VTrue))) in H.
  eapply D_OrE; [ exact H | | ].
  - (* false = true ∧ false = false *)
    eapply D_ImpE; [ apply D_TrueNeFalse | ].
    apply symV; [ constructor | eapply D_AndE1, D_Hyp; left; reflexivity ].
  - (* false = false ∧ false = true *)
    eapply D_ImpE; [ apply D_TrueNeFalse | ].
    apply symV; [ constructor | eapply D_AndE2, D_Hyp; left; reflexivity ].
Qed.

(* ---------- The operations reduce to ret ---------- *)

Lemma notC_app_typed Γ b : Γ ⊢ᵛ b : TBool -> Γ ∣ None ⊢ᶜ App (Force (Thunk notC)) b : FTy TBool.
Proof. intros Hb. eapply T_App; [ apply T_Force, T_Thunk, notC_typed | exact Hb ]. Qed.
Lemma readId_app_typed Γ b : Γ ⊢ᵛ b : TBool -> Γ ∣ None ⊢ᶜ App (Force (Thunk readId)) b : FTy TBool.
Proof. intros Hb. eapply T_App; [ apply T_Force, T_Thunk, readId_typed | exact Hb ]. Qed.

(* not true = ret false *)
Lemma not_true Γ Θ Φ : Γ; Θ ∣ Φ ⊢ₗ App (Force (Thunk notC)) VTrue =ᶜ[FTy TBool] Ret TBool VFalse.
Proof.
  apply eq_steps; [ apply notC_app_typed; constructor | ].
  eapply St_step; [ apply S_App, S_Base, B_Force | ].
  eapply St_step; [ apply S_Base, B_Lam | ]. unfold substV. cbn.
  eapply St_step; [ apply S_Base, B_True | ].
  apply St_refl.
Qed.

(* not false = ret true *)
Lemma not_false Γ Θ Φ : Γ; Θ ∣ Φ ⊢ₗ App (Force (Thunk notC)) VFalse =ᶜ[FTy TBool] Ret TBool VTrue.
Proof.
  apply eq_steps; [ apply notC_app_typed; constructor | ].
  eapply St_step; [ apply S_App, S_Base, B_Force | ].
  eapply St_step; [ apply S_Base, B_Lam | ]. unfold substV. cbn.
  eapply St_step; [ apply S_Base, B_False | ].
  apply St_refl.
Qed.

(* id b = ret b *)
Lemma id_ret Γ Θ Φ b : Γ ⊢ᵛ b : TBool -> b = VTrue \/ b = VFalse ->
  Γ; Θ ∣ Φ ⊢ₗ App (Force (Thunk readId)) b =ᶜ[FTy TBool] Ret TBool b.
Proof.
  intros Hb Eb. apply eq_steps; [ apply readId_app_typed, Hb | ].
  eapply St_step; [ apply S_App, S_Base, B_Force | ].
  eapply St_step; [ apply S_Base, B_Lam | ].
  destruct Eb as [-> | ->]; apply St_refl.
Qed.

(* ret b, as a computation, is typed at F B *)
Lemma Ret_typed_c Γ b : Γ ⊢ᵛ b : TBool -> Γ ∣ None ⊢ᶜ Ret TBool b : FTy TBool.
Proof. intros Hb. pose proof (Ret_typed Γ TBool b Hb) as H. inversion H; assumption. Qed.

(* ---------- H₁: not is related to not at U(X → F X) ---------- *)

Lemma flip_rel Γ Θ Φ :
  Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV (TU (TArr (var_vty 0) (FTy (var_vty 0)))) ρR) (Thunk notC) (Thunk notC).
Proof.
  rewrite unf_U, unf_arr.
  (* Ind_B on b₁, then on b₂ *)
  apply D_IndB; apply D_IndB.
  - (* b₁ = true, b₂ = true: R(true, true) is impossible *)
    change (Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV (var_vty 0) ρR) VTrue VTrue ⇒
              instP_val2 (relC (FTy (var_vty 0)) ρR)
                (Thunk (App (Force (Thunk notC)) VTrue)) (Thunk (App (Force (Thunk notC)) VTrue))).
    apply D_ImpI, Rflip_tt.
  - (* b₁ = true, b₂ = false:  C[FX](not true, not false) = C[FX](ret false, ret true) *)
    change (Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV (var_vty 0) ρR) VTrue VFalse ⇒
              instP_val2 (relC (FTy (var_vty 0)) ρR)
                (Thunk (App (Force (Thunk notC)) VTrue)) (Thunk (App (Force (Thunk notC)) VFalse))).
    apply D_ImpI.
    eapply (relRespL _ _ _ (FTy TBool) _ (Ret TBool VFalse));
      [ apply symC; [ apply notC_app_typed; constructor | apply not_true ] | ].
    eapply (relRespR _ _ _ (FTy TBool) _ _ (Ret TBool VTrue));
      [ apply symC; [ apply notC_app_typed; constructor | apply not_false ] | ].
    apply (ret_rel _ _ _ (var_vty 0) ρR VFalse VTrue); [ constructor | constructor | apply Rflip_ft ].
  - (* b₁ = false, b₂ = true:  C[FX](ret true, ret false) *)
    change (Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV (var_vty 0) ρR) VFalse VTrue ⇒
              instP_val2 (relC (FTy (var_vty 0)) ρR)
                (Thunk (App (Force (Thunk notC)) VFalse)) (Thunk (App (Force (Thunk notC)) VTrue))).
    apply D_ImpI.
    eapply (relRespL _ _ _ (FTy TBool) _ (Ret TBool VTrue));
      [ apply symC; [ apply notC_app_typed; constructor | apply not_false ] | ].
    eapply (relRespR _ _ _ (FTy TBool) _ _ (Ret TBool VFalse));
      [ apply symC; [ apply notC_app_typed; constructor | apply not_true ] | ].
    apply (ret_rel _ _ _ (var_vty 0) ρR VTrue VFalse); [ constructor | constructor | apply Rflip_tf ].
  - (* b₁ = false, b₂ = false: R(false, false) is impossible *)
    change (Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV (var_vty 0) ρR) VFalse VFalse ⇒
              instP_val2 (relC (FTy (var_vty 0)) ρR)
                (Thunk (App (Force (Thunk notC)) VFalse)) (Thunk (App (Force (Thunk notC)) VFalse))).
    apply D_ImpI, Rflip_ff.
Qed.

(* ---------- H₂: id is related to not at U(X → F B) ---------- *)

Lemma read_rel Γ Θ Φ :
  Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV (TU (TArr (var_vty 0) (FTy TBool))) ρR) (Thunk readId) (Thunk notC).
Proof.
  rewrite unf_U, unf_arr.
  apply D_IndB; apply D_IndB.
  - (* b₁ = true, b₂ = true: impossible *)
    change (Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV (var_vty 0) ρR) VTrue VTrue ⇒
              instP_val2 (relC (FTy TBool) ρR)
                (Thunk (App (Force (Thunk readId)) VTrue)) (Thunk (App (Force (Thunk notC)) VTrue))).
    apply D_ImpI, Rflip_tt.
  - (* b₁ = true, b₂ = false:  C[F B](id true, not false) = C[F B](ret true, ret true) *)
    change (Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV (var_vty 0) ρR) VTrue VFalse ⇒
              instP_val2 (relC (FTy TBool) ρR)
                (Thunk (App (Force (Thunk readId)) VTrue)) (Thunk (App (Force (Thunk notC)) VFalse))).
    apply D_ImpI.
    eapply (relRespL _ _ _ (FTy TBool) _ (Ret TBool VTrue));
      [ apply symC; [ apply readId_app_typed; constructor | apply id_ret; [ constructor | left; reflexivity ] ] | ].
    eapply (relRespR _ _ _ (FTy TBool) _ _ (Ret TBool VTrue));
      [ apply symC; [ apply notC_app_typed; constructor | apply not_false ] | ].
    apply (ret_rel _ _ _ TBool ρR VTrue VTrue); [ constructor | constructor | ].
    rewrite unf_bool. apply D_ReflV; constructor.
  - (* b₁ = false, b₂ = true:  C[F B](ret false, ret false) *)
    change (Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV (var_vty 0) ρR) VFalse VTrue ⇒
              instP_val2 (relC (FTy TBool) ρR)
                (Thunk (App (Force (Thunk readId)) VFalse)) (Thunk (App (Force (Thunk notC)) VTrue))).
    apply D_ImpI.
    eapply (relRespL _ _ _ (FTy TBool) _ (Ret TBool VFalse));
      [ apply symC; [ apply readId_app_typed; constructor | apply id_ret; [ constructor | right; reflexivity ] ] | ].
    eapply (relRespR _ _ _ (FTy TBool) _ _ (Ret TBool VFalse));
      [ apply symC; [ apply notC_app_typed; constructor | apply not_true ] | ].
    apply (ret_rel _ _ _ TBool ρR VFalse VFalse); [ constructor | constructor | ].
    rewrite unf_bool. apply D_ReflV; constructor.
  - (* b₁ = false, b₂ = false: impossible *)
    change (Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV (var_vty 0) ρR) VFalse VFalse ⇒
              instP_val2 (relC (FTy TBool) ρR)
                (Thunk (App (Force (Thunk readId)) VFalse)) (Thunk (App (Force (Thunk notC)) VFalse))).
    apply D_ImpI, Rflip_ff.
Qed.

(* ---------- The two implementations are related at Flipper'(X) ---------- *)

Definition FLIPops_L : val := Pair (Thunk notC) (Thunk readId).
Definition FLIPops_R : val := Pair (Thunk notC) (Thunk notC).
Definition FLIPops_B : vty := TProd (TU (TArr TBool (FTy TBool))) (TU (TArr TBool (FTy TBool))).

Lemma impls_rel Γ Θ Φ : Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relV FLIP ρR) impl1 impl2.
Proof.
  unfold FLIP. rewrite unf_prod.
  (* witnesses: the components of the two tuples *)
  eapply D_ExVI with (V := VTrue); [ constructor | ].
  eapply D_ExVI with (V := FLIPops_L); [ apply T_Pair; apply T_Thunk; [ apply notC_typed | apply readId_typed ] | ].
  eapply D_ExVI with (V := VFalse); [ constructor | ].
  eapply D_ExVI with (V := FLIPops_R); [ apply T_Pair; apply T_Thunk; apply notC_typed | ].
  change (Γ; Θ ∣ Φ ⊢ₗ (impl1 =ᵥ[FLIP_B] Pair VTrue FLIPops_L) ∧ (impl2 =ᵥ[FLIP_B] Pair VFalse FLIPops_R) ∧
            instP_val2 (relV (var_vty 0) ρR) VTrue VFalse ∧
            instP_val2 (relV (TProd (TU (TArr (var_vty 0) (FTy (var_vty 0))))
                                    (TU (TArr (var_vty 0) (FTy TBool)))) ρR) FLIPops_L FLIPops_R).
  apply D_AndI; [ apply D_ReflV, impl1_typed | ].
  apply D_AndI; [ apply D_ReflV, impl2_typed | ].
  apply D_AndI; [ apply Rflip_tf | ].
  (* the operations *)
  rewrite unf_prod.
  eapply D_ExVI with (V := Thunk notC); [ apply T_Thunk, notC_typed | ].
  eapply D_ExVI with (V := Thunk readId); [ apply T_Thunk, readId_typed | ].
  eapply D_ExVI with (V := Thunk notC); [ apply T_Thunk, notC_typed | ].
  eapply D_ExVI with (V := Thunk notC); [ apply T_Thunk, notC_typed | ].
  change (Γ; Θ ∣ Φ ⊢ₗ (FLIPops_L =ᵥ[FLIPops_B] Pair (Thunk notC) (Thunk readId)) ∧
            (FLIPops_R =ᵥ[FLIPops_B] Pair (Thunk notC) (Thunk notC)) ∧
            instP_val2 (relV (TU (TArr (var_vty 0) (FTy (var_vty 0)))) ρR) (Thunk notC) (Thunk notC) ∧
            instP_val2 (relV (TU (TArr (var_vty 0) (FTy TBool))) ρR) (Thunk readId) (Thunk notC)).
  apply D_AndI; [ apply D_ReflV, T_Pair; apply T_Thunk; [ apply notC_typed | apply readId_typed ] | ].
  apply D_AndI; [ apply D_ReflV, T_Pair; apply T_Thunk; apply notC_typed | ].
  apply D_AndI; [ apply flip_rel | apply read_rel ].
Qed.

(* ---------- ∃ interp: the packages are related ---------- *)

(* the client k (term variable n) used at B on an implementation: k [B] p, as the relation presents it *)
Definition use (n : nat) (p : val) : comp := App (Force (Thunk (TApp (Force (var_val n)) TBool))) p.
(* a package opened at B̲ with the client k (term variable n): f [B̲] k, as the relation presents it *)
Definition open_pkg (f : comp) (B : cty) (n : nat) : comp := App (Force (Thunk (CApp (Force (Thunk f)) B))) (var_val n).
(* both reduce to k [B] p *)
Definition used (n : nat) (p : val) : comp := App (TApp (Force (var_val n)) TBool) p.

(* the client's type, after Y̲ is introduced *)
Definition Kty (m : nat) : vty := TU (TAll (TArr (ren_vty id shift FLIP) (var_cty m))).

Lemma use_typed Γ n m p :
  List.nth_error Γ n = Some (Kty m) -> Γ ⊢ᵛ p : FLIP_B -> Γ ∣ None ⊢ᶜ use n p : var_cty m.
Proof.
  intros Hn Hp. eapply T_App; [ | exact Hp ].
  apply T_Force, T_Thunk. eapply T_TApp'; [ apply T_Force, T_Var, Hn | reflexivity ].
Qed.

Lemma open_pkg_typed Γ f n m :
  (forall Γ', Γ' ∣ None ⊢ᶜ f : ExTy FLIP) -> List.nth_error Γ n = Some (Kty m) ->
  Γ ∣ None ⊢ᶜ open_pkg f (var_cty m) n : var_cty m.
Proof.
  intros Hf Hn. eapply T_App; [ | apply T_Var, Hn ].
  apply T_Force, T_Thunk. eapply T_CApp'; [ apply T_Force, T_Thunk, Hf | reflexivity ].
Qed.

(* k [B] p, before and after the force/thunk the relation adds *)
Lemma use_steps n p : use n p ↦* used n p.
Proof. eapply St_step; [ apply S_App, S_Base, B_Force | apply St_refl ]. Qed.

(* flip_i [B̲] k  ↦*  k [B] tuple_i *)
Lemma open_steps1 B n : open_pkg flipper1 B n ↦* used n impl1.
Proof.
  eapply St_step; [ apply S_App, S_Base, B_Force | ].
  eapply St_step; [ apply S_App, S_CApp, S_Base, B_Force | ].
  eapply St_step; [ apply S_App, S_Base, B_CLam | ].
  eapply St_step; [ apply S_Base, B_Lam | ].
  apply St_refl.
Qed.
Lemma open_steps2 B n : open_pkg flipper2 B n ↦* used n impl2.
Proof.
  eapply St_step; [ apply S_App, S_Base, B_Force | ].
  eapply St_step; [ apply S_App, S_CApp, S_Base, B_Force | ].
  eapply St_step; [ apply S_App, S_Base, B_CLam | ].
  eapply St_step; [ apply S_Base, B_Lam | ].
  apply St_refl.
Qed.


Lemma rel_pkg Γ Θ Φ :
  Γ; Θ ∣ Φ ⊢ₗ instP_val2 (relC (ExTy FLIP) eqEnv) (Thunk flipper1) (Thunk flipper2).
Proof.
  unfold ExTy. rewrite unf_call.
  (* Y̲, Z̲, R̲ *)
  apply D_AllCTI, D_AllCTI, D_AllCRI.
  match goal with |- deriv ?G ?T ?F _ =>
    change (deriv G T F (instP_val2 (relC (TArr (TU (TAll (TArr (ren_vty id shift FLIP) (var_cty 0)))) (var_cty 0)) (extC eqEnv))
                           (Thunk (CApp (Force (Thunk flipper1)) (var_cty 1)))
                           (Thunk (CApp (Force (Thunk flipper2)) (var_cty 0))))) end.
  rewrite unf_arr.
  (* the clients k, k' and their hypothesis Hk *)
  apply D_AllVI, D_AllVI, D_ImpI.
  match goal with |- deriv ?G ?T (?h :: ?F) _ =>
    pose proof (D_Hyp G T (h :: F) h (or_introl eq_refl)) as Hk end.
  cbn in Hk.
  (* your ∃I steps: Y := B, Z := B, R := ⟨not_v⟩, p₁ := tuple₁, p₂ := tuple₂ *)
  apply (D_AllTE _ _ _ _ TBool) in Hk. cbn in Hk.
  apply (D_AllTE _ _ _ _ TBool) in Hk. cbn in Hk.
  apply (D_AllRE _ _ _ _ _ _ Rflip) in Hk; [ | repeat econstructor ]. cbn in Hk.
  apply (D_AllVE _ _ _ _ _ impl1) in Hk; [ | apply impl1_typed ]. cbn in Hk.
  apply (D_AllVE _ _ _ _ _ impl2) in Hk; [ | apply impl2_typed ]. cbn in Hk.
  pose proof (D_ImpE _ _ _ _ _ Hk (impls_rel _ _ _)) as HQ. clear Hk.
  (* HQ:   R̲(k [B] tuple₁, k' [B] tuple₂)        goal:   R̲(flip₁ [Y̲] k, flip₂ [Z̲] k') *)
  match type of HQ with deriv ?G ?T ?F _ =>
    change (deriv G T F (PRelC (var_crel 0) (Force (Thunk (use 1 impl1))) (Force (Thunk (use 0 impl2))))) in HQ end.
  match goal with |- deriv ?G ?T ?F _ =>
    change (deriv G T F (PRelC (var_crel 0) (Force (Thunk (open_pkg flipper1 (var_cty 1) 1)))
                                            (Force (Thunk (open_pkg flipper2 (var_cty 0) 0))))) end.
  (* both sides reduce to k [B] tuple_i *)
  eapply (crelRespL _ _ _ (var_cty 1) _ (use 1 impl1)).
  { eapply transC; [ apply eq_steps; [ apply use_typed; [ reflexivity | apply impl1_typed ] | apply use_steps ] | ].
    apply symC; [ apply open_pkg_typed; [ apply flipper1_typed | reflexivity ] | ].
    apply eq_steps; [ apply open_pkg_typed; [ apply flipper1_typed | reflexivity ] | apply open_steps1 ]. }
  eapply (crelRespR _ _ _ (var_cty 0) _ _ (use 0 impl2)).
  { eapply transC; [ apply eq_steps; [ apply use_typed; [ reflexivity | apply impl2_typed ] | apply use_steps ] | ].
    apply symC; [ apply open_pkg_typed; [ apply flipper2_typed | reflexivity ] | ].
    apply eq_steps; [ apply open_pkg_typed; [ apply flipper2_typed | reflexivity ] | apply open_steps2 ]. }
  exact HQ.
Qed.

(* ---------- Representation independence ---------- *)

(* IEP: related at ∃X. Flipper'(X) under the identity environment means equal *)
Theorem flipper_rep_indep Γ Θ Φ : Γ; Θ ∣ Φ ⊢ₗ flipper1 =ᶜ[ExTy FLIP] flipper2.
Proof.
  pose proof (D_IdExtC Γ Θ Φ (ExTy FLIP) (Thunk flipper1) (Thunk flipper2)
                (T_Thunk _ _ _ (flipper1_typed Γ)) (T_Thunk _ _ _ (flipper2_typed Γ))) as IE.
  pose proof (D_ImpE _ _ _ _ _ (D_AndE1 _ _ _ _ _ IE) (rel_pkg Γ Θ Φ)) as E.
  (* E : force (thunk flip₁) = force (thunk flip₂) *)
  eapply transC; [ apply symC; [ apply T_Force, T_Thunk, flipper1_typed | apply betaForce, flipper1_typed ] | ].
  eapply transC; [ exact E | apply betaForce, flipper2_typed ].
Qed.
