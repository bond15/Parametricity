(* A type variable in an open wrapper denotes a carrier together with a
   boundary operation. The computation constructor force x at abstract Q
   consults Q's operation. Giving Q its concrete boundary supplies exactly
   the transport that ordinary type substitution forgets. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
Import ListNotations.

Definition renaming := nat -> nat.
Record evidence := Evidence {
  carrierV : nat -> vty;
  carrierC : nat -> cty;
  useV : nat -> renaming -> renaming -> renaming -> vl -> cm -> cm;
  useC : nat -> renaming -> renaming -> renaming -> cm -> cm
}.
(* The three renamings transport the implementation under binders of value
   types, computation types, and terms. This permits evidence containing
   additional free program variables. *)
Definition under_terms (d : evidence) (lift : renaming) := Evidence
  (carrierV d) (carrierC d)
  (fun i a b r => useV d i a b (fun n => r (lift n)))
  (fun i a b r => useC d i a b (fun n => r (lift n))).

Definition under_value_type (d : evidence) := Evidence
  (up_vty_vty (carrierV d)) (up_vty_cty (carrierC d))
  (fun i a b r => match i with
    | 0 => fun v k => vsubst1 k v
    | S j => useV d j (fun n => a (S n)) b r
    end)
  (fun i a b r => useC d i (fun n => a (S n)) b r).

Definition under_comp_type (d : evidence) := Evidence
  (up_cty_vty (carrierV d)) (up_cty_cty (carrierC d))
  (fun i a b r => useV d i a (fun n => b (S n)) r)
  (fun i a b r => match i with
    | 0 => fun m => m
    | S j => useC d j a (fun n => b (S n)) r
    end).

Fixpoint value_boundary (d : evidence) (A : vty) (v : vl) (k : cm) : cm :=
  match A with
  | var_vty i => useV d i id id id v k
  | TProd X Y =>
      RecProd v (value_boundary (under_terms d (fun n => S (S n))) X (var_vl 1)
        (value_boundary (under_terms d (fun n => S (S (S n)))) Y (var_vl 1)
          (subst_cm var_vty var_cty
            (scons (VPair (var_vl 1) (var_vl 0))
              (fun n => var_vl (S (S (S (S n)))))) k)))
  | TU B => vsubst1 k (VThunk (comp_boundary d B (Force v)))
  | _ => vsubst1 k v
  end
with comp_boundary (d : evidence) (B : cty) (m : cm) : cm :=
  match B with
  | var_cty i => useC d i id id id m
  | TArr A C =>
      Lam (subst_vty (carrierV d) (carrierC d) (trV A))
        (value_boundary (under_terms d shift) A (var_vl 0)
          (comp_boundary (under_terms d (fun n => S (S n))) C
            (App (ren_cm id id (fun n => S (S n)) m) (var_vl 0))))
  | TAllV C =>
      TLamV (Lam (TCase (var_vty 0))
        (comp_boundary (under_terms (under_value_type d) shift) C
          (New (var_vty 0)
            (App (TAppV (ren_cm shift id (fun n => S (S n)) m)
                        (var_vty 0)) (var_vl 0)))))
  | TAllC C => TLamC (comp_boundary (under_comp_type d) C
                      (TAppC (ren_cm id shift id m) (var_cty 0)))
  | _ => m
  end.

Definition canonical (s : nat -> vty) (t : nat -> cty) : evidence :=
  Evidence (fun i => trV (s i)) (fun i => trC (t i))
    (fun i a b _ => Wv (ren_vty a b (s i)))
    (fun i a b _ => Wc (ren_cty a b (t i))).

Record presents (d : evidence) (s : nat -> vty) (t : nat -> cty) : Prop := Represents {
  type_V : forall i, carrierV d i = trV (s i);
  type_C : forall i, carrierC d i = trC (t i);
  action_V : forall i a b r v k, useV d i a b r v k = Wv (ren_vty a b (s i)) v k;
  action_C : forall i a b r m, useC d i a b r m = Wc (ren_cty a b (t i)) m
}.

Lemma canonical_presents s t : presents (canonical s t) s t.
Proof. constructor; reflexivity. Qed.
Lemma terms_present d s t r :
  presents d s t -> presents (under_terms d r) s t.
Proof. destruct 1; constructor; cbn; auto. Qed.

Lemma value_binder_presents d s t :
  presents d s t ->
  presents (under_value_type d) (up_vty_vty s) (up_vty_cty t).
Proof.
  destruct 1 as [TV TC V C]. constructor.
  - intros [|i]; cbn; [reflexivity|]. unfold funcomp. rewrite TV, (proj1 tr_ren). reflexivity.
  - intros i. cbn. unfold up_vty_cty, funcomp. rewrite TC, (proj2 tr_ren). reflexivity.
  - intros [|i] a b r v k; [reflexivity|]. cbn. unfold funcomp. rewrite V, renRen_vty. reflexivity.
  - intros i a b r m. cbn. unfold up_vty_cty, funcomp. rewrite C, renRen_cty. reflexivity.
Qed.
Lemma comp_binder_presents d s t :
  presents d s t ->
  presents (under_comp_type d) (up_cty_vty s) (up_cty_cty t).
Proof.
  destruct 1 as [TV TC V C]. constructor.
  - intros i. cbn. unfold up_cty_vty, funcomp. rewrite TV, (proj1 tr_ren). reflexivity.
  - intros [|i]; cbn; [reflexivity|]. unfold funcomp. rewrite TC, (proj2 tr_ren). reflexivity.
  - intros i a b r v k. cbn. unfold up_cty_vty, funcomp. rewrite V, renRen_vty. reflexivity.
  - intros [|i] a b r m; [reflexivity|]. cbn. unfold funcomp. rewrite C, renRen_cty. reflexivity.
Qed.

Theorem boundary_substitution :
  (forall A d s t, presents d s t -> forall v k,
     value_boundary d A v k = Wv (subst_vty s t A) v k) /\
  (forall B d s t, presents d s t -> forall m,
     comp_boundary d B m = Wc (subst_cty s t B) m).
Proof.
  apply vty_cty_ind; cbn [value_boundary comp_boundary subst_vty subst_cty Wv Wc]; intros.
  - rewrite (action_V _ _ _ H). now rewrite rinstId'_vty.
  - reflexivity.
  - rewrite (H _ _ _ (terms_present _ _ _ _ H1)), (H0 _ _ _ (terms_present _ _ _ _ H1)). reflexivity.
  - rewrite (H _ _ _ H0). reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite (action_C _ _ _ H). now rewrite rinstId'_cty.
  - reflexivity.
  - rewrite (H _ _ _ (terms_present _ _ _ _ H1)), (H0 _ _ _ (terms_present _ _ _ _ H1)).
    f_equal. rewrite (proj1 tr_subst). apply ext_vty; [apply (type_V _ _ _ H1)|apply (type_C _ _ _ H1)].
  - rewrite (H _ _ _ (terms_present _ _ _ _ (value_binder_presents _ _ _ H0))). reflexivity.
  - rewrite (H _ _ _ (comp_binder_presents _ _ _ H0)). reflexivity.
Qed.
Print Assumptions boundary_substitution.
