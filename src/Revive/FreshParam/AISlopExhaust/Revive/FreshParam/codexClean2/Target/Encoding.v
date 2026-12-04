(* Interpret FPL terms in the untyped CBPV realizers. The allocator and the
   interpretation of already allocated names are explicit parameters. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived Erase CtxEquiv.
From Revive.FreshParam.codexClean2.Target Require Export Language.
Import ListNotations.

Definition call f x := UApp (UForce f) x.
Definition call2 f x y := UApp (call f x) y.
Definition call3 f x y z := UApp (call2 f x y) z.
Definition up2 v := ren_uv (fun n => S (S n)) v.
Definition up3 v := ren_uv (fun n => S (S (S n))) v.
Definition packet s x := UThunk (URecProd s (UApp (UForce (var_uv 1)) (up2 x))).
Definition body s yes no := URecProd (ren_uv shift s)
  (call3 (var_uv 0) (var_uv 2) (up3 yes) (up3 no)).
Definition inspect s p yes no := call p (UThunk (ULam (body s yes no))).
Definition request s p m n := inspect s p (UThunk (ULam m)) (UThunk n).
Definition fresh allocator n := call allocator (UThunk (ULam n)).


Lemma packet_ren a s x : ren_uv a (packet s x)=packet (ren_uv a s) (ren_uv a x).
Proof. unfold packet,up2;cbn [ren_uv ren_uc];f_equal;f_equal;f_equal;rewrite !renRen_uv;apply extRen_uv;reflexivity. Qed.
Lemma packet_sub e s x : subst_uv e (packet s x)=packet (subst_uv e s) (subst_uv e x).
Proof. unfold packet,up2;cbn [subst_uv subst_uc];f_equal;f_equal;f_equal;rewrite renSubst_uv,substRen_uv;apply ext_uv;intro i;unfold up_uv_uv,funcomp,scons;cbn;rewrite renRen_uv;reflexivity. Qed.
Lemma rename_3 a x : ren_uv (up_ren (up_ren (up_ren a))) (up3 x)=up3 (ren_uv a x).
Proof. unfold up3;rewrite !renRen_uv;apply extRen_uv;reflexivity. Qed.
Lemma substitute_3 e x : subst_uv (up_uv_uv (up_uv_uv (up_uv_uv e))) (up3 x)=up3 (subst_uv e x).
Proof. unfold up3;rewrite renSubst_uv,substRen_uv;apply ext_uv;intros i;cbn. unfold up_uv_uv,funcomp,scons. cbn. rewrite !renRen_uv. apply extRen_uv;reflexivity. Qed.
Lemma request_ren a s p m n : ren_uc a (request s p m n)=request (ren_uv a s) (ren_uv a p) (ren_uc (up_ren a) m) (ren_uc a n).
Proof.
 unfold request,inspect,body,call3,call2,call;cbn [ren_uc ren_uv]. rewrite !rename_3.
 repeat first [reflexivity|solve [rewrite !renRen_uv;apply extRen_uv;reflexivity]|f_equal].
Qed.
Lemma request_sub e s p m n : subst_uc e (request s p m n)=request (subst_uv e s) (subst_uv e p) (subst_uc (up_uv_uv e) m) (subst_uc e n).
Proof.
 unfold request,inspect,body,call3,call2,call;cbn [subst_uc subst_uv]. rewrite !substitute_3.
 repeat first [reflexivity|solve [rewrite renSubst_uv,substRen_uv;apply ext_uv;reflexivity]|f_equal].
Qed.


Definition closedV (v : uv) := forall σ, subst_uv σ v = v.
Definition closedC (m : uc) := forall σ, subst_uc σ m = m.

Lemma closed_ren v : closedV v -> forall r, ren_uv r v = v.
Proof. intros K r; rewrite rinstInst'_uv; apply K. Qed.

(* An allocation implementation can depend on the syntactic payload type.
   The unrestricted implementation uses the same allocator at every site. *)
Fixpoint sitesV (v : vl) : list vty :=
  match v with
  | VPair x y | VInj x y => sitesV x ++ sitesV y
  | VThunk m => sitesC m
  | _ => []
  end
with sitesC (m : cm) : list vty :=
  match m with
  | Force v | Halt v => sitesV v
  | App m v | RecProd v m => sitesC m ++ sitesV v
  | Lam _ m | TLamV m | TLamC m | TAppV m _ | TAppC m _ | Fix _ m => sitesC m
  | RecB v p q => sitesV v ++ sitesC p ++ sitesC q
  | RecOSum k v p q => sitesV k ++ sitesV v ++ sitesC p ++ sitesC q
  | New A m => A :: sitesC m
  | Err => []
  end.

Lemma source_sites :
  (forall H G x A, PL ∣ H ∣ G ⊢v x : A -> sitesV x = []) /\
  (forall H G m B, PL ∣ H ∣ G ⊢c m : B -> sitesC m = []).
Proof.
  apply typed_ind; intros; try discriminate; cbn [sitesV sitesC];
    repeat match goal with H : ?xs = [] |- context[?xs] => rewrite H end; reflexivity.
Qed.

Lemma plugging_sites m n : sitesC m = sitesC n ->
  (forall K, sitesC (cplug K m) = sitesC (cplug K n)) /\
  (forall K, sitesV (vplug K m) = sitesV (vplug K n)).
Proof. intro hole; apply ctx_ind; cbn; congruence. Qed.

Definition context_sites K := sitesC (cplug K Err).
Lemma source_filling_sites K G m B : G ⊢PLc m : B -> sitesC (cplug K m) = context_sites K.
Proof. intro typed; apply plugging_sites; exact (proj2 source_sites _ _ _ _ typed). Qed.

Section indexed.
Variable allocator : vty -> uv.
Variable name : nat -> uv.

Fixpoint indexed_value (v : vl) : uv :=
  match v with
  | var_vl i => var_uv i | VTru => UTru | VFls => UFls
  | VPair x y => UPair (indexed_value x) (indexed_value y)
  | VThunk m => UThunk (indexed_computation m)
  | VName i => name i
  | VInj a x => packet (indexed_value a) (indexed_value x)
  end
with indexed_computation (m : cm) : uc :=
  match m with
  | Force v => UForce (indexed_value v)
  | Lam _ m => ULam (indexed_computation m) | App m x => UApp (indexed_computation m) (indexed_value x)
  | TLamV m | TLamC m | TAppV m _ | TAppC m _ => indexed_computation m
  | RecB v m n => URecB (indexed_value v) (indexed_computation m) (indexed_computation n)
  | RecProd v m => URecProd (indexed_value v) (indexed_computation m)
  | Halt v => UHalt (indexed_value v) | Err => UErr | Fix _ m => UFix (indexed_computation m)
  | New A m => fresh (allocator A) (indexed_computation m)
  | RecOSum a p m n => request (indexed_value a) (indexed_value p) (indexed_computation m) (indexed_computation n)
  end.

Lemma indexed_erases_source :
  (forall H G x A, PL ∣ H ∣ G ⊢v x : A -> indexed_value x = erv x) /\
  (forall H G m B, PL ∣ H ∣ G ⊢c m : B -> indexed_computation m = erc m).
Proof. apply typed_ind; intros; try discriminate; cbn; congruence. Qed.

End indexed.

Section compiler.
Variable allocator : uv.
Variable name : nat -> uv.
Definition value := indexed_value (fun _ => allocator) name.
Definition computation := indexed_computation (fun _ => allocator) name.
Lemma erases_source :
  (forall H G x A, PL ∣ H ∣ G ⊢v x : A -> value x = erv x) /\
  (forall H G m B, PL ∣ H ∣ G ⊢c m : B -> computation m = erc m).
Proof. exact (indexed_erases_source (fun _ => allocator) name). Qed.

Hypothesis closed_allocator : closedV allocator.
Hypothesis closed_names : forall i, closedV (name i).

Lemma fresh_ren r b :
  ren_uc r (fresh allocator b) = fresh allocator (ren_uc (up_ren r) b).
Proof. unfold fresh, call; cbn; now rewrite (closed_ren _ closed_allocator). Qed.

Lemma fresh_sub σ b :
  subst_uc σ (fresh allocator b) = fresh allocator (subst_uc (up_uv_uv σ) b).
Proof. unfold fresh, call; cbn; now rewrite closed_allocator. Qed.

Lemma rename :
  (forall v a b g, value (ren_vl a b g v) = ren_uv g (value v)) /\
  (forall m a b g, computation (ren_cm a b g m) = ren_uc g (computation m)).
Proof.
  apply vl_cm_ind; intros; cbn [value computation indexed_value indexed_computation ren_vl ren_cm ren_uv ren_uc];
    rewrite ?fresh_ren, ?packet_ren, ?request_ren, ?(closed_ren _ (closed_names _));
    try congruence; try (f_equal; eauto); eauto.
Qed.

Definition represents (g : nat -> vl) (σ : nat -> uv) := forall i, value (g i) = σ i.
Lemma bind_value g σ : represents g σ -> represents (up_vl_vl g) (up_uv_uv σ).
Proof. intros H [|i]; [reflexivity|]. unfold up_vl_vl,up_uv_uv,funcomp,scons; cbn; now rewrite (proj1 rename), H. Qed.
Lemma bind_vtype g σ : represents g σ -> represents (up_vty_vl g) σ.
Proof. intros H i; unfold up_vty_vl,funcomp; now rewrite (proj1 rename), rinstId'_uv, H. Qed.
Lemma bind_ctype g σ : represents g σ -> represents (up_cty_vl g) σ.
Proof. intros H i; unfold up_cty_vl,funcomp; now rewrite (proj1 rename), rinstId'_uv, H. Qed.

Lemma substitute :
  (forall v a b g σ, represents g σ -> value (subst_vl a b g v) = subst_uv σ (value v)) /\
  (forall m a b g σ, represents g σ -> computation (subst_cm a b g m) = subst_uc σ (computation m)).
Proof.
  apply vl_cm_ind; intros; cbn [value computation indexed_value indexed_computation subst_vl subst_cm subst_uv subst_uc];
    rewrite ?fresh_sub, ?packet_sub, ?request_sub, ?(closed_names _);
    first [reflexivity | solve [apply H] | solve [eauto using bind_value, bind_vtype, bind_ctype]
           | f_equal; solve [eauto using bind_value, bind_vtype, bind_ctype]].
Qed.

Lemma subst_one m v :
  computation (vsubst1 m v) = usubst1 (computation m) (value v).
Proof.
  unfold vsubst1, usubst1. apply (proj2 substitute). intros [|i]; reflexivity.
Qed.

Lemma subst_two m v w :
  computation (vsubst2 m v w) = usubst2 (computation m) (value v) (value w).
Proof.
  unfold vsubst2, usubst2. apply (proj2 substitute). intros [|[|i]]; reflexivity.
Qed.

Lemma types_erase m a b :
  computation (subst_cm a b var_vl m) = computation m.
Proof.
  rewrite (proj2 substitute m a b var_vl var_uv) by (intro; reflexivity).
  apply instId'_uc.
Qed.
End compiler.
