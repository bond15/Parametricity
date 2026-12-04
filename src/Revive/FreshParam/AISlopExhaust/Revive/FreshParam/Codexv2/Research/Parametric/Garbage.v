(* Normal forms for the native weakening equation new_A c.wk(m) = m.
   The only dynamic side condition is syntactic occurrence of the bound
   value variable. Occurrences underneath a thunk still count. *)
From Stdlib Require Import List Bool PeanoNat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import LocalPrograms.
Import ListNotations.
Definition mask (p:nat->bool) := scons false p.
Definition here (i:nat) := Nat.eqb i 0.
Fixpoint usedV (p:nat->bool) v := match v with
| var_vl i => p i | VPair x y | VInj x y => usedV p x || usedV p y
| VThunk m => usedC p m | _ => false end
with usedC (p:nat->bool) m := match m with
| Force v | Halt v => usedV p v | Lam _ m | Fix _ m | New _ m => usedC (mask p) m
| App m v => usedC p m || usedV p v
| TLamV m | TLamC m | TAppV m _ | TAppC m _ => usedC p m
| RecB v m n => usedV p v || usedC p m || usedC p n
| RecProd v m => usedV p v || usedC (mask (mask p)) m
| RecOSum k v m n => usedV p k || usedV p v || usedC (mask p) m || usedC p n
| Err => false end.

Definition discharge A m := if usedC here m then New A m else ren_cm id id Nat.pred m.
Fixpoint V v := match v with
| var_vl i=>var_vl i | VTru=>VTru | VFls=>VFls | VName n=>VName n
| VPair x y=>VPair (V x) (V y) | VThunk m=>VThunk (C m) | VInj k v=>VInj (V k) (V v) end
with C m := match m with
| Force v=>Force (V v) | Halt v=>Halt (V v) | Lam A m=>Lam A (C m)
| App m v=>App (C m) (V v) | TLamV m=>TLamV (C m) | TLamC m=>TLamC (C m)
| TAppV m A=>TAppV (C m) A | TAppC m B=>TAppC (C m) B
| RecB v m n=>RecB (V v) (C m) (C n) | RecProd v m=>RecProd (V v) (C m)
| Fix B m=>Fix B (C m) | Err=>Err | New A m=>discharge A (C m)
| RecOSum k v m n=>RecOSum (V k) (V v) (C m) (C n) end.

Lemma lifted_masks p q r : (forall i, p (r i)=q i) ->
 forall i,mask p (up_ren r i)=mask q i.
Proof. intros H [|i];[reflexivity|apply H]. Qed.
Theorem used_renaming :
 (forall v a b r p q, (forall i,p (r i)=q i) -> usedV p (ren_vl a b r v)=usedV q v) /\
 (forall m a b r p q, (forall i,p (r i)=q i) -> usedC p (ren_cm a b r m)=usedC q m).
Proof.
 apply syntax_induction;intros;cbn [usedV usedC ren_vl ren_cm];try reflexivity;
 try solve [auto 6 using lifted_masks];f_equal;auto 6 using lifted_masks.
 all:repeat match goal with |- _ || _ = _ || _ => f_equal end;auto 5 using lifted_masks.
Qed.

Lemma lifted_agree (p:nat->bool) f g :
 (forall i, p i=false -> f i=g i) ->
 forall i, mask p i=false -> up_ren f i=up_ren g i.
Proof. intros H [|i] E;[reflexivity|change (S (f i)=S (g i));f_equal;apply H,E]. Qed.
Theorem support :
 (forall v p,usedV p v=false -> forall a b f g,
   (forall i,p i=false -> f i=g i) -> ren_vl a b f v=ren_vl a b g v) /\
 (forall m p,usedC p m=false -> forall a b f g,
   (forall i,p i=false -> f i=g i) -> ren_cm a b f m=ren_cm a b g m).
Proof.
 apply syntax_induction;intros;cbn [usedV usedC ren_vl ren_cm] in *;
 repeat match goal with H:_ || _ = false |- _ => apply orb_false_iff in H;destruct H end;
 try reflexivity; f_equal;eauto 6 using lifted_agree.
Qed.

Lemma unused_unshift m : usedC here m=false ->
 m = ren_cm id id shift (ren_cm id id Nat.pred m).
Proof.
 intro E;rewrite renRen_cm. rewrite <-(rinstId'_cm m) at 1.
 apply (proj2 support m here E);intros [|i] H;[discriminate|reflexivity].
Qed.
Theorem discharge_shape A k : discharge A k = New A k \/
 exists body, k=ren_cm id id shift body /\ discharge A k=body.
Proof.
 unfold discharge;destruct (usedC here k) eqn:E;[auto|].
 right;eexists;split;[apply unused_unshift,E|reflexivity].
Qed.

Lemma no_use :
 (forall v p,(forall i,p i=false) -> usedV p v=false) /\
 (forall m p,(forall i,p i=false) -> usedC p m=false).
Proof.
 assert (W:forall p,(forall i,p i=false)->forall i,mask p i=false) by (intros p H [|i];[reflexivity|apply H]).
 apply syntax_induction;intros;cbn [usedV usedC];repeat rewrite orb_false_iff;intuition auto 6.
Qed.
Lemma discharge_weakening A m : discharge A (ren_cm id id shift m)=m.
Proof.
 unfold discharge;rewrite (proj2 used_renaming m id id shift here (fun _=>false)) by reflexivity.
 rewrite (proj2 no_use m _ ltac:(reflexivity)),renRen_cm;apply rinstId'_cm.
Qed.
Lemma discharge_renaming A m a b r :
 discharge (ren_vty a b A) (ren_cm a b (up_ren r) m) = ren_cm a b r (discharge A m).
Proof.
 unfold discharge;rewrite (proj2 used_renaming m a b (up_ren r) here here) by (intros [|i];reflexivity).
 destruct (usedC here m) eqn:E;[reflexivity|].
 rewrite !renRen_cm;apply (proj2 support _ here E);intros [|i] T;[discriminate|reflexivity].
Qed.
Theorem rename :
 (forall v a b r, V (ren_vl a b r v)=ren_vl a b r (V v)) /\
 (forall m a b r, C (ren_cm a b r m)=ren_cm a b r (C m)).
Proof.
 apply syntax_induction;intros;cbn [ren_vl ren_cm V C];try solve [f_equal;auto].
 rewrite H;apply discharge_renaming.
Qed.
Lemma fresh_is_literal :
 (forall S Γ v A, PL ∣ S ∣ Γ ⊢v v:A -> V (elabV true v)=v) /\
 (forall S Γ m B, PL ∣ S ∣ Γ ⊢c m:B -> C (elabC true m)=m).
Proof.
 apply (typed_ind PL);intros;try discriminate;cbn [V C elabV elabC insert];try congruence.
 rewrite (proj2 rename),discharge_weakening;congruence.
Qed.
Print Assumptions fresh_is_literal.

Definition tested (p q:nat->bool) (σ:nat->vl) := forall i,usedV p (σ i)=q i.
Lemma tested_v p q σ : tested p q σ -> tested (mask p) (mask q) (up_vl_vl σ).
Proof.
 intros H [|i];[reflexivity|].
 change (usedV (mask p) (ren_vl id id shift (σ i))=q i).
 rewrite (proj1 used_renaming _ _ _ _ _ p) by reflexivity;apply H.
Qed.
Lemma tested_tv p q σ : tested p q σ -> tested p q (up_vty_vl σ).
Proof.
 intros H i;unfold up_vty_vl,funcomp.
 rewrite (proj1 used_renaming _ _ _ _ _ p) by reflexivity;apply H.
Qed.
Lemma tested_tc p q σ : tested p q σ -> tested p q (up_cty_vl σ).
Proof.
 intros H i;unfold up_cty_vl,funcomp.
 rewrite (proj1 used_renaming _ _ _ _ _ p) by reflexivity;apply H.
Qed.
Theorem used_substitution :
 (forall v a b σ p q,tested p q σ -> usedV p (subst_vl a b σ v)=usedV q v) /\
 (forall m a b σ p q,tested p q σ -> usedC p (subst_cm a b σ m)=usedC q m).
Proof.
 apply syntax_induction;intros;cbn [usedV usedC subst_vl subst_cm];
 repeat match goal with |- _ || _ = _ || _ => f_equal end;
 auto 6 using tested_v,tested_tv,tested_tc.
Qed.

Lemma lift_fresh σ : tested here here (up_vl_vl σ).
Proof.
 intros [|i];[reflexivity|]. change (usedV here (ren_vl id id shift (σ i))=false).
 rewrite (proj1 used_renaming _ _ _ _ _ (fun _=>false)) by reflexivity.
 apply (proj1 no_use);reflexivity.
Qed.
Lemma through_weakening a b σ body :
 subst_cm (up_vl_vty a) (up_vl_cty b) (up_vl_vl σ) (ren_cm id id shift body) =
 ren_cm id id shift (subst_cm a b σ body).
Proof. rewrite renSubst_cm,substRen_cm;apply ext_cm;reflexivity. Qed.

Lemma discharge_substitution A m a b σ :
 discharge (subst_vty a b A) (subst_cm (up_vl_vty a) (up_vl_cty b) (up_vl_vl σ) m) =
 subst_cm a b σ (discharge A m).
Proof.
 destruct (usedC here m) eqn:E.
 - unfold discharge;rewrite (proj2 used_substitution m _ _ _ here here (lift_fresh σ)),E;reflexivity.
 - pose proof (unused_unshift _ E) as K.
   set (body:=ren_cm id id Nat.pred m) in *. unfold discharge at 2;rewrite E.
   change (discharge (subst_vty a b A) (subst_cm (up_vl_vty a) (up_vl_cty b) (up_vl_vl σ) m)=subst_cm a b σ body).
   rewrite K at 1. rewrite through_weakening,discharge_weakening;reflexivity.
Qed.

Theorem substitution :
 (forall v a b σ,V (subst_vl a b σ v)=subst_vl a b (fun i=>V (σ i)) (V v)) /\
 (forall m a b σ,C (subst_cm a b σ m)=subst_cm a b (fun i=>V (σ i)) (C m)).
Proof.
 apply syntax_induction;intros;cbn [V C subst_cm subst_vl];
 repeat match goal with H:forall _ _ _, _ = _ |- _ => rewrite H;clear H end;
 try reflexivity;
 try match goal with |- discharge _ _ = _ =>
   rewrite <-discharge_substitution;f_equal end;
 first [apply ext_cm|f_equal;apply ext_cm];try reflexivity;try reflexivity;
 intros [|[|i]];unfold up_vl_vl,up_vty_vl,up_cty_vl,funcomp;cbn;rewrite ?(proj1 rename);reflexivity.
Qed.
Print Assumptions substitution.
