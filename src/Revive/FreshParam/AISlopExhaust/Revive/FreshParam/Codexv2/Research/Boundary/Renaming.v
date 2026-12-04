(* Equational proofs have a uniform action on all three de Bruijn sorts.
   The context traverses exactly the binders on the path to the hole. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate.
From Revive.FreshParam.Codex.Bridge Require Import ContextPath Stacks CloseApply.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel.
Import ListNotations.

Record renaming := ren { rv : nat->nat; rc : nat->nat; rx : nat->nat }.
Definition liftR b r := match b with
 | term => ren (rv r) (rc r) (up_ren (rx r))
 | valtype => ren (up_ren (rv r)) (rc r) (rx r)
 | comptype => ren (rv r) (up_ren (rc r)) (rx r)
 end.
Fixpoint liftRs bs r := match bs with []=>r | b::bs=>liftRs bs (liftR b r) end.
Definition rvty r := ren_vty (rv r) (rc r).
Definition rcty r := ren_cty (rv r) (rc r).
Definition rvl r := ren_vl (rv r) (rc r) (rx r).
Definition rcm r := ren_cm (rv r) (rc r) (rx r).
Definition valid r := ren_ok (rv r) (rc r) (rx r).

Fixpoint rename_c r C := match C with
 | CHole=>CHole | CForce V=>CForce (rename_v r V)
 | CLam A C=>CLam (rvty r A) (rename_c (liftR term r) C)
 | CAppL C v=>CAppL (rename_c r C) (rvl r v) | CAppR m C=>CAppR (rcm r m) (rename_v r C)
 | CTLamV C=>CTLamV (rename_c (liftR valtype r) C) | CTAppV C A=>CTAppV (rename_c r C) (rvty r A)
 | CTLamC C=>CTLamC (rename_c (liftR comptype r) C) | CTAppC C B=>CTAppC (rename_c r C) (rcty r B)
 | CRecB0 C m n=>CRecB0 (rename_v r C) (rcm r m) (rcm r n)
 | CRecB1 v C n=>CRecB1 (rvl r v) (rename_c r C) (rcm r n)
 | CRecB2 v m C=>CRecB2 (rvl r v) (rcm r m) (rename_c r C)
 | CRecProd0 C m=>CRecProd0 (rename_v r C) (rcm (liftR term (liftR term r)) m)
 | CRecProd1 v C=>CRecProd1 (rvl r v) (rename_c (liftR term (liftR term r)) C)
 | CHalt C=>CHalt (rename_v r C) | CFix B C=>CFix (rcty r B) (rename_c (liftR term r) C)
 | CNew A C=>CNew (rvty r A) (rename_c (liftR term r) C)
 | CRecOSum0 C v m n=>CRecOSum0 (rename_v r C) (rvl r v) (rcm (liftR term r) m) (rcm r n)
 | CRecOSum1 v C m n=>CRecOSum1 (rvl r v) (rename_v r C) (rcm (liftR term r) m) (rcm r n)
 | CRecOSum2 v w C n=>CRecOSum2 (rvl r v) (rvl r w) (rename_c (liftR term r) C) (rcm r n)
 | CRecOSum3 v w m C=>CRecOSum3 (rvl r v) (rvl r w) (rcm (liftR term r) m) (rename_c r C)
 end
with rename_v r C := match C with
 | VCPairL C w=>VCPairL (rename_v r C) (rvl r w)
 | VCPairR v C=>VCPairR (rvl r v) (rename_v r C)
 | VCThunk C=>VCThunk (rename_c r C)
 | VCInjL C w=>VCInjL (rename_v r C) (rvl r w)
 | VCInjR v C=>VCInjR (rvl r v) (rename_v r C)
 end.
Lemma rename_plug m :
 (forall C r, rcm r (cplug C m) = cplug (rename_c r C) (rcm (liftRs (cpath C) r) m)) /\
 (forall V r, rvl r (vplug V m) = vplug (rename_v r V) (rcm (liftRs (vpath V) r) m)).
Proof.
 apply ctx_ind;intros;cbn [cplug vplug cpath vpath liftRs rename_c rename_v].
 all: try reflexivity; match goal with
 | |- rcm _ _ = _ => unfold rcm at 1
 | |- rvl _ _ = _ => unfold rvl at 1 end;cbn [ren_cm ren_vl];f_equal;try reflexivity.
 all:match goal with H : forall _, _ |- _ = cplug (rename_c ?z _) _ => exact (H z)
 | H : forall _, _ |- _ = vplug (rename_v ?z _) _ => exact (H z) end.
Qed.
Lemma valid_term A Γ Δ r : valid r Γ Δ -> valid (liftR term r) (A::Γ) (rvty r A :: Δ).
Proof. apply ren_ok_cons. Qed.
Lemma valid_val Γ Δ r : valid r Γ Δ -> valid (liftR valtype r) (shiftV Γ) (shiftV Δ).
Proof. apply ren_ok_shiftV. Qed.
Lemma valid_comp Γ Δ r : valid r Γ Δ -> valid (liftR comptype r) (shiftC Γ) (shiftC Δ).
Proof. apply ren_ok_shiftC. Qed.
Lemma rvl_typed Γ Δ v A r : FPL ∣ [] ∣ Γ ⊢v v : A -> valid r Γ Δ -> FPL ∣ [] ∣ Δ ⊢v rvl r v : rvty r A.
Proof. intros HT HV. exact (proj1 (typed_ren FPL) [] Γ v A HT _ _ _ _ HV). Qed.
Lemma rcm_typed Γ Δ m B r : FPL ∣ [] ∣ Γ ⊢c m : B -> valid r Γ Δ -> FPL ∣ [] ∣ Δ ⊢c rcm r m : rcty r B.
Proof. intros HT HV. exact (proj2 (typed_ren FPL) [] Γ m B HT _ _ _ _ HV). Qed.
Lemma ren_apply_v r B A : rcty r (vinst B A) = vinst (rcty (liftR valtype r) B) (rvty r A).
Proof. apply ren_vinst. Qed.
Lemma ren_apply_c r B A : rcty r (cinst B A) = cinst (rcty (liftR comptype r) B) (rcty r A).
Proof. apply ren_cinst. Qed.

Lemma rename_context Γ B :
 (forall C Δ D, FPL ∣ Γ ⊢ B ⇝c C : Δ ⊢ D -> forall r Δ', valid r Δ Δ' ->
  exists Γ', valid (liftRs (cpath C) r) Γ Γ' /\
   FPL ∣ Γ' ⊢ rcty (liftRs (cpath C) r) B ⇝c rename_c r C : Δ' ⊢ rcty r D) /\
 (forall V Δ A, FPL ∣ Γ ⊢ B ⇝v V : Δ ⊢ A -> forall r Δ', valid r Δ Δ' ->
  exists Γ', valid (liftRs (vpath V) r) Γ Γ' /\
   FPL ∣ Γ' ⊢ rcty (liftRs (vpath V) r) B ⇝v rename_v r V : Δ' ⊢ rvty r A).
Proof.
 apply ctx_typed_ind;intros;cbn [cpath vpath liftRs rename_c rename_v].
 all:try solve [eexists;split;[eassumption|constructor]].
 all: match goal with IH : forall _ _, valid _ _ _ -> exists _, _, HR : valid ?r ?Γ ?Δ |- exists _, valid (liftRs _ ?z) _ _ /\ _ =>
 let R := constr:(IH z _ ltac:(repeat first [exact HR|apply valid_term|apply valid_val|apply valid_comp])) in
 destruct R as (Γh & HRh & HCtx);exists Γh;split;[exact HRh|] end.
 all: try rewrite ren_apply_v;try rewrite ren_apply_c.
 all: try solve [econstructor; first [eassumption|exact I|reflexivity|
 eapply rvl_typed;[eassumption|repeat (apply valid_term);eassumption]|
 eapply rcm_typed;[eassumption|repeat (apply valid_term);eassumption]]].
 all:repeat match goal with
 | Ht : FPL ∣ [] ∣ ?G ⊢c ?m : ?T, HR : valid ?r ?G0 ?D |- context[rcm ?z ?m] =>
 let Hnew := fresh in pose proof (rcm_typed G _ m T z Ht ltac:(repeat first [exact HR|apply valid_term|apply valid_val|apply valid_comp])) as Hnew;clear Ht
 | Ht : FPL ∣ [] ∣ ?G ⊢v ?m : ?T, HR : valid ?r ?G0 ?D |- context[rvl ?z ?m] =>
 let Hnew := fresh in pose proof (rvl_typed G _ m T z Ht ltac:(repeat first [exact HR|apply valid_term|apply valid_val|apply valid_comp])) as Hnew;clear Ht
 end.
 all:solve [econstructor;first [eassumption|reflexivity|exact I]].
Qed.

Lemma ren_wk r m :
 rcm (liftR term r) (ren_cm id id unscoped.shift m) =
 ren_cm id id unscoped.shift (rcm r m).
Proof. unfold rcm. rewrite !renRen_cm;apply extRen_cm;reflexivity. Qed.
Lemma ren_eta_arg r A m : rcm r (Lam A (atArg m)) = Lam (rvty r A) (atArg (rcm r m)).
Proof. unfold rcm,rvty,atArg. cbn [ren_cm ren_vl]. f_equal. f_equal. rewrite !renRen_cm;apply extRen_cm;reflexivity. Qed.
Lemma ren_eta_value r m : rcm r (TLamV (atV m)) = TLamV (atV (rcm r m)).
Proof. unfold rcm,atV;cbn [ren_cm ren_vty];f_equal;f_equal. rewrite !renRen_cm;apply extRen_cm;reflexivity. Qed.
Lemma ren_eta_computation r m : rcm r (TLamC (atC m)) = TLamC (atC (rcm r m)).
Proof. unfold rcm,atC;cbn [ren_cm ren_cty];f_equal;f_equal. rewrite !renRen_cm;apply extRen_cm;reflexivity. Qed.

Lemma ren_split r k : rcm (liftR term (liftR term r)) (split_k k) = split_k (rcm (liftR term r) k).
Proof.
 unfold rcm,split_k;rewrite substRen_cm renSubst_cm;apply ext_cm;intros [|i];reflexivity.
Qed.
Lemma ren_plug1 r k v : rcm r (vsubst1 k v) = vsubst1 (rcm (liftR term r) k) (rvl r v).
Proof. unfold rcm,vsubst1,rvl;rewrite substRen_cm renSubst_cm;apply ext_cm;intros [|i];reflexivity. Qed.
Lemma elementary_ren r m n : elementary m n -> elementary (rcm r m) (rcm r n).
Proof.
 induction 1 as [m n H|A m|A m|m|m|v k].
 - apply internal,pure_ren,H.
 - change (elementary (New (rvty r A) (rcm (liftR term r) (ren_cm id id unscoped.shift m))) (rcm r m)).
   rewrite ren_wk. apply drop.
 - rewrite ren_eta_arg. apply eta_arg.
 - rewrite ren_eta_value. apply eta_value.
 - rewrite ren_eta_computation. apply eta_computation.
 - rewrite ren_plug1. change (elementary (RecProd (rvl r v) (rcm (liftR term (liftR term r)) (split_k k))) (vsubst1 (rcm (liftR term r) k) (rvl r v))).
   rewrite ren_split. apply eta_product.
Qed.

Theorem equation_ren Γ B m n : equation Γ B m n -> forall r Δ,
 valid r Γ Δ -> equation Δ (rcty r B) (rcm r m) (rcm r n).
Proof.
 induction 1 as [Γ B m HT|Γ B m n E IH|Γ B m n k E1 IH1 E2 IH2|Γ B m n C Δ D E IH CT|Γ B m n HL HR Step|Γ B D v k Hv Hk];intros r Δ' V.
 - apply reflexivity_rule;eapply rcm_typed;eassumption.
 - apply symmetry_rule,IH,V.
 - eapply transitivity_rule;[apply IH1,V|apply IH2,V].
 - destruct (proj1 (rename_context _ _) _ _ _ CT r Δ' V) as (Δh & Vh & TC).
   rewrite (proj1 (rename_plug m) C r) (proj1 (rename_plug n) C r).
   eapply context_rule;[apply IH,Vh|exact TC].
 - apply equation_rule;[eapply rcm_typed|eapply rcm_typed|apply elementary_ren];eassumption.
 - rewrite !ren_plug1. eapply thunk_eta_rule;[exact (rvl_typed _ _ _ _ _ Hv V)|].
   exact (rcm_typed _ _ _ _ _ Hk (valid_term _ _ _ _ V)).
Qed.
Print Assumptions equation_ren.
