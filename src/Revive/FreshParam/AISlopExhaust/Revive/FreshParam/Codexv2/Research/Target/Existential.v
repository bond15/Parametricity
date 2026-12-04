(* Representation independence for a Church existential of native FPL.
   Only elimination of the client at the representation type allocates a key. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Fresh TTSound TTBoundary WrapperSubst.
From Revive.FreshParam.Codexv2.Research.Target Require Import GenericPayload PayloadSyntax.
Import ListNotations.

Local Notation upQ := (ren_vty id unscoped.shift).
Definition fields V A := subst_vty (scons A var_vty) var_cty V.
Definition client V := TU (keyed_function (upQ V) (var_cty 0)).
Definition exists_type V := TAllC (TArr (client V) (var_cty 0)).
Definition send A v := consume (Force (var_vl 0)) (upQ A) (ren_vl id unscoped.shift unscoped.shift v).
Definition pack V A v := TLamC (Lam (client V) (send A v)).

Lemma lift_fields V A : fields (upQ V) (upQ A) = upQ (fields V A).
Proof. unfold fields;rewrite renSubst_vty substRen_vty;apply ext_vty;intros [|i];reflexivity. Qed.
Lemma send_typed Γ V A v : FPL ∣ [] ∣ Γ ⊢v v:fields V A ->
 FPL ∣ [] ∣ client V::shiftC Γ ⊢c send A v:var_cty 0.
Proof.
 intro H;unfold send,consume. eapply T_App with (A:=upQ (fields V A)).
 - unfold application. apply T_New;[reflexivity|].
   eapply T_App with (A:=TCase(upQ A));[|apply T_Var;reflexivity].
   rewrite -lift_fields. change (TArr (TCase (upQ A)) (TArr (fields (upQ V) (upQ A)) (var_cty 0))) with
    (vinst (TArr (TCase(var_vty 0))(TArr (upQ V)(var_cty 0))) (upQ A)).
   apply T_TAppV;[exact I|apply T_Force,T_Var;reflexivity].
 - replace (ren_vl id unscoped.shift unscoped.shift v) with
   (ren_vl id id unscoped.shift (ren_vl id unscoped.shift id v)) by (rewrite renRen_vl;apply extRen_vl;reflexivity).
   apply typed_wk. apply (typed_shiftC FPL []),H.
Qed.
Lemma pack_typed Γ V A v : FPL ∣ [] ∣ Γ ⊢v v:fields V A -> FPL ∣ [] ∣ Γ ⊢c pack V A v:exists_type V.
Proof. intros H;apply T_TLamC,T_Lam;[exact I|apply send_typed,H]. Qed.
Lemma send_closed ζ A v D k : comp (push (typeC ζ D) k) (send A v)=
 consume (Force k) (subst_vty (tv ζ) (WrapperSubst.tc ζ) A) (value ζ v).
Proof.
 unfold send,consume,comp,push,typeC,value;change application with fresh_app.
 cbn [subst_cm tv WrapperSubst.tc WrapperSubst.val]. rewrite subst_fresh_app.
 cbn [subst_cm subst_vl scons]. f_equal.
 - f_equal. rewrite renSubst_vty;apply ext_vty;reflexivity.
 - rewrite renSubst_vl. apply ext_vl;reflexivity.
Qed.
Lemma open_package ζ V A v D k :
 pure_steps (App (TAppC (comp ζ (pack V A v)) D) k)
   (consume (Force k) (subst_vty (tv ζ) (WrapperSubst.tc ζ) A) (value ζ v)).
Proof.
 unfold pack. eapply PS_cons;[intro h;apply S_App,S_BetaC|].
 change (pure_steps (App (tsubstC (subst_cm (up_cty_vty (tv ζ)) (up_cty_cty (WrapperSubst.tc ζ)) (up_cty_vl (WrapperSubst.val ζ)) (Lam (client V) (send A v))) D) k) (consume (Force k) (subst_vty (tv ζ) (WrapperSubst.tc ζ) A) (value ζ v))).
 rewrite sub_tyC. eapply PS_cons;[intro h;apply S_Beta|].
 change (pure_steps (vsubst1 (subst_cm (up_vl_vty (tv (typeC ζ D))) (up_vl_cty (WrapperSubst.tc (typeC ζ D))) (up_vl_vl (WrapperSubst.val (typeC ζ D))) (send A v)) k) (consume (Force k) (subst_vty (tv ζ) (WrapperSubst.tc ζ) A) (value ζ v))).
 rewrite sub_vl1. rewrite -(send_closed ζ A v D k);constructor.
Qed.

Section relation.
Context `{fplG Σ}.
(* The relation may depend on the surrounding related environments. *)
Definition representations Γ V v w :=
 forall δ ζ ξ, G true Γ δ (WrapperSubst.val ζ) (WrapperSubst.val ξ) ⊢
   ∃ R:VR,tV true V (kconsV R δ) (value ζ v,value ξ w).

Lemma force_client B δ k l : tV true (TU B) δ (k,l) -∗ tC true B δ (Force k) (Force l).
Proof.
 iDestruct 1 as (m n E) "#R";injection E as -> ->.
 iApply (TT_expand _ _ _ m n);[apply pure_force|apply pure_force|iExact "R"].
Qed.

Lemma packages_related Γ V A C v w : representations Γ V v w ->
 ⊢ qC true Γ (pack V A v) (pack V C w) (exists_type V).
Proof.
 intros Rep. iIntros "!>" (δ ζ ξ) "#G". iDestruct (Rep δ ζ ξ with "G") as (R) "#F".
 unfold exists_type;rewrite tC_allC;iIntros "!>" (D E K). rewrite tC_arr;iIntros "!>" (k l) "#Client".
 iApply (TT_expand _ _ _ _ _ (open_package ζ V A v D k) (open_package ξ V C w E l)).
 iApply (fresh_eliminate_TT (upQ V) (var_cty 0) (kconsC K δ) _ _ _ _ R with "[Client] []").
 - iApply force_client;iExact "Client".
 - change (tV true (upQ V) (kconsV R (kconsC K δ))) with (tV true (upQ V) (kconsC K (kconsV R δ))).
   rewrite kshiftc_V;iExact "F".
Qed.
End relation.
Theorem representation_independence Γ V A C v w :
 FPL ∣ [] ∣ Γ ⊢v v:fields V A -> FPL ∣ [] ∣ Γ ⊢v w:fields V C ->
 (forall Σ (H:fplG Σ), @representations Σ H Γ V v w) ->
 (forall Σ (H:fplG Σ), @representations Σ H Γ V w v) ->
 ctx_equiv FPL Γ (pack V A v) (pack V C w) (exists_type V).
Proof. intros L K R S;apply native_sound;[apply pack_typed,L|apply pack_typed,K|intros;apply packages_related,R|intros;apply packages_related,S]. Qed.
Print Assumptions representation_independence.

(* A package stores an abstract state together with an operation that
   reports one bit of that state. The second implementation pads the state
   with another bit. Its method projects before reporting. *)
Definition interface := TProd (var_vty 0) (TU (TArr (var_vty 0) TObs)).
Definition carrier (plain:bool) := if plain then TBool else TProd TBool TBool.
Definition state (plain:bool) b padding := if plain then b else VPair b padding.
Definition reader (plain:bool) :=
 if plain then Lam TBool (Halt (var_vl 0))
 else Lam (TProd TBool TBool) (RecProd (var_vl 0) (Halt (var_vl 1))).
Definition implementation d := VPair (state d VTru VFls) (VThunk (reader d)).
Lemma read_steps d b pad : pure_steps (App (reader d) (state d b pad)) (Halt b).
Proof.
 destruct d;cbn [reader state];eapply PS_cons;[intro;apply S_Beta| |intro;apply S_Beta|].
 - constructor.
 - eapply PS_cons;[intro;apply S_RecProd|]. unfold vsubst1,vsubst2;cbn;constructor.
Qed.
Lemma typed_implementation Γ d : FPL ∣ [] ∣ Γ ⊢v implementation d:fields interface (carrier d).
Proof.
 destruct d; cbn [implementation reader state fields interface carrier subst_vty subst_cty scons];apply T_Pair.
 - apply T_True.
 - apply T_Thunk,T_Lam;[exact I|apply T_Halt,T_Var;reflexivity].
 - apply T_Pair;[apply T_True|apply T_False].
 - apply T_Thunk,T_Lam;[exact I|eapply T_RecProd;[apply T_Var;reflexivity|apply T_Halt,T_Var;reflexivity]].
Qed.
Lemma closed_implementation ζ d : value ζ (implementation d)=implementation d.
Proof. destruct d;reflexivity. Qed.

Section example.
Context `{fplG Σ}.
Definition state_rel d : @VR Σ := fun p => ⌜exists b pad, (b=VTru \/ b=VFls) /\
 p=(state d b pad,state (negb d) b pad)⌝%I.
Lemma report_bit δ b : b=VTru \/ b=VFls -> ⊢ tC true TObs δ (Halt b) (Halt b).
Proof.
 intro B;iIntros "!>" (s t) "%U";injection U as -> ->.
 cbn [run]. iApply (OE_term (TVHalt b) (TVHalt b));right;exists b;auto.
Qed.
Lemma related_readers δ d : ⊢ tC true (TArr (var_vty 0) TObs) (kconsV (state_rel d) δ)
  (reader d) (reader (negb d)).
Proof.
 rewrite tC_arr;iIntros "!>" (x y) "#XY".
 iDestruct "XY" as %(b&pad&V&E). injection E as -> ->.
 iApply (TT_expand _ _ _ (Halt b) (Halt b) (read_steps d b pad)(read_steps (negb d) b pad)).
 iApply report_bit;exact V.
Qed.
Theorem represented_states Γ d : representations Γ interface (implementation d) (implementation (negb d)).
Proof.
 intros δ ζ ξ;iIntros "_";rewrite !closed_implementation. iExists (state_rel d).
 iExists _,_,_,_;iSplit;[done|];iSplit.
 - iModIntro;iPureIntro;exists VTru,VFls;split;[left|];reflexivity.
 - iExists _,_;iSplit;[done|]. iApply related_readers.
Qed.
End example.
Theorem boolean_and_pair Γ : ctx_equiv FPL Γ
 (pack interface (carrier true) (implementation true))
 (pack interface (carrier false) (implementation false)) (exists_type interface).
Proof.
 apply representation_independence;[apply typed_implementation|apply typed_implementation|intros;apply (represented_states Γ true)|intros;apply (represented_states Γ false)].
Qed.
Print Assumptions boolean_and_pair.
