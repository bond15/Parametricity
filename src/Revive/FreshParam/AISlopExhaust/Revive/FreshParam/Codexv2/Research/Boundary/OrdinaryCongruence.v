(* Compatibility of equality certificates with the ordinary program
   constructors. Abstraction of the dynamic carrier commutes with all
   contexts; beneath a value-type binder its fresh index moves from 0 to 1. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived Safety.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Reindex ProofRenaming.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import ProgramTemplates UniformContexts UniformOperations.
Import ListNotations.

Lemma reflexive_v G A x : vtyped FPL [] G x A -> ordinaryV x -> val_eq G A x x.
Proof. intros T O;constructor;try assumption;apply D_Refl;exact (proj1 abstract_typed _ _ _ _ T O _ basic_pl). Qed.
Lemma reflexive_c G B x : ctyped FPL [] G x B -> ordinaryC x -> comp_eq G B x x.
Proof. intros T O;apply reflexive_v;[constructor|];assumption. Qed.
Lemma transitive_v G A x y z : val_eq G A x y -> val_eq G A y z -> val_eq G A x z.
Proof. intros P Q;constructor;[exact (left_type P)|exact (right_type Q)|exact (left_ordinary P)|exact (right_ordinary Q)|
 eapply eq_trans;[exact (symbolic P)|exact (symbolic Q)|exact (typed_left _ _ _ _ P)]]. Qed.
Lemma c_left G B x y : comp_eq G B x y -> ctyped FPL [] G x B.
Proof. intro E;pose proof (left_type E) as T;now inversion T. Qed.
Lemma c_right G B x y : comp_eq G B x y -> ctyped FPL [] G y B.
Proof. intro E;pose proof (right_type E) as T;now inversion T. Qed.
Lemma cl G B x y : comp_eq G B x y -> map (typeV schematic) G ⊢PLc comp schematic x : typeC schematic B.
Proof. intro E;pose proof (typed_left _ _ _ _ E) as T;now inversion T. Qed.
Lemma cr G B x y : comp_eq G B x y -> map (typeV schematic) G ⊢PLc comp schematic y : typeC schematic B.
Proof. intro E;pose proof (typed_right _ _ _ _ E) as T;now inversion T. Qed.
Lemma build_c G B x y : ctyped FPL [] G x B -> ctyped FPL [] G y B -> ordinaryC x -> ordinaryC y ->
 map (typeV schematic) G ⨾ [] ⨾ [] ⊩ PEqC (typeC schematic B) (comp schematic x) (comp schematic y) ->
 comp_eq G B x y.
Proof. intros;constructor;try assumption;constructor;assumption. Qed.

Lemma pair_congruence G A D p q r s : val_eq G A p q -> val_eq G D r s ->
 val_eq G (TProd A D) (VPair p r) (VPair q s).
Proof.
 intros S V. apply (template G [A;D] (args2 p r) (args2 q s) (VPair (var_vl 0) (var_vl 1))).
 - constructor;apply T_Var;reflexivity.
 - split;exact I.
 - split;[exact (left_ordinary S)|exact (left_ordinary V)].
 - split;[exact (right_ordinary S)|exact (right_ordinary V)].
 - intros [|[|i]] K;cbn in K;auto;inversion K;inversion H0.
 - exact (args2_slot _ _ _ _ _ _ _ S V).
Qed.

Definition args1 x := scons x var_vl.
Lemma one_slot G A x y : val_eq G A x y -> slots G [A] (args1 x) (args1 y).
Proof. intros X [|[|i]] B K;[now injection K as <-|discriminate|discriminate]. Qed.
Ltac one_tail := intros [|i] K;[inversion K|reflexivity].
Lemma force_congruence G B x y : val_eq G (TU B) x y -> comp_eq G B (Force x) (Force y).
Proof.
 intro E;apply (template G [TU B] (args1 x) (args1 y) (VThunk (Force (var_vl 0)))).
 - constructor;apply T_Force,T_Var;reflexivity.
 - exact I.
 - exact (left_ordinary E).
 - exact (right_ordinary E).
 - one_tail.
 - exact (one_slot _ _ _ _ E).
Qed.
Lemma halt_congruence G x y : val_eq G TBool x y -> comp_eq G TObs (Halt x) (Halt y).
Proof.
 intro E;apply (template G [TBool] (args1 x) (args1 y) (VThunk (Halt (var_vl 0)))).
 - constructor;apply T_Halt,T_Var;reflexivity.
 - exact I.
 - exact (left_ordinary E).
 - exact (right_ordinary E).
 - one_tail.
 - exact (one_slot _ _ _ _ E).
Qed.

Lemma lam_congruence G A B x y : comp_eq (A::G) B x y -> comp_eq G (TArr A B) (Lam A x) (Lam A y).
Proof.
 intro E. apply build_c;[apply T_Lam;[exact I|apply (c_left _ _ _ _ E)]|
 apply T_Lam;[exact I|apply (c_right _ _ _ _ E)]|exact (left_ordinary E)|exact (right_ordinary E)|].
 apply D_XiLam;[constructor;apply T_Thunk;first [exact (cl _ _ _ _ E)|exact (cr _ _ _ _ E)]|exact (symbolic E)].
Qed.
Lemma app_congruence G A B p q x y : comp_eq G (TArr A B) p q -> val_eq G A x y ->
 comp_eq G B (App p x) (App q y).
Proof.
 intros F E. apply build_c.
 - eapply T_App;[apply (c_left _ _ _ _ F)|exact (left_type E)].
 - eapply T_App;[apply (c_right _ _ _ _ F)|exact (right_type E)].
 - split;[exact (left_ordinary F)|exact (left_ordinary E)].
 - split;[exact (right_ordinary F)|exact (right_ordinary E)].
 - eapply eq_trans;[eapply D_CongApp;[exact (symbolic F)|exact (typed_left _ _ _ _ E)]|
   eapply unary_arg;[exact (cr _ _ _ _ F)|exact (typed_left _ _ _ _ E)|exact (symbolic E)]|
   apply T_Thunk;eapply T_App;[exact (cl _ _ _ _ F)|exact (typed_left _ _ _ _ E)]].
Qed.

Lemma output_vty e a b A : aligned id id a b schematic e -> typeV e A = ren_vty a b (typeV schematic A).
Proof. intro F;pose proof (at_vty _ _ _ _ _ _ A F) as H;now rewrite rinstId'_vty in H. Qed.
Lemma output_cty e a b B : aligned id id a b schematic e -> typeC e B = ren_cty a b (typeC schematic B).
Proof. intro F;pose proof (at_cty _ _ _ _ _ _ B F) as H;now rewrite rinstId'_cty in H. Qed.
Lemma output_comp e a b p : aligned id id a b schematic e -> comp e p=ren_cm a b id (comp schematic p).
Proof. intro F;pose proof (proj2 at_program p _ _ _ _ id _ _ F) as H;now rewrite rinstId'_cm in H. Qed.
Lemma move_carrier G B p q e a b : aligned id id a b schematic e -> comp_eq G B p q ->
 map (typeV e) G ⨾ [] ⨾ [] ⊩ PEqC (typeC e B) (comp e p) (comp e q).
Proof.
 intros F E. pose proof (rename_derivation _ _ _ _ (symbolic E) a b) as R.
 change (map (ren_vty a b) (map (typeV schematic) G) ⨾ [] ⨾ [] ⊩ RelationRenaming.tyren a b (PEqC (typeC schematic B) (comp schematic p) (comp schematic q))) in R.
 rewrite tyren_PEqC,map_map in R. rewrite (output_cty _ _ _ _ F),!(output_comp _ _ _ _ F).
 erewrite map_ext with (g:=fun x=>ren_vty a b (typeV schematic x)) by (intro;apply output_vty,F). exact R.
Qed.
Definition exchange i := match i with 0=>1 | 1=>0 | S(S j)=>S(S j) end.
Lemma exchange_value_binder : aligned id id exchange id schematic (liftV schematic).
Proof. repeat split;intros [|[|i]];reflexivity. Qed.
Lemma ambient_comp_binder : aligned id id id id schematic (liftC schematic).
Proof. repeat split;intros [|[|i]];reflexivity. Qed.
Lemma lamv_congruence G B p q : comp_eq (shiftV G) B p q -> comp_eq G (TAllV B) (TLamV p) (TLamV q).
Proof.
 intro E. apply build_c;[apply T_TLamV;exact (c_left _ _ _ _ E)|apply T_TLamV;exact (c_right _ _ _ _ E)|
 exact (left_ordinary E)|exact (right_ordinary E)|].
 apply D_XiTLamV;rewrite <-map_wkV.
 - constructor;apply T_Thunk;[exact (proj2 abstract_typed _ _ _ _ (c_left _ _ _ _ E) (left_ordinary E) _ (plenvV _ basic_pl))|
 exact (proj2 abstract_typed _ _ _ _ (c_right _ _ _ _ E) (right_ordinary E) _ (plenvV _ basic_pl))].
 - exact (move_carrier _ _ _ _ _ _ _ exchange_value_binder E).
Qed.
Lemma lamc_congruence G B p q : comp_eq (shiftC G) B p q -> comp_eq G (TAllC B) (TLamC p) (TLamC q).
Proof.
 intro E. apply build_c;[apply T_TLamC;exact (c_left _ _ _ _ E)|apply T_TLamC;exact (c_right _ _ _ _ E)|
 exact (left_ordinary E)|exact (right_ordinary E)|].
 apply D_XiTLamC;rewrite <-map_wkC.
 - constructor;apply T_Thunk;[exact (proj2 abstract_typed _ _ _ _ (c_left _ _ _ _ E) (left_ordinary E) _ (plenvC _ basic_pl))|
 exact (proj2 abstract_typed _ _ _ _ (c_right _ _ _ _ E) (right_ordinary E) _ (plenvC _ basic_pl))].
 - exact (move_carrier _ _ _ _ _ _ _ ambient_comp_binder E).
Qed.

Lemma instv_congruence G B A p q : comp_eq G (TAllV B) p q ->
 comp_eq G (vinst B A) (TAppV p A) (TAppV q A).
Proof.
 intro E. apply build_c;[eapply T_TAppV;[exact I|exact (c_left _ _ _ _ E)]|eapply T_TAppV;[exact I|exact (c_right _ _ _ _ E)]|
 exact (left_ordinary E)|exact (right_ordinary E)|].
 rewrite abs_vinst;eapply D_CongTAppV;[exact (symbolic E)|apply goodV,basic_pl].
Qed.
Lemma instc_congruence G B C p q : comp_eq G (TAllC B) p q ->
 comp_eq G (cinst B C) (TAppC p C) (TAppC q C).
Proof.
 intro E. apply build_c;[eapply T_TAppC;[exact I|exact (c_left _ _ _ _ E)]|eapply T_TAppC;[exact I|exact (c_right _ _ _ _ E)]|
 exact (left_ordinary E)|exact (right_ordinary E)|].
 rewrite abs_cinst;eapply D_CongTAppC;[exact (symbolic E)|apply goodC,basic_pl].
Qed.
Lemma fix_congruence G B p q : comp_eq (TU B::G) B p q ->
 comp_eq G B (Fix B p) (Fix B q).
Proof.
 intro E;apply build_c;[apply T_Fix;[exact I|exact (c_left _ _ _ _ E)]|apply T_Fix;[exact I|exact (c_right _ _ _ _ E)]|
 exact (left_ordinary E)|exact (right_ordinary E)|].
 apply D_XiFix;[constructor;apply T_Thunk;first [exact (cl _ _ _ _ E)|exact (cr _ _ _ _ E)]|exact (symbolic E)].
Qed.

Lemma subst_wk_cm m x : subst_cm var_vty var_cty (scons x var_vl) (ren_cm id id shift m)=m.
Proof. pose proof (subst_vl_shift (VThunk m) x) as P;now injection P. Qed.
Lemma wk_c G A k B : G ⊢PLc k:B -> A::G ⊢PLc ren_cm id id shift k:B.
Proof. intro T;pose proof (weakenV _ A _ _ (T_Thunk _ _ _ _ _ T)) as W;now inversion W. Qed.

Lemma select_input G B x y m n : G ⊢PLv x:TBool -> G ⊢PLc m:B -> G ⊢PLc n:B ->
 G ⨾ [] ⨾ [] ⊩ PEq TBool x y -> G ⨾ [] ⨾ [] ⊩ PEqC B (RecB x m n) (RecB y m n).
Proof.
 intros X M N E. pose (k:=VThunk (RecB (var_vl 0) (ren_cm id id shift m) (ren_cm id id shift n))).
 assert (K : TBool::G ⊢PLv k:TU B) by (apply T_Thunk,T_RecB;[apply T_Var;reflexivity|apply wk_c,M|apply wk_c,N]).
 assert (S' : forall z, subst_vl var_vty var_cty (scons z var_vl) k = VThunk (RecB z m n)).
 { intro z;unfold k;cbn;now rewrite !subst_wk_cm. }
 unfold PEqC;rewrite <-(S' x),<-(S' y). eapply eq_cong;[exact K|rewrite S';apply T_Thunk,T_RecB;assumption|exact E].
Qed.
Lemma select_congruence G B x y m m' n n' : val_eq G TBool x y -> comp_eq G B m m' -> comp_eq G B n n' ->
 comp_eq G B (RecB x m n) (RecB y m' n').
Proof.
 intros E M N;apply build_c.
 - apply T_RecB;[exact (left_type E)|exact (c_left _ _ _ _ M)|exact (c_left _ _ _ _ N)].
 - apply T_RecB;[exact (right_type E)|exact (c_right _ _ _ _ M)|exact (c_right _ _ _ _ N)].
 - repeat split;[exact (left_ordinary E)|exact (left_ordinary M)|exact (left_ordinary N)].
 - repeat split;[exact (right_ordinary E)|exact (right_ordinary M)|exact (right_ordinary N)].
 - eapply eq_trans;[eapply select_input;[exact (typed_left _ _ _ _ E)|exact (cl _ _ _ _ M)|exact (cl _ _ _ _ N)|exact (symbolic E)]|
   apply D_CongRecB;[exact (typed_right _ _ _ _ E)|exact (symbolic M)|exact (symbolic N)]|
   apply T_Thunk,T_RecB;[exact (typed_left _ _ _ _ E)|exact (cl _ _ _ _ M)|exact (cl _ _ _ _ N)]].
Qed.

Definition under_two := up_ren (up_ren shift).
Lemma wk_two G A D Z B k : D::A::G ⊢PLc k:B -> D::A::Z::G ⊢PLc ren_cm id id under_two k:B.
Proof.
 intro T. pose proof (proj2 (typed_ren PL) [] _ _ _ T id id under_two (D::A::Z::G)) as W;rewrite rinstId'_cty in W.
 apply W. intros [|[|i]];unfold under_two;cbn;[now rewrite rinstId'_vty|now rewrite rinstId'_vty|].
 destruct (nth_error G i);cbn;[now rewrite rinstId'_vty|reflexivity].
Qed.
Lemma fill_split_template k x :
 subst_cm (up_vl_vty (up_vl_vty var_vty)) (up_vl_cty (up_vl_cty var_cty)) (up_vl_vl (up_vl_vl (scons x var_vl)))
   (ren_cm id id under_two k)=k.
Proof. rewrite renSubst_cm;apply idSubst_cm;try reflexivity;intros [|[|i]];reflexivity. Qed.
Lemma split_input G A D B x y k : G ⊢PLv x:TProd A D -> D::A::G ⊢PLc k:B ->
 G ⨾ [] ⨾ [] ⊩ PEq (TProd A D) x y -> G ⨾ [] ⨾ [] ⊩ PEqC B (RecProd x k) (RecProd y k).
Proof.
 intros X T E. pose (c:=VThunk (RecProd (var_vl 0) (ren_cm id id under_two k))).
 assert (C : TProd A D::G ⊢PLv c:TU B).
 { apply T_Thunk;eapply T_RecProd;[apply T_Var;reflexivity|apply wk_two,T]. }
 assert (S' : forall z, subst_vl var_vty var_cty (scons z var_vl) c = VThunk (RecProd z k)).
 { intro z;unfold c;cbn [subst_vl subst_cm];rewrite fill_split_template;reflexivity. }
 unfold PEqC;rewrite <-(S' x),<-(S' y). eapply eq_cong;[exact C|rewrite S';apply T_Thunk;eapply T_RecProd;eassumption|exact E].
Qed.
Lemma split_congruence G A D B x y m n : val_eq G (TProd A D) x y -> comp_eq (D::A::G) B m n ->
 comp_eq G B (RecProd x m) (RecProd y n).
Proof.
 intros E M;apply build_c.
 - eapply T_RecProd;[exact (left_type E)|exact (c_left _ _ _ _ M)].
 - eapply T_RecProd;[exact (right_type E)|exact (c_right _ _ _ _ M)].
 - split;[exact (left_ordinary E)|exact (left_ordinary M)].
 - split;[exact (right_ordinary E)|exact (right_ordinary M)].
 - eapply eq_trans;[eapply split_input;[exact (typed_left _ _ _ _ E)|exact (cl _ _ _ _ M)|exact (symbolic E)]|
   eapply D_XiProd;[exact (typed_right _ _ _ _ E)|exact (symbolic M)]|
   apply T_Thunk;eapply T_RecProd;[exact (typed_left _ _ _ _ E)|exact (cl _ _ _ _ M)]].
Qed.
Print Assumptions lamv_congruence.
Print Assumptions split_congruence.
