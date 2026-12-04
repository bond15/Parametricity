(* A type-directed translation on ordinary PL typing derivations. Values
   stay at their ordinary type for the constructor that consumes them.
   Computation premises are imported; every computation conclusion is
   exported. The two adapters cancel wherever producer meets consumer. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Reentry OpenAdapters Adapters WrapperSubst Stacks.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import
 Kernel Universal Patterns Congruence Values Environments Retraction Linking.
Import ListNotations.
Definition exportC := cross_program false true.
Definition importC := cross_program true false.

(* The graph is indexed by a typing judgment: an unannotated error can
   legitimately occur at more than one type. *)
Inductive localV : list vty -> vl -> vty -> vl -> Prop :=
| LV_var Γ i A : nth_error Γ i=Some A -> localV Γ (var_vl i) A (var_vl i)
| LV_true Γ : localV Γ VTru TBool VTru
| LV_false Γ : localV Γ VFls TBool VFls
| LV_pair Γ v w A D p q : localV Γ v A p -> localV Γ w D q -> localV Γ (VPair v w) (TProd A D) (VPair p q)
| LV_thunk Γ m B p : localC Γ m B p -> localV Γ (VThunk m) (TU B) (VThunk (importC Γ B p))
with localC : list vty -> cm -> cty -> cm -> Prop :=
| LC_force Γ v B x : localV Γ v (TU B) x -> localC Γ (Force v) B (exportC Γ B (Force x))
| LC_lam Γ A m B p : plV A=true -> localC (A::Γ) m B p ->
 localC Γ (Lam A m) (TArr A B) (exportC Γ (TArr A B) (Lam A (importC (A::Γ) B p)))
| LC_app Γ m v A B p x : localC Γ m (TArr A B) p -> localV Γ v A x ->
 localC Γ (App m v) B (exportC Γ B (App (importC Γ (TArr A B) p) x))
| LC_absV Γ m B p : localC (shiftV Γ) m B p ->
 localC Γ (TLamV m) (TAllV B) (exportC Γ (TAllV B) (TLamV (importC (shiftV Γ) B p)))
| LC_instV Γ m B A p : plV A=true -> localC Γ m (TAllV B) p ->
 localC Γ (TAppV m A) (vinst B A) (exportC Γ (vinst B A) (TAppV (importC Γ (TAllV B) p) A))
| LC_absC Γ m B p : localC (shiftC Γ) m B p ->
 localC Γ (TLamC m) (TAllC B) (exportC Γ (TAllC B) (TLamC (importC (shiftC Γ) B p)))
| LC_instC Γ m B A p : plC A=true -> localC Γ m (TAllC B) p ->
 localC Γ (TAppC m A) (cinst B A) (exportC Γ (cinst B A) (TAppC (importC Γ (TAllC B) p) A))
| LC_if Γ v m n B x p q : localV Γ v TBool x -> localC Γ m B p -> localC Γ n B q ->
 localC Γ (RecB v m n) B (exportC Γ B (RecB x (importC Γ B p) (importC Γ B q)))
| LC_split Γ v m A D B x p : localV Γ v (TProd A D) x -> localC (D::A::Γ) m B p ->
 localC Γ (RecProd v m) B (exportC Γ B (RecProd x (importC (D::A::Γ) B p)))
| LC_halt Γ v x : localV Γ v TBool x -> localC Γ (Halt v) TObs (exportC Γ TObs (Halt x))
| LC_err Γ B : plC B=true -> localC Γ Err B (exportC Γ B Err)
| LC_fix Γ B m p : plC B=true -> localC (TU B::Γ) m B p ->
 localC Γ (Fix B m) B (exportC Γ B (Fix B (importC (TU B::Γ) B p))).
Scheme localV_ind' := Induction for localV Sort Prop with localC_ind' := Induction for localC Sort Prop.
Combined Scheme local_ind from localV_ind',localC_ind'.
Theorem total : (forall S Γ v A, PL ∣ S ∣ Γ ⊢v v : A -> exists p,localV Γ v A p) /\
 (forall S Γ m B, PL ∣ S ∣ Γ ⊢c m : B -> exists p,localC Γ m B p).
Proof.
 apply (typed_ind PL);intros;try discriminate;
 repeat match goal with H:exists _, _ |- _ => destruct H as [? ?] end;eexists;econstructor;eassumption.
Qed.

Definition clean Γ := Forall (fun A=>plV A=true) Γ.
Lemma clean_shift Γ a b : clean Γ -> clean (map (ren_vty a b) Γ).
Proof. intros H;induction H;cbn;constructor;[now rewrite (proj1 pl_ren)|assumption]. Qed.
Lemma use_value Γ A v w k B : vequation Γ A v w -> FPL ∣ [] ∣ A::Γ ⊢c k:B ->
 equation Γ B (vsubst1 k v) (vsubst1 k w).
Proof.
 intros H T;apply (environment_equations (A::Γ) k B T Γ (scons v var_vl) (scons w var_vl)).
 intros [|i] D E;cbn in E;[injection E as <-;exact H|apply value_refl,T_Var,E].
Qed.
Lemma force_value Γ B v w : vequation Γ (TU B) v w -> equation Γ B (Force v) (Force w).
Proof. intros H;exact (use_value _ _ _ _ (Force (var_vl 0)) _ H ltac:(apply T_Force,T_Var;reflexivity)). Qed.
Lemma halt_value Γ v w : vequation Γ TBool v w -> equation Γ TObs (Halt v) (Halt w).
Proof. intros H;exact (use_value _ _ _ _ (Halt (var_vl 0)) _ H ltac:(apply T_Halt,T_Var;reflexivity)). Qed.
Lemma if_value Γ B v w m n : vequation Γ TBool v w -> FPL ∣ [] ∣ Γ ⊢c m:B -> FPL ∣ [] ∣ Γ ⊢c n:B ->
 equation Γ B (RecB v m n) (RecB w m n).
Proof.
 intros H T S. pose proof (use_value _ _ _ _ (RecB (var_vl 0) (ren_cm id id unscoped.shift m) (ren_cm id id unscoped.shift n)) _ H
 ltac:(apply T_RecB;[apply T_Var;reflexivity|apply typed_cwk,T|apply typed_cwk,S])) as E.
 change (equation Γ B (RecB v (vsubst1 (ren_cm id id unscoped.shift m) v) (vsubst1 (ren_cm id id unscoped.shift n) v))
                      (RecB w (vsubst1 (ren_cm id id unscoped.shift m) w) (vsubst1 (ren_cm id id unscoped.shift n) w))) in E.
 now rewrite !fill_weaken_comp in E.
Qed.
Definition under_two (i:nat) := match i with 0=>0 | 1=>1 | S(S k)=>S(S(S k)) end.
Lemma split_weaken Γ A D T B m : FPL ∣ [] ∣ D::A::Γ ⊢c m:B -> FPL ∣ [] ∣ D::A::T::Γ ⊢c ren_cm id id under_two m:B.
Proof. intros H;eapply (typed_cren FPL [] (D::A::Γ));[intros [|[|i]];reflexivity|exact H]. Qed.
Lemma split_fill m v : vsubst1 (RecProd (var_vl 0) (ren_cm id id under_two m)) v = RecProd v m.
Proof. unfold vsubst1;cbn [subst_cm subst_vl];f_equal;rewrite renSubst_cm;apply idSubst_cm;intros [|[|i]];reflexivity. Qed.
Lemma split_value Γ A D B v w m : vequation Γ (TProd A D) v w ->
 FPL ∣ [] ∣ D::A::Γ ⊢c m:B -> equation Γ B (RecProd v m) (RecProd w m).
Proof. intros H T;rewrite -!(split_fill m). apply (use_value _ _ _ _ _ _ H);eapply T_RecProd;[constructor;reflexivity|apply split_weaken,T]. Qed.

Definition localV_correct Γ v A p := clean Γ -> plV A=true /\ vequation Γ A p v.
Definition localC_correct Γ m B p := clean Γ -> plC B=true /\ equation Γ B (importC Γ B p) m /\
 equation (map trV Γ) (trC B) p (exportC Γ B m).
Lemma compile_rule Γ m B p : clean Γ -> plC B=true -> equation Γ B p m ->
 plC B=true /\ equation Γ B (importC Γ B (exportC Γ B p)) m /\
 equation (map trV Γ) (trC B) (exportC Γ B p) (exportC Γ B m).
Proof.
 intros G T E. split;[exact T|]. split.
 - eapply transitivity_rule;[eapply split_section;[exact G|exact T|exact (proj1 (equation_typed _ _ _ _ E))]|exact E].
 - exact (expose_congr (Interface Γ B G T) _ _ E).
Qed.
Lemma ctype_membership Γ i A : clean Γ -> nth_error Γ i=Some A -> plV A=true.
Proof. intros G H;rewrite /clean List.Forall_forall in G;apply G;eapply nth_error_In,H. Qed.
Lemma eq_branch Γ B v x p m q n : vequation Γ TBool x v -> equation Γ B p m -> equation Γ B q n ->
 equation Γ B (RecB x p q) (RecB v m n).
Proof.
 intros V P Q;destruct (equation_typed _ _ _ _ P) as [Tp Tm];destruct (equation_typed _ _ _ _ Q) as [Tq Tn];destruct (veq_typed _ _ _ _ V) as [Tx Tv].
 eapply transitivity_rule;[eapply if_value;[exact V|exact Tp|exact Tq]|].
 eapply transitivity_rule;[eapply (context_rule _ _ _ _ (CRecB1 v CHole q) _ _ P);econstructor;[exact Tv|constructor|exact Tq]|].
 eapply (context_rule _ _ _ _ (CRecB2 v m CHole) _ _ Q);econstructor;[exact Tv|exact Tm|constructor].
Qed.
Lemma eq_split Γ A D B x v p m : vequation Γ (TProd A D) x v -> equation (D::A::Γ) B p m ->
 equation Γ B (RecProd x p) (RecProd v m).
Proof.
 intros V P;destruct (veq_typed _ _ _ _ V) as [_ Tv].
 eapply transitivity_rule;[eapply split_value;[exact V|exact (proj1 (equation_typed _ _ _ _ P))]|].
 eapply (context_rule _ _ _ _ (CRecProd1 v CHole) _ _ P);econstructor;[exact Tv|constructor].
Qed.
Lemma eq_apply Γ A B p m x v : equation Γ (TArr A B) p m -> vequation Γ A x v -> equation Γ B (App p x) (App m v).
Proof.
 intros E V; eapply transitivity_rule;[|apply (app_value _ _ _ _ _ _ V (proj2 (equation_typed _ _ _ _ E)))].
 eapply (context_rule _ _ _ _ (CAppL CHole x) _ _ E);econstructor;[constructor|exact (proj1 (veq_typed _ _ _ _ V))].
Qed.
Theorem local_correct :
 (forall Γ v A p,localV Γ v A p -> localV_correct Γ v A p) /\
 (forall Γ m B p,localC Γ m B p -> localC_correct Γ m B p).
Proof.
 apply local_ind;unfold localV_correct,localC_correct.
 - intros Γ i A E G;split;[eapply ctype_membership;eassumption|apply value_refl,T_Var,E].
 - intros Γ G;split;[reflexivity|apply value_refl,T_True].
 - intros Γ G;split;[reflexivity|apply value_refl,T_False].
 - intros Γ v w A D p q V HV W HW G;destruct (HV G) as [HA X];destruct (HW G) as [HD Y].
   split;[cbn;now rewrite HA HD|apply value_pair;assumption].
 - intros Γ m B p C H G;destruct (H G) as [HB [E _]];split;[exact HB|apply value_thunk,E].
 - intros Γ v B x V H G;destruct (H G) as [HB E];apply compile_rule;[exact G|exact HB|apply force_value,E].
 - intros Γ A m B p HA C H G;destruct (H ltac:(constructor;assumption)) as [HB [E _]].
   apply compile_rule;[exact G|cbn;now rewrite HA HB|].
   eapply (context_rule _ _ _ _ (CLam A CHole) _ _ E);constructor;[exact I|constructor].
 - intros Γ m v A B p x C H V R G;destruct (H G) as [HT [E _]];destruct (R G) as [_ Q].
   apply compile_rule;[exact G|exact (proj2 (proj1 (Bool.andb_true_iff _ _) HT))|apply (eq_apply _ _ _ _ _ _ _ E Q)].
 - intros Γ m B p C H G;destruct (H (clean_shift _ _ _ G)) as [HB [E _]].
   apply compile_rule;[exact G|exact HB|]. eapply (context_rule _ _ _ _ (CTLamV CHole) _ _ E);constructor;constructor.
 - intros Γ m B A p HA C H G;destruct (H G) as [HB [E _]].
   apply compile_rule;[exact G|apply (okC_subst PL);[apply okS_instV,HA|exact HB]|].
   eapply (context_rule _ _ _ _ (CTAppV CHole A) _ _ E);constructor;[exact I|constructor].
 - intros Γ m B p C H G;destruct (H (clean_shift _ _ _ G)) as [HB [E _]].
   apply compile_rule;[exact G|exact HB|]. eapply (context_rule _ _ _ _ (CTLamC CHole) _ _ E);constructor;constructor.
 - intros Γ m B A p HA C H G;destruct (H G) as [HB [E _]].
   apply compile_rule;[exact G|apply (okC_subst PL);[apply okS_instC,HA|exact HB]|].
   eapply (context_rule _ _ _ _ (CTAppC CHole A) _ _ E);constructor;[exact I|constructor].
 - intros Γ v m n B x p q V R C H D J G;destruct (R G) as [_ Q];destruct (H G) as [HB [E _]];destruct (J G) as [_ [F _]].
   apply compile_rule;[exact G|exact HB|eapply eq_branch;eassumption].
 - intros Γ v m A D B x p V R C H G;destruct (R G) as [HP Q];apply Bool.andb_true_iff in HP as [HA HD];destruct (H ltac:(repeat constructor;assumption)) as [HB [E _]].
   apply compile_rule;[exact G|exact HB|eapply eq_split;eassumption].
 - intros Γ v x V H G;destruct (H G) as [_ E];apply compile_rule;[exact G|reflexivity|apply halt_value,E].
 - intros Γ B HB G;apply compile_rule;[exact G|exact HB|apply reflexivity_rule,T_Err;exact I].
 - intros Γ B m p HB C H G;destruct (H ltac:(constructor;[exact HB|exact G])) as [_ [E _]].
   apply compile_rule;[exact G|exact HB|]. eapply (context_rule _ _ _ _ (CFix B CHole) _ _ E);constructor;[exact I|constructor].
Qed.

Corollary local_agrees_with_paper Γ m B p : clean Γ -> Γ ⊢PLc m : B -> localC Γ m B p ->
 map trV Γ ⊢FPL p ≅ WG Γ B (trc m) : trC B.
Proof.
 intros G T D;destruct (proj2 local_correct _ _ _ _ D G) as [HB [_ E]].
 eapply ctx_equiv_trans;[apply sound,E|apply wrapped_is_open_boundary;assumption].
Qed.
Print Assumptions total.
Print Assumptions local_correct.
Print Assumptions local_agrees_with_paper.
