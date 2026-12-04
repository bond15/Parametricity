(* Transport native operations across the split interface.  These equations
   live in Kernel.equation, with no semantic hypotheses. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Adapters OpenAdapters
 Reentry WrapperSubst TTBoundary Stacks AdapterSubstitution.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Renaming
 Patterns Congruence Values Fusion Environments OpenFusion Retraction.
Import ListNotations.

Lemma beta_environment Γ Δ σ A B m : envtype (A::Γ) Δ σ -> FPL ∣ [] ∣ A::Γ ⊢c m : B ->
 equation Δ B (App (instance (fun i=>σ (S i)) (Lam A m)) (σ 0)) (instance σ m).
Proof.
 intros V H. eapply evaluate.
 - eapply T_App;[eapply (type_instance Γ);[intros i T E;apply (V (S i) T E)|apply T_Lam;[exact I|exact H]]|apply (V 0 A eq_refl)].
 - replace (instance σ m) with (instance (scons (σ 0) (fun i=>σ(S i))) m);
    [apply beta_instance|apply ext_cm;intros [|i];reflexivity].
Qed.
Theorem equation_instance Γ : forall B m n, equation Γ B m n -> forall Δ σ,
 envtype Γ Δ σ -> equation Δ B (instance σ m) (instance σ n).
Proof.
 induction Γ as [|A Γ IH];intros B m n E Δ σ V;destruct (equation_typed _ _ _ _ E) as [Hm Hn].
 - rewrite (env_empty _ _ _ Hm) (env_empty _ _ _ Hn).
   set (r:=fun i=>length Δ+i). assert (VR:fits r [] Δ).
   { intros [|i];unfold r;rewrite nth_error_None;lia. }
   pose proof (equation_ren _ _ _ _ E _ _ (fits_valid _ _ _ VR)) as ER.
   change (equation Δ (ren_cty id id B) (ren_cm id id r m) (ren_cm id id r n)) in ER.
   rewrite rinstId'_cty -!apply_term_ren in ER.
   change (equation Δ B (instance (fun i=>var_vl (r i)) m) (instance (fun i=>var_vl (r i)) n)) in ER.
   now rewrite (env_empty _ _ _ Hm) (env_empty _ _ _ Hn) in ER.
 - assert (EL:equation Γ (TArr A B) (Lam A m) (Lam A n)) by
     (eapply (context_rule _ _ _ _ (CLam A CHole) _ _ E);apply CT_Lam;[exact I|constructor]).
   pose proof (IH _ _ _ EL Δ (fun i=>σ (S i)) ltac:(intros i T H;exact (V (S i) T H))) as EL'.
   eapply transitivity_rule;[apply symmetry_rule;exact (beta_environment _ _ _ _ _ _ V Hm)|].
   eapply transitivity_rule;[|exact (beta_environment _ _ _ _ _ _ V Hn)].
   eapply (context_rule _ _ _ _ (CAppL CHole (σ 0)) _ _ EL');eapply CT_AppL;[constructor|apply (V 0 A eq_refl)].
Qed.

Theorem open_congruence s d Γ B m n : Forall (fun A=>plV A=true) Γ -> plC B=true ->
 equation (map (viewV s) Γ) (viewC s B) m n ->
 equation (map (viewV d) Γ) (viewC d B) (cross_program s d Γ B m) (cross_program s d Γ B n).
Proof.
 intros HG HB E;destruct (equation_typed _ _ _ _ E) as [Hm Hn].
 pose proof (cross_typed s d Γ B m HG HB Hm) as Tm;pose proof (cross_typed s d Γ B n HG HB Hn) as Tn.
 apply shape_environment;[exact Tm|exact Tn|]. intros Δ σ Vσ Sσ.
 destruct (run_variables d s Γ 0 σ (map_shapes _ _ _ Sσ)) as (τ & _ & Hτ & R).
 pose proof (output_types Γ d s Δ σ τ HG Sσ Vσ Hτ) as Vτ.
 assert (Run:forall p,pure_steps (instance σ (cross_program s d Γ B p)) (adaptC s d B (instance τ p))).
 { intro p;unfold cross_program. specialize (R (adaptC s d B p));unfold instance in *;rewrite (proj2 adapter_sub _ _ _ (environment τ) _ id_fixed) in R;exact R. }
 eapply transitivity_rule;[eapply evaluate;[eapply type_instance;eassumption|apply Run]|].
 eapply transitivity_rule;[|apply symmetry_rule;eapply evaluate;[eapply type_instance;eassumption|apply Run]].
 apply adapt_comp_respects;[exact HB|eapply equation_instance;eassumption].
Qed.

(* An interface records one open typing judgment.  A constructor may bind
   variables or type variables: its input interfaces can differ from its
   output interface. Inputs may also be duplicated or discarded. *)
Record interface := Interface {
 locals : list vty; result : cty;
 locals_plain : Forall (fun A=>plV A=true) locals; result_plain : plC result=true
}.
Definition plain_typed I m := FPL ∣ [] ∣ locals I ⊢c m : result I.
Definition public_typed I m := FPL ∣ [] ∣ map trV (locals I) ⊢c m : trC (result I).
Definition plain_eq I := equation (locals I) (result I).
Definition public_eq I := equation (map trV (locals I)) (trC (result I)).
Definition expose I := cross_program false true (locals I) (result I).
Definition hide I := cross_program true false (locals I) (result I).
Definition wrap I := WG (locals I) (result I).
Lemma expose_typed I m : plain_typed I m -> public_typed I (expose I m).
Proof. pose proof (cross_typed false true (locals I) (result I) m (locals_plain I) (result_plain I)) as E;now rewrite plain_map in E. Qed.
Lemma hide_typed I m : public_typed I m -> plain_typed I (hide I m).
Proof. apply reenter_typed;[apply locals_plain|apply result_plain]. Qed.
Lemma expose_congr I m n : plain_eq I m n -> public_eq I (expose I m) (expose I n).
Proof. pose proof (open_congruence false true (locals I) (result I) m n (locals_plain I) (result_plain I)) as E;now rewrite plain_map in E. Qed.
Lemma hide_congr I m n : public_eq I m n -> plain_eq I (hide I m) (hide I n).
Proof. pose proof (open_congruence true false (locals I) (result I) m n (locals_plain I) (result_plain I)) as E;now rewrite plain_map in E. Qed.
Lemma section_eq I m : plain_typed I m -> plain_eq I (hide I (expose I m)) m.
Proof. apply split_section;[apply locals_plain|apply result_plain]. Qed.
Lemma projection_eq I p : public_typed I p -> public_eq I (expose I (hide I p)) (wrap I p).
Proof. apply split_projection;[apply locals_plain|apply result_plain]. Qed.

Theorem image_iff I p : public_typed I p ->
 (public_eq I (wrap I p) p <-> exists m, plain_typed I m /\ public_eq I (expose I m) p).
Proof.
 intros T;split.
 - intros E;exists (hide I p);split;[apply hide_typed,T|]. eapply transitivity_rule;[apply projection_eq,T|exact E].
 - intros (m & Hm & E). eapply transitivity_rule;[apply symmetry_rule,projection_eq,T|].
   eapply transitivity_rule;[|exact E];apply expose_congr.
   eapply transitivity_rule;[apply symmetry_rule,hide_congr,E|apply section_eq,Hm].
Qed.
Definition respects {X} (I:X->interface) J (f:(X->cm)->cm) :=
 forall x y, (forall i,plain_eq (I i) (x i) (y i)) -> plain_eq J (f x) (f y).
Definition link {X} (I:X->interface) J (f:(X->cm)->cm) (p:X->cm) :=
 expose J (f (fun i=>hide (I i) (p i))).
Lemma operation_typed {X} (I:X->interface) J f : respects I J f ->
 forall x, (forall i,plain_typed (I i) (x i)) -> plain_typed J (f x).
Proof. intros F x Tx;apply (proj1 (equation_typed _ _ _ _ (F x x ltac:(intros i;apply reflexivity_rule,Tx)))). Qed.

Theorem link_image {X} (I:X->interface) J f : respects I J f ->
 forall x, (forall i,plain_typed (I i) (x i)) ->
 public_eq J (link I J f (fun i=>expose (I i) (x i))) (expose J (f x)).
Proof. intros F x T;apply expose_congr,F;intro i;apply section_eq,T. Qed.

Theorem link_composition {X Y} (I:X->interface) (J:Y->interface) K f g :
 respects J K f -> (forall j,respects I (J j) (g j)) ->
 forall p, (forall i,public_typed (I i) (p i)) ->
 public_eq K (link J K f (fun j=>link I (J j) (g j) p))
             (link I K (fun x=>f(fun j=>g j x)) p).
Proof.
 intros F G p T;apply expose_congr,F;intros j;apply section_eq.
 eapply operation_typed;[exact (G j)|intro i;apply hide_typed,T].
Qed.
Theorem link_projection {X} (I:X->interface) i p : public_typed (I i) (p i) ->
 public_eq (I i) (link I (I i) (fun x=>x i) p) (wrap (I i) (p i)).
Proof. apply projection_eq. Qed.

(* Single-hole binding contexts give actual instances of the operation. *)
Definition lift_context I J C p := expose J (cplug C (hide I p)).
Theorem lift_plug I J C m : FPL ∣ locals I ⊢ result I ⇝c C : locals J ⊢ result J ->
 plain_typed I m -> public_eq J (lift_context I J C (expose I m)) (expose J (cplug C m)).
Proof. intros CT H;apply expose_congr;eapply context_rule;[apply section_eq,H|exact CT]. Qed.
Theorem lift_substitute I J σ m : result I=result J -> envtype (locals I) (locals J) σ ->
 plain_typed I m -> public_eq J (expose J (instance σ (hide I (expose I m)))) (expose J (instance σ m)).
Proof. intros E V HT;apply expose_congr;unfold plain_eq;rewrite -E;apply (equation_instance (locals I));[apply section_eq,HT|exact V]. Qed.
Print Assumptions equation_instance.
Print Assumptions image_iff.
Print Assumptions link_composition.
Print Assumptions lift_plug.
