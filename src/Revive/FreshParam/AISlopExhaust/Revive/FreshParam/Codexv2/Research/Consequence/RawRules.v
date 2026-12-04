(* Quantifiers in the native syntax of RawLogic. Annotations chosen in
   a premise may be forgotten each time a rule is applied. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import
 Language Literal Marked Reindex Presentation Predicates TypeInstances.
From Revive.FreshParam.Codexv2.Research.Consequence Require Import RawLogic.
From Revive.FreshParam.Codexv2.Research.Consequence Require AnnotationLogic.
Import ListNotations.
Definition formed Γ Δ H := Forall (fun h=>Γ ⨾ Δ ⊢ₗF h:LProp) H.
Lemma choose e Γ Δ H : plenv e -> formed Γ Δ H -> exists J,Forall2 (formula e Γ) H J.
Proof.
 intros E F;induction F as [|p H P F (J&Jt)];[exists [];constructor|].
 destruct (formula_total _ _ _ _ P e E) as (q&Q&_);exists (q::J);constructor;assumption.
Qed.
Lemma shift_hypotheses e Γ H J : Forall2 (formula e Γ) H J -> forall a b c d g l f K,
 placement a b c d g e f Γ K -> Forall2 (formula f K) (map (ren_ltm a b g l) H) (map (ren_ltm c d g l) J).
Proof. induction 1;intros;cbn;constructor;[eapply represented_renaming;eassumption|eauto]. Qed.
Theorem value_intro e Γ Δ H A p : plenv e -> formed Γ Δ H ->
 derives e (A::Γ) Δ (map lift_vl H) p -> derives e Γ Δ H (PAllV A p).
Proof.
 intros E F D;destruct (choose _ _ _ _ E F) as [J T];destruct D as (K&q&U&Q&P).
 exists J,(PAllV (hV e A) q);split;[exact T|split;[constructor;exact Q|apply AnnotationLogic.value_intro]].
 eapply (any_reading e (A::Γ) Δ (map lift_vl H) p);[exists K,q;auto|exact (shift_hypotheses _ _ _ _ T _ _ _ _ _ id _ _ (place_wk e Γ A))|exact Q].
Qed.
Theorem predicate_intro e Γ Δ H t p : plenv e -> formed Γ Δ H ->
 derives e Γ (t::Δ) (map lift_ltm H) p -> derives e Γ Δ H (PAllL t p).
Proof.
 intros E F D;destruct (choose _ _ _ _ E F) as [J T];destruct D as (K&q&U&Q&P).
 exists J,(PAllL (hL e t) q);split;[exact T|split;[constructor;exact Q|apply AnnotationLogic.logical_intro]].
 eapply (any_reading e Γ (t::Δ) (map lift_ltm H) p);[exists K,q;auto|exact (shift_hypotheses _ _ _ _ T _ _ _ _ _ unscoped.shift _ _ (place_id e Γ))|exact Q].
Qed.
Theorem vtype_intro e Γ Δ H p : plenv e -> formed Γ Δ H ->
 derives (liftV e) (shiftV Γ) (shiftLV Δ) (map lift_vty H) p -> derives e Γ Δ H (PAllTV p).
Proof.
 intros E F D;destruct (choose _ _ _ _ E F) as [J T];destruct D as (K&q&U&Q&P).
 exists J,(PAllTV q);split;[exact T|split;[constructor;exact Q|apply AnnotationLogic.vtype_intro]].
 rewrite <-hv_context,<-hv_logical;eapply (any_reading (liftV e) (shiftV Γ) (shiftLV Δ) (map lift_vty H) p);[exists K,q;auto|exact (shift_hypotheses _ _ _ _ T _ _ _ _ _ id _ _ (place_Vwk e Γ))|exact Q].
Qed.
Theorem ctype_intro e Γ Δ H p : plenv e -> formed Γ Δ H ->
 derives (liftC e) (shiftC Γ) (shiftLC Δ) (map lift_cty H) p -> derives e Γ Δ H (PAllTC p).
Proof.
 intros E F D;destruct (choose _ _ _ _ E F) as [J T];destruct D as (K&q&U&Q&P).
 exists J,(PAllTC q);split;[exact T|split;[constructor;exact Q|apply AnnotationLogic.ctype_intro]].
 rewrite <-hc_context,<-hc_logical;eapply (any_reading (liftC e) (shiftC Γ) (shiftLC Δ) (map lift_cty H) p);[exists K,q;auto|exact (shift_hypotheses _ _ _ _ T _ _ _ _ _ id _ _ (place_Cwk e Γ))|exact Q].
Qed.

Lemma reads e Γ Δ t (p:Marked.expression id e Γ Δ t) : formula e Γ (surface p) (code p).
Proof. pose proof (elaborates p) as E;now rewrite leaves_identity in E. Qed.
Lemma mark e Γ Δ p t : plenv e -> Γ ⨾ Δ ⊢ₗF p:t -> exists x:Marked.expression id e Γ Δ t, surface x=p.
Proof. intros E P;apply Marked.all_expressions;[intros G v A T;exact T|exact E|exact P]. Qed.

Theorem predicate_elim e Γ Δ H t p x : plenv e -> Γ ⨾ t::Δ ⊢ₗF p:LProp -> Γ ⨾ Δ ⊢ₗF x:t ->
 derives e Γ Δ H (PAllL t p) -> derives e Γ Δ H (instP_ltm p x).
Proof.
 intros E P X D;destruct (mark _ _ _ _ _ E P) as [a <-];destruct (mark _ _ _ _ _ E X) as [b <-].
 set (z:=Predicates.substitute (N:=id) (fun _ _ _ _=>eq_refl) a b).
 destruct D as (J&q&Js&Q&F);exists J,(code z);split;[exact Js|split;[exact (reads _ _ _ _ z)|]].
 apply (AnnotationLogic.logical_elim _ _ _ (hL e t));[apply code_formation|].
 eapply (any_reading e Γ Δ H (PAllL t (surface a)));[exists J,q;auto|exact Js|constructor;apply reads].
Qed.
Theorem vtype_elim e Γ Δ H p A : plenv e -> shiftV Γ ⨾ shiftLV Δ ⊢ₗF p:LProp ->
 derives e Γ Δ H (PAllTV p) -> derives e Γ Δ H (instP_vty p A).
Proof.
 intros E P D;destruct (mark _ _ _ _ _ (plenvV _ E) P) as [a <-].
 set (z:=instantiate_vtype identity_natural_types E a A).
 destruct D as (J&q&Js&Q&F);exists J,(code z);split;[exact Js|split;[exact (reads _ _ _ _ z)|]].
 apply AnnotationLogic.vtype_elim;[apply goodV,E|].
 eapply (any_reading e Γ Δ H (PAllTV (surface a)));[exists J,q;auto|exact Js|constructor;apply reads].
Qed.
Theorem ctype_elim e Γ Δ H p B : plenv e -> shiftC Γ ⨾ shiftLC Δ ⊢ₗF p:LProp ->
 derives e Γ Δ H (PAllTC p) -> derives e Γ Δ H (instP_cty p B).
Proof.
 intros E P D;destruct (mark _ _ _ _ _ (plenvC _ E) P) as [a <-].
 set (z:=instantiate_ctype identity_natural_types E a B).
 destruct D as (J&q&Js&Q&F);exists J,(code z);split;[exact Js|split;[exact (reads _ _ _ _ z)|]].
 apply AnnotationLogic.ctype_elim;[apply goodC,E|].
 eapply (any_reading e Γ Δ H (PAllTC (surface a)));[exists J,q;auto|exact Js|constructor;apply reads].
Qed.

From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Equality.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import ValueInstantiation.
Lemma value_mark e Γ v A : plenv e -> Γ ⊢Fv v:A -> exists x:Marked.operand id e Γ A,native_value x=v.
Proof. intros E T;apply Marked.all_values;[intros K w B W;exact W|exact E|exact T]. Qed.
Theorem leibniz e Γ Δ H A p v w : plenv e -> A::Γ ⨾ Δ ⊢ₗF p:LProp -> Γ ⊢Fv v:A -> Γ ⊢Fv w:A ->
 derives e Γ Δ H (PEq A v w) -> derives e Γ Δ H (instP_vl p v) -> derives e Γ Δ H (instP_vl p w).
Proof.
 intros E P V W D F;destruct (mark _ _ _ _ _ E P) as [a <-].
 destruct (value_mark _ _ _ _ E V) as [b <-];destruct (value_mark _ _ _ _ E W) as [c <-].
 set (z:=value_expression identity_laws a c);set (y:=value_expression identity_laws a b).
 destruct F as (J&q&Js&Q&Pq);exists J,(code z);split;[exact Js|split;[exact (reads _ _ _ _ z)|]].
 eapply (AnnotationLogic.leibniz _ _ _ (hV e A) (value e (Marked.marked_value b)) (value e (Marked.marked_value c)) (code a)).
 - exact (code_formation a).
 - eapply any_reading;[exact D|exact Js|exact (reads _ _ _ _ (@Equality.read_equality e Γ Δ A b c))].
 - eapply (any_reading e Γ Δ H (instP_vl (surface a) (native_value b)));[exists J,q;auto|exact Js|exact (reads _ _ _ _ y)].
Qed.
Print Assumptions value_intro.
Print Assumptions predicate_elim.
Print Assumptions leibniz.
