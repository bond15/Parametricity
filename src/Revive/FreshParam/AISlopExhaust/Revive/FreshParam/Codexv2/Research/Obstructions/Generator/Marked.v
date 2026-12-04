(* The formula, including its choices of implicit program annotations, is
   fixed before a proof is composed. Equality of the middle mark suffices
   for cut. A proof is an ordinary derivation in the free allocator theory. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator
 Require Import Language Literal Weakening ProofRenaming RelationRenaming FreshFormulas.
Import ListNotations.

Record expression (N:vl->vl) (e:tyenv) (G:list vty) (D:list lty) (t:lty) := {
 surface : ltm;
 code : ltm;
 native_formation : G ⨾ D ⊢ₗF surface:t;
 elaborates : formula e G (map_values N surface) code;
 code_formation : hG e G ⨾ map (hL e) D ⊢ₗ code:hL e t
}.
Arguments surface {N e G D t} _.
Arguments code {N e G D t} _.
Arguments native_formation {N e G D t} _.
Arguments elaborates {N e G D t} _.
Arguments code_formation {N e G D t} _.

Definition assertion N e G D := expression N e G D LProp.
Definition readings {N e G D} (H:list (assertion N e G D)) := map code H.
Definition surfaces {N e G D} (H:list (assertion N e G D)) := map surface H.
Definition sequent {N e G D} (H:list (assertion N e G D)) (p:assertion N e G D) :=
 hG e G ⨾ map (hL e) D ⨾ readings H ⊩ code p.

Definition implication {N e G D} (p q:assertion N e G D) : assertion N e G D.
Proof.
 refine {| surface := PImp (surface p) (surface q); code := PImp (code p) (code q) |}.
 - apply FL_Imp;apply native_formation.
 - apply I_imp;apply elaborates.
 - apply L_Imp;[exact (code_formation p)|exact (code_formation q)].
Defined.
Theorem assumption_rule {N e G D} H (p:assertion N e G D) : In p H -> sequent H p.
Proof. intro I;apply D_Hyp,in_map,I. Qed.
Theorem implication_intro {N e G D} H (p q:assertion N e G D) :
 sequent (p::H) q -> sequent H (implication p q).
Proof. apply D_ImpI. Qed.
Theorem implication_elim {N e G D} H (p q:assertion N e G D) :
 sequent H (implication p q) -> sequent H p -> sequent H q.
Proof. apply D_ImpE. Qed.
Theorem cut {N e G D} H (p q:assertion N e G D) :
 sequent H p -> sequent (p::H) q -> sequent H q.
Proof. intros P Q;exact (implication_elim H p q (implication_intro H p q Q) P). Qed.

Definition canonical N G D p t (Er:erases_source N) (PG:pureG G)
 (PD:Forall (fun x=>plL x=true) D) (T:G ⨾ D ⊢ₗ p:t) (Pt : plL t=true)
 : expression N schematic G D t.
Proof.
 refine {|surface:=fresh_formula p;code:=tyren shift id p|}.
 - exact (fresh_formation _ _ _ _ T).
 - rewrite (erase_formula _ _ _ _ _ Er T).
   exact (literal_formula _ _ _ _ T PG _ _ _ _ schematic_represents (same _)).
 - rewrite (source_context G PG),(source_logical_context _ PD),(ordinary_hL _ _ _ _ schematic_represents Pt).
   eapply extends_formula;[apply ren_formation,T|apply extends_tail].
Defined.

Fixpoint canonical_hypotheses N G D (H:list ltm) Er PG PD :
 Forall (fun h=>G ⨾ D ⊢ₗ h:LProp) H -> list (assertion N schematic G D) :=
 match H as K return Forall (fun h=>G ⨾ D ⊢ₗ h:LProp) K -> _ with
 | [] => fun _=>[]
 | p::K => fun T=> canonical N G D p LProp Er PG PD (Forall_inv T) eq_refl ::
    canonical_hypotheses N G D K Er PG PD (Forall_inv_tail T)
 end.
Lemma canonical_readings N G D H Er PG PD T :
 readings (canonical_hypotheses N G D H Er PG PD T)=map (tyren shift id) H.
Proof. induction H;[reflexivity|cbn;f_equal;apply IHlist]. Qed.
Lemma canonical_surfaces N G D H Er PG PD T :
 surfaces (canonical_hypotheses N G D H Er PG PD T)=map fresh_formula H.
Proof. induction H;[reflexivity|cbn;f_equal;apply IHlist]. Qed.

Theorem canonical_proof N G D H p Er PG PD TH Tp : G ⨾ D ⨾ H ⊩ p ->
 sequent (canonical_hypotheses N G D H Er PG PD TH) (canonical N G D p LProp Er PG PD Tp eq_refl).
Proof.
 intro P;unfold sequent;rewrite canonical_readings,(source_context _ PG),(source_logical_context _ PD).
 eapply extends_proof;[apply (rename_derivation _ _ _ _ P shift id)|apply extends_tail].
Qed.

Theorem forget N G D H (p:assertion N schematic G D) : sequent H p ->
 normalized_proves N G D (surfaces H) (surface p).
Proof.
 intro P;exists (readings H),(code p);split;[|split;[apply elaborates|exact P]].
 clear P;induction H;[constructor|constructor;[apply elaborates|apply IHlist]].
Qed.

Definition preserves_values N := forall G v A,G ⊢Fv v:A -> G ⊢Fv N v:A.
Lemma map_formation N G D p t : preserves_values N -> G ⨾ D ⊢ₗF p:t -> G ⨾ D ⊢ₗF map_values N p:t.
Proof. intros F P;induction P;cbn [map_values];econstructor;eauto. Qed.
Theorem all_expressions N e G D t p : preserves_values N -> plenv e -> G ⨾ D ⊢ₗF p:t ->
 exists m:expression N e G D t,surface m=p.
Proof.
 intros V E T. destruct (formula_total _ _ _ _ (map_formation _ _ _ _ _ V T) _ E) as (q & Q & U).
 exists {|surface:=p;code:=q;native_formation:=T;elaborates:=Q;code_formation:=U|};reflexivity.
Qed.

Record operand (N:vl->vl) e G A := {
 native_value:vl;
 marked_value:vl;
 value_formation:G ⊢Fv native_value:A;
 value_elaboration:vi G A (N native_value) marked_value;
 value_typing:hG e G ⊢PLv value e marked_value:hV e A
}.
Arguments native_value {N e G A} _.
Arguments marked_value {N e G A} _.
Arguments value_formation {N e G A} _.
Arguments value_elaboration {N e G A} _.
Arguments value_typing {N e G A} _.

Theorem all_values N e G A v : preserves_values N -> plenv e -> G ⊢Fv v:A ->
 exists x:operand N e G A,native_value x=v.
Proof.
 intros F E T;destruct (vi_total _ _ _ (F _ _ _ T)) as (w & W).
 exists {|native_value:=v;marked_value:=w;value_formation:=T;value_elaboration:=W;
          value_typing:=vtyped_image _ _ _ _ _ W E|};reflexivity.
Qed.
Definition value_application {N e G D A t} (p:expression N e G D (LArrV A t)) (v:operand N e G A) :
 expression N e G D t.
Proof.
 refine {|surface:=LAppV (surface p) (native_value v);code:=LAppV (code p) (value e (marked_value v))|}.
 - eapply FL_AppV;[exact (native_formation p)|exact (value_formation v)].
 - eapply I_logapp;[exact (elaborates p)|exact (value_elaboration v)].
 - eapply L_AppV;[exact (code_formation p)|exact (value_typing v)].
Defined.
Definition logical_application {N e G D a t} (p:expression N e G D (LArrL a t)) (q:expression N e G D a) :
 expression N e G D t.
Proof.
 refine {|surface:=LAppL (surface p) (surface q);code:=LAppL (code p) (code q)|}.
 - eapply FL_AppL;[exact (native_formation p)|exact (native_formation q)].
 - apply I_predapp;apply elaborates.
 - eapply L_AppL;[exact (code_formation p)|exact (code_formation q)].
Defined.

Definition allV {N e G D} A (E:plenv e) (p:assertion N e (A::G) D) : assertion N e G D.
Proof.
 refine {|surface:=PAllV A (surface p);code:=PAllV (hV e A) (code p)|}.
 - apply FL_AllV;exact (native_formation p).
 - apply I_allv;exact (elaborates p).
 - apply L_AllV;[apply goodV,E|exact (code_formation p)].
Defined.
Definition allL {N e G D} t (E:plenv e) (p:assertion N e G (t::D)) : assertion N e G D.
Proof.
 refine {|surface:=PAllL t (surface p);code:=PAllL (hL e t) (code p)|}.
 - apply FL_AllL;exact (native_formation p).
 - apply I_allL;exact (elaborates p).
 - apply L_AllL;[apply pl_hL,E|exact (code_formation p)].
Defined.
Lemma hv_context e G : hG (liftV e) (shiftV G)=shiftV (hG e G).
Proof. unfold hG;rewrite <-backend_V,map_wkV;reflexivity. Qed.
Lemma hc_context e G : hG (liftC e) (shiftC G)=shiftC (hG e G).
Proof. unfold hG;rewrite <-backend_C,map_wkC;reflexivity. Qed.
Lemma hv_logical e D : map (hL (liftV e)) (shiftLV D)=shiftLV (map (hL e) D).
Proof. unfold shiftLV;rewrite !map_map;apply map_ext;apply hL_liftV. Qed.
Lemma hc_logical e D : map (hL (liftC e)) (shiftLC D)=shiftLC (map (hL e) D).
Proof. unfold shiftLC;rewrite !map_map;apply map_ext;apply hL_liftC. Qed.

Definition allTV {N e G D} (p:assertion N (liftV e) (shiftV G) (shiftLV D)) : assertion N e G D.
Proof.
 refine {|surface:=PAllTV (surface p);code:=PAllTV (code p)|}.
 - apply FL_AllTV;exact (native_formation p).
 - apply I_alltv;exact (elaborates p).
 - apply L_AllTV;rewrite <-hv_context,<-hv_logical;exact (code_formation p).
Defined.
Definition allTC {N e G D} (p:assertion N (liftC e) (shiftC G) (shiftLC D)) : assertion N e G D.
Proof.
 refine {|surface:=PAllTC (surface p);code:=PAllTC (code p)|}.
 - apply FL_AllTC;exact (native_formation p).
 - apply I_alltc;exact (elaborates p).
 - apply L_AllTC;rewrite <-hc_context,<-hc_logical;exact (code_formation p).
Defined.

(* A choice of annotations made in the premises is carried into the same
   assumption or instance in the conclusion. *)
Definition related_marks {N e G D f K F} (outer inner:ltm->ltm)
 (H:list (assertion N e G D)) (L:list (assertion N f K F)) :=
 Forall2 (fun h l=>surface l=outer (surface h) /\ code l=inner (code h)) H L.
Lemma related_codes {N e G D f K F} outer inner (H:list (assertion N e G D)) (L:list (assertion N f K F)) :
 related_marks outer inner H L -> readings L=map inner (readings H).
Proof. induction 1;cbn;[reflexivity|destruct H;f_equal;auto]. Qed.

Theorem value_intro {N e G D A} E H K (p:assertion N e (A::G) D) :
 related_marks lift_vl lift_vl H K -> sequent K p -> sequent H (allV A E p).
Proof. intros R P;apply D_AllVI;rewrite <-(related_codes _ _ _ _ R);exact P. Qed.
Theorem logical_intro {N e G D t} E H K (p:assertion N e G (t::D)) :
 related_marks lift_ltm lift_ltm H K -> sequent K p -> sequent H (allL t E p).
Proof. intros R P;apply D_AllLI;rewrite <-(related_codes _ _ _ _ R);exact P. Qed.
Theorem vtype_intro {N e G D} H K (p:assertion N (liftV e) (shiftV G) (shiftLV D)) :
 related_marks lift_vty lift_vty H K -> sequent K p -> sequent H (allTV p).
Proof. intros R P;apply D_AllTVI;rewrite <-(related_codes _ _ _ _ R),<-hv_context,<-hv_logical;exact P. Qed.
Theorem ctype_intro {N e G D} H K (p:assertion N (liftC e) (shiftC G) (shiftLC D)) :
 related_marks lift_cty lift_cty H K -> sequent K p -> sequent H (allTC p).
Proof. intros R P;apply D_AllTCI;rewrite <-(related_codes _ _ _ _ R),<-hc_context,<-hc_logical;exact P. Qed.

Definition instance_of {N e G D} {t} p q (w:expression N e G D t) := surface w=p /\ code w=q.
Theorem value_elim {N e G D A} E H (p:assertion N e (A::G) D) (v:operand N e G A) q :
 instance_of (instP_vl (surface p) (native_value v)) (instP_vl (code p) (value e (marked_value v))) q ->
 sequent H (allV A E p) -> sequent H q.
Proof. intros [_ Q] P;unfold sequent;rewrite Q;eapply D_AllVE;[exact P|exact (value_typing v)]. Qed.
Theorem logical_elim {N e G D t} E H (p:assertion N e G (t::D)) (x:expression N e G D t) q :
 instance_of (instP_ltm (surface p) (surface x)) (instP_ltm (code p) (code x)) q ->
 sequent H (allL t E p) -> sequent H q.
Proof. intros [_ Q] P;unfold sequent;rewrite Q;eapply D_AllLE;[exact P|exact (code_formation x)]. Qed.
Theorem vtype_elim {N e G D} (E:plenv e) H (p:assertion N (liftV e) (shiftV G) (shiftLV D)) A q :
 instance_of (instP_vty (surface p) A) (instP_vty (code p) (hV e A)) q ->
 sequent H (allTV p) -> sequent H q.
Proof. intros [_ Q] P;unfold sequent;rewrite Q;eapply D_AllTVE;[exact P|apply goodV,E]. Qed.
Theorem ctype_elim {N e G D} (E:plenv e) H (p:assertion N (liftC e) (shiftC G) (shiftLC D)) B q :
 instance_of (instP_cty (surface p) B) (instP_cty (code p) (hC e B)) q ->
 sequent H (allTC p) -> sequent H q.
Proof. intros [_ Q] P;unfold sequent;rewrite Q;eapply D_AllTCE;[exact P|apply goodC,E]. Qed.

Print Assumptions canonical_proof.
Print Assumptions cut.
Print Assumptions logical_elim.
