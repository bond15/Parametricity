(* A native equational presentation can choose its representative locally.
   The shared cut formula contains that choice. No normalization function
   or canonical representative for an arbitrary native term is required. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator
 Require Import Language Literal Weakening RelationRenaming ProofRenaming FreshFormulas Marked.
Import ListNotations.

Definition presentation := list vty -> ltm -> ltm -> Prop.
Record statement (P:presentation) e G D t := {
 display:ltm;
 representative:Marked.expression id e G D t;
 display_typed:G ⨾ D ⊢ₗF display:t;
 realizes:P G display (surface representative)
}.
Arguments display {P e G D t} _.
Arguments representative {P e G D t} _.
Arguments display_typed {P e G D t} _.
Arguments realizes {P e G D t} _.
Definition assertion P e G D := statement P e G D LProp.
Definition witnesses {P e G D} (H:list (assertion P e G D)) := map representative H.
Definition sequent {P e G D} (H:list (assertion P e G D)) (p:assertion P e G D) :=
 Marked.sequent (witnesses H) (representative p).

Record logical_structure (P:presentation) := {
 p_imp : forall G p r q s,P G p r -> P G q s -> P G (PImp p q) (PImp r s);
 p_allV : forall G A p q,P (A::G) p q -> P G (PAllV A p) (PAllV A q);
 p_allL : forall G t p q,P G p q -> P G (PAllL t p) (PAllL t q);
 p_allTV : forall G p q,P (shiftV G) p q -> P G (PAllTV p) (PAllTV q);
 p_allTC : forall G p q,P (shiftC G) p q -> P G (PAllTC p) (PAllTC q)
}.

Definition implication {P e G D} (L:logical_structure P) (p q:assertion P e G D) : assertion P e G D.
Proof.
 refine {|display:=PImp (display p) (display q);
  representative:=Marked.implication (representative p) (representative q)|}.
 - apply FL_Imp;apply display_typed.
 - apply (p_imp _ L);apply realizes.
Defined.
Theorem assumption_rule {P e G D} H (p:assertion P e G D) : In p H -> sequent H p.
Proof. intros I;apply Marked.assumption_rule,in_map,I. Qed.
Theorem implication_intro {P e G D} L H (p q:assertion P e G D) :
 sequent (p::H) q -> sequent H (implication L p q).
Proof. apply Marked.implication_intro. Qed.
Theorem implication_elim {P e G D} L H (p q:assertion P e G D) :
 sequent H (implication L p q) -> sequent H p -> sequent H q.
Proof. apply Marked.implication_elim. Qed.
Theorem cut {P e G D} H (p q:assertion P e G D) :
 sequent H p -> sequent (p::H) q -> sequent H q.
Proof. apply Marked.cut. Qed.

Lemma leaves_identity p : map_values id p=p.
Proof. induction p;cbn;f_equal;auto. Qed.
Lemma native_literal_formation G D p t : G ⨾ D ⊢ₗ p:t -> G ⨾ D ⊢ₗF p:t.
Proof. induction 1;econstructor;eauto;apply (proj1 use_source);eassumption. Qed.

Definition source_mark G D p t (PG:pureG G) (PD:Forall (fun t=>plL t=true) D)
 (Tp:G ⨾ D ⊢ₗ p:t) (Pt:plL t=true) : Marked.expression id schematic G D t.
Proof.
 refine {|surface:=p;code:=tyren shift id p|}.
 - apply native_literal_formation,Tp.
 - rewrite leaves_identity;apply (literal_formula _ _ _ _ Tp PG _ _ _ _ schematic_represents (same G)).
 - rewrite (source_context G PG),(source_logical_context _ PD),(ordinary_hL _ _ _ _ schematic_represents Pt).
   eapply extends_formula;[apply ren_formation,Tp|apply extends_tail].
Defined.

Definition source_presentation (P:presentation) :=
 forall G D p t,G ⨾ D ⊢ₗ p:t -> P G (fresh_formula p) p.
Definition source_statement P G D (p:ltm) t (R:source_presentation P) (PG:pureG G)
 (PD:Forall (fun x=>plL x=true) D) (Tp:G ⨾ D ⊢ₗ p:t) (Pt:plL t=true) : statement P schematic G D t.
Proof.
 refine {|display:=fresh_formula p;representative:=source_mark G D p t PG PD Tp Pt|}.
 - apply fresh_formation,Tp.
 - apply (R _ _ _ _ Tp).
Defined.

Fixpoint source_hypotheses P G D (H:list ltm) R PG PD :
 Forall (fun h=>G ⨾ D ⊢ₗ h:LProp) H -> list (assertion P schematic G D) :=
 match H as K return Forall (fun h=>G ⨾ D ⊢ₗ h:LProp) K -> _ with
 | []=>fun _=>[]
 | p::K=>fun T=>source_statement P G D p LProp R PG PD (Forall_inv T) eq_refl ::
        source_hypotheses P G D K R PG PD (Forall_inv_tail T)
 end.
Lemma source_codes P G D H R PG PD T :
 readings (witnesses (source_hypotheses P G D H R PG PD T))=map (tyren shift id) H.
Proof. induction H;[reflexivity|cbn;f_equal;apply IHlist]. Qed.
Lemma source_displays P G D H R PG PD T :
 map display (source_hypotheses P G D H R PG PD T)=map fresh_formula H.
Proof. induction H;[reflexivity|cbn;f_equal;apply IHlist]. Qed.
Theorem proof_translation P G D H p R PG PD TH Tp : G ⨾ D ⨾ H ⊩ p ->
 sequent (source_hypotheses P G D H R PG PD TH) (source_statement P G D p LProp R PG PD Tp eq_refl).
Proof.
 intro Dp;unfold sequent,Marked.sequent;rewrite source_codes,(source_context _ PG),(source_logical_context _ PD).
 eapply extends_proof;[apply (rename_derivation _ _ _ _ Dp shift id)|apply extends_tail].
Qed.

Definition allV {P e G D} (L:logical_structure P) A (E:plenv e) (p:assertion P e (A::G) D) : assertion P e G D.
Proof.
 refine {|display:=PAllV A (display p);representative:=Marked.allV A E (representative p)|}.
 - apply FL_AllV,display_typed.
 - apply (p_allV _ L),realizes.
Defined.
Definition allL {P e G D} (L:logical_structure P) t (E:plenv e) (p:assertion P e G (t::D)) : assertion P e G D.
Proof.
 refine {|display:=PAllL t (display p);representative:=Marked.allL t E (representative p)|}.
 - apply FL_AllL,display_typed.
 - apply (p_allL _ L),realizes.
Defined.
Definition allTV {P e G D} (L:logical_structure P) (p:assertion P (liftV e) (shiftV G) (shiftLV D)) : assertion P e G D.
Proof.
 refine {|display:=PAllTV (display p);representative:=Marked.allTV (representative p)|}.
 - apply FL_AllTV,display_typed.
 - apply (p_allTV _ L),realizes.
Defined.
Definition allTC {P e G D} (L:logical_structure P) (p:assertion P (liftC e) (shiftC G) (shiftLC D)) : assertion P e G D.
Proof.
 refine {|display:=PAllTC (display p);representative:=Marked.allTC (representative p)|}.
 - apply FL_AllTC,display_typed.
 - apply (p_allTC _ L),realizes.
Defined.

Definition weakened {P e G D f K F} (u:ltm->ltm) (H:list (assertion P e G D)) (J:list (assertion P f K F)) :=
 Forall2 (fun h j=>display j=u (display h)) H J /\ Marked.related_marks u u (witnesses H) (witnesses J).
Theorem value_intro {P e G D A} L E H J (p:assertion P e (A::G) D) :
 weakened lift_vl H J -> sequent J p -> sequent H (allV L A E p).
Proof. intros [_ K];apply Marked.value_intro,K. Qed.
Theorem logical_intro {P e G D t} L E H J (p:assertion P e G (t::D)) :
 weakened lift_ltm H J -> sequent J p -> sequent H (allL L t E p).
Proof. intros [_ K];apply Marked.logical_intro,K. Qed.
Theorem vtype_intro {P e G D} L H J (p:assertion P (liftV e) (shiftV G) (shiftLV D)) :
 weakened lift_vty H J -> sequent J p -> sequent H (allTV L p).
Proof. intros [_ K];apply Marked.vtype_intro,K. Qed.
Theorem ctype_intro {P e G D} L H J (p:assertion P (liftC e) (shiftC G) (shiftLC D)) :
 weakened lift_cty H J -> sequent J p -> sequent H (allTC L p).
Proof. intros [_ K];apply Marked.ctype_intro,K. Qed.

Print Assumptions proof_translation.
Print Assumptions cut.

Definition instance_of {P e G D t} (outer middle inner:ltm) (q:statement P e G D t) :=
 display q=outer /\ Marked.instance_of middle inner (representative q).

Theorem logical_elim {P e G D t} L E H (p:assertion P e G (t::D)) (x:statement P e G D t) q :
 instance_of (instP_ltm (display p) (display x))
  (instP_ltm (surface (representative p)) (surface (representative x)))
  (instP_ltm (code (representative p)) (code (representative x))) q ->
 sequent H (allL L t E p) -> sequent H q.
Proof. intros [_ K];exact (Marked.logical_elim E (witnesses H) (representative p) (representative x) (representative q) K). Qed.

Theorem value_elim {P e G D A} L E H (p:assertion P e (A::G) D) (x:Marked.operand id e G A) v q :
 instance_of (instP_vl (display p) v)
  (instP_vl (surface (representative p)) (native_value x))
  (instP_vl (code (representative p)) (value e (marked_value x))) q ->
 sequent H (allV L A E p) -> sequent H q.
Proof. intros [_ K];exact (Marked.value_elim E (witnesses H) (representative p) x (representative q) K). Qed.

Theorem vtype_elim {P e G D} L (E:plenv e) H (p:assertion P (liftV e) (shiftV G) (shiftLV D)) A q :
 instance_of (instP_vty (display p) A)
  (instP_vty (surface (representative p)) A)
  (instP_vty (code (representative p)) (hV e A)) q -> sequent H (allTV L p) -> sequent H q.
Proof. intros [_ K];exact (Marked.vtype_elim E (witnesses H) (representative p) A (representative q) K). Qed.

Theorem ctype_elim {P e G D} L (E:plenv e) H (p:assertion P (liftC e) (shiftC G) (shiftLC D)) B q :
 instance_of (instP_cty (display p) B)
  (instP_cty (surface (representative p)) B)
  (instP_cty (code (representative p)) (hC e B)) q -> sequent H (allTC L p) -> sequent H q.
Proof. intros [_ K];exact (Marked.ctype_elim E (witnesses H) (representative p) B (representative q) K). Qed.

Lemma map_leaves_identity H: map (map_values id) H=H.
Proof. induction H;cbn;[reflexivity|rewrite leaves_identity,IHlist;reflexivity]. Qed.

Definition exports (P:presentation) G D H p :=
 exists K q,Forall2 (P G) H K /\ P G p q /\ Language.proves G D K q.
Theorem forget {P G D} H (p:assertion P schematic G D) :
 sequent H p -> exports P G D (map display H) (display p).
Proof.
 intro T;exists (Marked.surfaces (witnesses H)),(surface (representative p));split.
 - clear T;induction H;[constructor|constructor;[apply realizes|exact IHlist]].
 - split;[apply realizes|]. pose proof (Marked.forget id G D _ _ T) as K.
   unfold normalized_proves in K;rewrite leaves_identity in K.
   now rewrite map_leaves_identity in K.
Qed.
Print Assumptions forget.
