(* The domain of a value application belongs to the marked expression.
   It is determined by the chosen formation derivation. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import
 Language FreshFormulas Marked Presentation Reindex Predicates TypeInstances.
Import ListNotations.
Definition value_relation := list vty -> vty -> vl -> vl -> Prop.

Section displays.
Variable R:value_relation.
Inductive shown (G:list vty) (D:list lty) : lty -> ltm -> ltm -> Prop :=
| SVar i t : nth_error D i=Some t -> shown G D t (var_ltm i) (var_ltm i)
| SLam A t p q : shown (A::G) D t p q -> shown G D (LArrV A t) (LLamV A p) (LLamV A q)
| SApp A t f g v w : shown G D (LArrV A t) f g -> R G A v w -> shown G D t (LAppV f v) (LAppV g w)
| SPLam t u p q : shown G (t::D) u p q -> shown G D (LArrL t u) (LLamL t p) (LLamL t q)
| SPApp t u f g x y : shown G D (LArrL t u) f g -> shown G D t x y -> shown G D u (LAppL f x) (LAppL g y)
| SEq A v w x y : R G A v x -> R G A w y -> shown G D LProp (PEq A v w) (PEq A x y)
| SImp p q r s : shown G D LProp p r -> shown G D LProp q s -> shown G D LProp (PImp p q) (PImp r s)
| SAll A p q : shown (A::G) D LProp p q -> shown G D LProp (PAllV A p) (PAllV A q)
| SPAll t p q : shown G (t::D) LProp p q -> shown G D LProp (PAllL t p) (PAllL t q)
| STAll p q : shown (shiftV G) (shiftLV D) LProp p q -> shown G D LProp (PAllTV p) (PAllTV q)
| SCAll p q : shown (shiftC G) (shiftLC D) LProp p q -> shown G D LProp (PAllTC p) (PAllTC q)
| SAdm B C p q : shown G D (CRel B C) p q -> shown G D LProp (PAdm B C p) (PAdm B C q).
End displays.

Record expression (R:value_relation) (e:tyenv) G D t := {
 display:ltm; interpretation:Marked.expression id e G D t;
 exhibits:shown R G D t display (surface interpretation)
}.
Arguments display {R e G D t} _.
Arguments interpretation {R e G D t} _.
Arguments exhibits {R e G D t} _.
Definition assertion R e G D := expression R e G D LProp.
Definition readings {R e G D} (H:list (assertion R e G D)) := map interpretation H.
Definition sequent {R e G D} (H:list (assertion R e G D)) (p:assertion R e G D) := Marked.sequent (readings H) (interpretation p).
Definition source_operands (R:value_relation) := forall G A v,G ⊢PLv v:A -> R G A (LocalPrograms.elabV true v) v.
Lemma source_formulas R (E:source_operands R) G D x t : G ⨾ D ⊢ₗ x:t -> shown R G D t (fresh_formula x) x.
Proof. induction 1;cbn [fresh_formula map_values];econstructor;eauto. Qed.
Definition origin {R} (E:source_operands R) G D (x:ltm) t (PG:Literal.pureG G) (PD:Forall (fun a=>plL a=true) D) (T:G ⨾ D ⊢ₗ x:t) (Pl:plL t=true) : expression R schematic G D t.
Proof. refine {|display:=fresh_formula x;interpretation:=source_mark G D x t PG PD T Pl|};apply source_formulas;assumption. Defined.
Fixpoint origins {R} (E:source_operands R) G D (H:list ltm) PG PD :
 Forall (fun p=>G ⨾ D ⊢ₗ p:LProp) H -> list (assertion R schematic G D) :=
 match H as K return Forall (fun p=>G ⨾ D ⊢ₗ p:LProp) K -> _ with
 | []=>fun _=>[] |p::K=>fun T=>origin E G D p LProp PG PD (Forall_inv T) eq_refl::origins E G D K PG PD (Forall_inv_tail T) end.
Lemma origins_readings {R} (E:source_operands R) G D H PG PD T :
 Marked.readings (readings (origins E G D H PG PD T))=map (RelationRenaming.tyren shift id) H.
Proof. induction H;[reflexivity|cbn;f_equal;apply IHlist]. Qed.
Theorem translate {R} (E:source_operands R) G D H p PG PD TH Tp : G ⨾ D ⨾ H ⊩ p ->
 sequent (origins E G D H PG PD TH) (origin E G D p LProp PG PD Tp eq_refl).
Proof.
 intro P;unfold sequent,Marked.sequent;rewrite origins_readings,(Literal.source_context _ PG),(Literal.source_logical_context _ PD).
 eapply Weakening.extends_proof;[apply (ProofRenaming.rename_derivation _ _ _ _ P shift id)|apply Weakening.extends_tail].
Qed.
Definition implication {R e G D} (p q:assertion R e G D) : assertion R e G D.
Proof. exact {| display:=PImp (display p) (display q);interpretation:=Marked.implication (interpretation p) (interpretation q);
 exhibits:=SImp R G D _ _ _ _ (exhibits p) (exhibits q)|}. Defined.
Theorem assumption_rule {R e G D} H (p:assertion R e G D) : In p H -> sequent H p.
Proof. intro I;apply Marked.assumption_rule,in_map,I. Qed.
Theorem implication_intro {R e G D} H (p q:assertion R e G D) :
 sequent (p::H) q -> sequent H (implication p q).
Proof. apply Marked.implication_intro. Qed.
Theorem implication_elim {R e G D} H (p q:assertion R e G D) :
 sequent H (implication p q) -> sequent H p -> sequent H q.
Proof. apply Marked.implication_elim. Qed.
Theorem cut {R e G D} H (p q:assertion R e G D) :
 sequent H p -> sequent (p::H) q -> sequent H q.
Proof. apply Marked.cut. Qed.

Definition allV {R e G D} A (E:plenv e) (x:assertion R e (A::G) D) : assertion R e G D.
Proof. refine {|display:=PAllV A (display x);interpretation:=Marked.allV A E (interpretation x)|};constructor;apply exhibits. Defined.
Definition allL {R e G D} t (E:plenv e) (x:assertion R e G (t::D)) : assertion R e G D.
Proof. refine {|display:=PAllL t (display x);interpretation:=Marked.allL t E (interpretation x)|};constructor;apply exhibits. Defined.
Definition allTV {R e G D} (x:assertion R (liftV e) (shiftV G) (shiftLV D)) : assertion R e G D.
Proof. refine {|display:=PAllTV (display x);interpretation:=Marked.allTV (interpretation x)|};constructor;apply exhibits. Defined.
Definition allTC {R e G D} (x:assertion R (liftC e) (shiftC G) (shiftLC D)) : assertion R e G D.
Proof. refine {|display:=PAllTC (display x);interpretation:=Marked.allTC (interpretation x)|};constructor;apply exhibits. Defined.

Definition renames (R:value_relation) := forall G A x y, R G A x y -> forall α β g K,ren_ok α β g G K ->
 R K (ren_vty α β A) (ren_vl α β g x) (ren_vl α β g y).
Definition retypes (R:value_relation) := forall G A x y, R G A x y -> forall a b,
 R (tyG a b G) (subst_vty a b A) (sv a b x) (sv a b y).
Lemma shown_rename R (F:renames R) G D t x y : shown R G D t x y ->
 forall a b g l K J,ren_ok a b g G K -> lscope a b l D J ->
 shown R K J (ren_lty a b t) (ren_ltm a b g l x) (ren_ltm a b g l y).
Proof.
 induction 1;intros;cbn [ren_lty ren_ltm] in *;try solve [econstructor;eauto using ren_ok_cons,ren_ok_shiftV,
 ren_ok_shiftC,lscope_cons,lscope_V,lscope_C]. constructor.
 match goal with H:lscope _ _ _ _ _,Q:nth_error _ _=Some _ |- _=>rewrite H,Q;reflexivity end.
all: constructor;eapply IHshown;eassumption.
Qed.
Lemma shown_types R (F:retypes R) G D t x y : shown R G D t x y ->
 forall a b,shown R (tyG a b G) (tyD a b D) (subst_lty a b t) (sf a b x) (sf a b y).
Proof.
 induction 1;intros;cbn [sf subst_lty] in *;try solve [econstructor;eauto].
 - constructor;unfold tyD;rewrite nth_error_map,H;reflexivity.
 - constructor;rewrite <-tyG_V,<-tyD_V;apply IHshown.
 - constructor;rewrite <-tyG_C,<-tyD_C;apply IHshown.
Qed.
Definition id_natural : natural_values id := fun _ _ _ _=>eq_refl.
Definition move {R e G D t} (F:renames R) α β a b g l f K J (P:placement α β a b g e f G K) (L:lscope α β l D J)
 (x:expression R e G D t) : expression R f K J (ren_lty α β t).
Proof.
 refine {|display:=ren_ltm α β g l (display x);interpretation:=Reindex.move _ _ _ _ _ _ _ _ _ id_natural P L (interpretation x)|}.
 eapply shown_rename;[exact F|apply exhibits|eapply placed_native,P|exact L].
Defined.

Definition inst_vtype {R e G D} (F:retypes R) (E:plenv e) (x:assertion R (liftV e) (shiftV G) (shiftLV D)) (A:vty) : assertion R e G D.
Proof.
 refine {|display:=instP_vty (display x) A;interpretation:=instantiate_vtype identity_natural_types E (interpretation x) A|}.
 change (shown R G D LProp (instP_vty (display x) A) (instP_vty (surface (interpretation x)) A)).
 unfold instP_vty;rewrite <-!sf_sub;pose proof (shown_types _ F _ _ _ _ _ (exhibits x) (scons A var_vty) var_cty) as T.
 now rewrite tyG_vinst,tyD_vinst in T.
Defined.
Definition inst_ctype {R e G D} (F:retypes R) (E:plenv e) (x:assertion R (liftC e) (shiftC G) (shiftLC D)) (B:cty) : assertion R e G D.
Proof.
 refine {|display:=instP_cty (display x) B;interpretation:=instantiate_ctype identity_natural_types E (interpretation x) B|}.
 change (shown R G D LProp (instP_cty (display x) B) (instP_cty (surface (interpretation x)) B)).
 unfold instP_cty;rewrite <-!sf_sub;pose proof (shown_types _ F _ _ _ _ _ (exhibits x) var_vty (scons B var_cty)) as T.
 now rewrite tyG_cinst,tyD_cinst in T.
Defined.
Theorem vtype_elim {R e G D} F E H (x:assertion R (liftV e) (shiftV G) (shiftLV D)) A :
 sequent H (allTV x) -> sequent H (inst_vtype F E x A).
Proof. apply eliminate_vtype. Qed.
Theorem ctype_elim {R e G D} F E H (x:assertion R (liftC e) (shiftC G) (shiftLC D)) A :
 sequent H (allTC x) -> sequent H (inst_ctype F E x A).
Proof. apply eliminate_ctype. Qed.

Definition wkV {R e G D} (F:renames R) A (p:assertion R e G D) : assertion R e (A::G) D :=
 move F id id id id shift id e (A::G) D (place_wk e G A) (lscope_id D) p.
Definition wkL {R e G D} (F:renames R) t (p:assertion R e G D) : assertion R e G (t::D) :=
 move F id id id id id shift e G (t::D) (place_id e G) (lscope_wk D t) p.
Definition wkTV {R e G D} (F:renames R) (p:assertion R e G D) : assertion R (liftV e) (shiftV G) (shiftLV D) :=
 move F shift id shift id id id (liftV e) (shiftV G) (shiftLV D) (place_Vwk e G) (lscope_Vwk D) p.
Definition wkTC {R e G D} (F:renames R) (p:assertion R e G D) : assertion R (liftC e) (shiftC G) (shiftLC D) :=
 move F id shift id shift id id (liftC e) (shiftC G) (shiftLC D) (place_Cwk e G) (lscope_Cwk D) p.
Theorem value_intro {R e G D A} F E H (p:assertion R e (A::G) D) :
 sequent (map (wkV F A) H) p -> sequent H (allV A E p).
Proof. apply Marked.value_intro;induction H;constructor;auto;split;reflexivity. Qed.
Theorem logical_intro {R e G D t} F E H (p:assertion R e G (t::D)) :
 sequent (map (wkL F t) H) p -> sequent H (allL t E p).
Proof. apply Marked.logical_intro;induction H;constructor;auto;split;reflexivity. Qed.
Theorem vtype_intro {R e G D} F H (p:assertion R (liftV e) (shiftV G) (shiftLV D)) :
 sequent (map (wkTV F) H) p -> sequent H (allTV p).
Proof. apply Marked.vtype_intro;induction H;constructor;auto;split;reflexivity. Qed.
Theorem ctype_intro {R e G D} F H (p:assertion R (liftC e) (shiftC G) (shiftLC D)) :
 sequent (map (wkTC F) H) p -> sequent H (allTC p).
Proof. apply Marked.ctype_intro;induction H;constructor;auto;split;reflexivity. Qed.

Definition assignments R G D J s t :=
 forall i u,nth_error D i=Some u -> shown R G J u (s i) (t i).
Lemma assign_v R (F:renames R) G D J s t A : assignments R G D J s t ->
 assignments R (A::G) D J (fun i=>lift_vl (s i)) (fun i=>lift_vl (t i)).
Proof.
 intros Q i u T;rewrite <-(rinstId'_lty u);eapply shown_rename;[exact F|apply (Q _ _ T)|apply same_scope|apply lscope_id].
Qed.
Lemma assign_l R (F:renames R) G D J s t u : assignments R G D J s t ->
 assignments R G (u::D) (u::J) (underL s) (underL t).
Proof.
 intros Q [|i] w T;[apply SVar,T|];change (shown R G (u::J) w (lift_ltm (s i)) (lift_ltm (t i))).
 rewrite <-(rinstId'_lty w);eapply shown_rename;[exact F|apply (Q _ _ T)|apply same_scope|apply lscope_wk].
Qed.
Lemma assign_tv R (F:renames R) G D J s t : assignments R G D J s t ->
 assignments R (shiftV G) (shiftLV D) (shiftLV J) (fun i=>lift_vty (s i)) (fun i=>lift_vty (t i)).
Proof.
 intros Q i w T;unfold shiftLV in T;rewrite nth_error_map in T;destruct (nth_error D i) eqn:H;[injection T as <-|discriminate].
 eapply shown_rename;[exact F|apply (Q _ _ H)|intro;apply nth_error_map|apply lscope_Vwk].
Qed.
Lemma assign_tc R (F:renames R) G D J s t : assignments R G D J s t ->
 assignments R (shiftC G) (shiftLC D) (shiftLC J) (fun i=>lift_cty (s i)) (fun i=>lift_cty (t i)).
Proof.
 intros Q i w T;unfold shiftLC in T;rewrite nth_error_map in T;destruct (nth_error D i) eqn:H;[injection T as <-|discriminate].
 eapply shown_rename;[exact F|apply (Q _ _ H)|intro;apply nth_error_map|apply lscope_Cwk].
Qed.
Lemma shown_predicates R (F:renames R) G D t p q : shown R G D t p q ->
 forall J s u,assignments R G D J s u -> shown R G J t (logical_sub s p) (logical_sub u q).
Proof.
 induction 1;intros;cbn [logical_sub];try solve [econstructor;eauto 7 using assign_v,assign_l,assign_tv,assign_tc].
 eapply H0;eassumption.
Qed.
Definition inst_predicate {R e G D t u} (F:renames R) (p:expression R e G (t::D) u) (x:expression R e G D t) : expression R e G D u.
Proof.
 refine {|display:=instP_ltm (display p) (display x);interpretation:=Predicates.substitute id_natural (interpretation p) (interpretation x)|}.
 change (shown R G D u (instP_ltm (display p) (display x)) (instP_ltm (surface (interpretation p)) (surface (interpretation x)))).
 unfold instP_ltm;rewrite <-!logical_substitution;eapply shown_predicates;[exact F|apply exhibits|].
 intros [|i] k H;[injection H as <-;apply exhibits|apply SVar,H].
Defined.
Theorem predicate_elim {R e G D t} F E H (p:assertion R e G (t::D)) (x:expression R e G D t) :
 sequent H (allL t E p) -> sequent H (inst_predicate F p x).
Proof. apply instantiate_predicate. Qed.
Print Assumptions translate.
Print Assumptions predicate_elim.

Definition reflexive_values (R:value_relation) := forall G A v,G ⊢Fv v:A -> R G A v v.
Definition related_values (R:value_relation) G K s t := forall i A,nth_error G i=Some A -> R K A (s i) (t i).
Definition substitutes (R:value_relation) := forall G A v w,R G A v w -> forall K s t,related_values R G K s t ->
 R K A (subst_vl var_vty var_cty s v) (subst_vl var_vty var_cty t w).
Lemma identities R (F:reflexive_values R) G D p t : G ⨾ D ⊢ₗF p:t -> shown R G D t p p.
Proof. induction 1;econstructor;eauto. Qed.
Theorem all_expressions {R} (F:reflexive_values R) e G D p t : plenv e -> G ⨾ D ⊢ₗF p:t ->
 exists x:expression R e G D t,display x=p.
Proof.
 intros E T;destruct (Marked.all_expressions id e G D t p (fun _ _ _ T=>T) E T) as [q Q].
 exists {|display:=p;interpretation:=q;exhibits:=ltac:(rewrite Q;exact (identities R F G D p t T))|};reflexivity.
Qed.
Record operand (R:value_relation) (e:tyenv) G A := {
 term:vl;
 operational:Marked.operand id e G A;
 value_proof:R G A term (native_value operational)
}.
Arguments term {R e G A} _.
Arguments operational {R e G A} _.
Arguments value_proof {R e G A} _.
Theorem all_values {R} (F:reflexive_values R) e G v A : plenv e -> G ⊢Fv v:A ->
 exists x:operand R e G A,term x=v.
Proof.
 intros E V;destruct (Marked.all_values id e G A v (fun _ _ _ T=>T) E V) as [w W].
 exists {|term:=v;operational:=w;value_proof:=ltac:(rewrite W;exact (F G A v V))|};reflexivity.
Qed.
Definition value_apply {R e G D A t} (f:expression R e G D (LArrV A t)) (v:operand R e G A) : expression R e G D t.
Proof. refine {|display:=LAppV (display f) (term v);interpretation:=Marked.value_application (interpretation f) (operational v)|};
 eapply SApp;[apply exhibits|apply value_proof]. Defined.
Definition predicate_apply {R e G D t u} (f:expression R e G D (LArrL t u)) (v:expression R e G D t) : expression R e G D u.
Proof. refine {|display:=LAppL (display f) (display v);interpretation:=Marked.logical_application (interpretation f) (interpretation v)|};
 eapply SPApp;apply exhibits. Defined.
