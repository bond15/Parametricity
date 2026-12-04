(* Literal identity extension at every ordinary type, applied to arbitrary
   native operands in arbitrary native contexts. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Values.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Marked TypedDisplay Native Identity RelationRenaming Literal FreshFormulas.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Equality Presentation.
Import ListNotations.

Definition logical_variable e G D i t (H:nth_error D i=Some t) : Native.expression e G D t.
Proof.
 unshelve epose (M:={|surface:=var_ltm i;code:=var_ltm i;native_formation:=FL_Var G D i t H;
    elaborates:=I_logvar e G i;code_formation:=ltac:(apply L_Var;rewrite nth_error_map,H;reflexivity)|}:Marked.expression id e G D t).
 refine {|display:=var_ltm i;interpretation:=M;exhibits:=SVar vequation G D i t H|}.
Defined.
Definition conjunction {e G D} (E:plenv e) (x y:Native.assertion e G D) : Native.assertion e G D :=
 let z:=logical_variable e G (LProp::D) 0 LProp eq_refl in
 let wk:=@TypedDisplay.wkL vequation e G D reindex LProp in
 allL LProp E (implication (implication (wk x) (implication (wk y) z)) z).
Definition equivalence {e G D} (E:plenv e) (x y:Native.assertion e G D) : Native.assertion e G D :=
 conjunction E (implication x y) (implication y x).
Lemma equivalence_display {e G D} E (x y:Native.assertion e G D) :
 display (equivalence E x y)=PIff (display x) (display y).
Proof. reflexivity. Qed.
Lemma equivalence_code {e G D} E (x y:Native.assertion e G D) :
 code (interpretation (equivalence E x y))=PIff (code (interpretation x)) (code (interpretation y)).
Proof. reflexivity. Qed.

Definition native_predicate {e G D t} (z:ltm) (T:G ⨾ D ⊢ₗF z:t) (E:plenv e) (q:ltm)
 (I:formula e G z q) (U:hG e G ⨾ map (hL e) D ⊢ₗ q:hL e t) : Native.expression e G D t.
Proof.
 unshelve epose (m:={|surface:=z;code:=q;native_formation:=T;elaborates:=_;code_formation:=U|}:Marked.expression id e G D t).
 { rewrite Presentation.leaves_identity;exact I. }
 refine {|display:=z;interpretation:=m;exhibits:=TypedDisplay.identities _ Native.reflexive G D z t T|}.
Defined.
Theorem value_relation G D A : plV A=true -> G ⨾ D ⊢ₗF relV A eqEnv:Rel A A ->
 exists r:Native.expression schematic G D (Rel A A),
 display r=relV A eqEnv /\ code (interpretation r)=relV (hV schematic A) eqEnv.
Proof.
 intros PA T;destruct (formula_total _ _ _ _ T schematic basic_pl) as (q & Q & U).
 exists (native_predicate _ T basic_pl q Q U);split;[reflexivity|].
 change (q=relV (hV schematic A) eqEnv).
 rewrite (plain_mark _ _ _ _ Q (proj1 plain_rel _ _ PA pure_eqenv) _ _ schematic_represents),
 (ordinary_hV _ _ _ _ schematic_represents PA), (proj1 rel_natural _ _ _ _ _ _ _ (tracks_eqenv shift id));reflexivity.
Qed.
Theorem value_rule G D A (PA:plV A=true) (T:G ⨾ D ⊢ₗF relV A eqEnv:Rel A A)
 (x y:Native.operand schematic G A) : exists p:Native.assertion schematic G D,
 display p=PIff (app2 (relV A eqEnv) (term x) (term y)) (PEq A (term x) (term y)) /\
 forall H,sequent H p.
Proof.
 destruct (value_relation _ _ _ PA T) as (r & U & V).
 exists (equivalence basic_pl (value_apply (value_apply r x) y) (Equality.equality x y));split.
 - rewrite equivalence_display;change (PIff (app2 (display r) (term x) (term y)) (PEq A (term x) (term y))=PIff (app2 (relV A eqEnv) (term x) (term y)) (PEq A (term x) (term y)));now rewrite U.
 - intros H;unfold Native.sequent,TypedDisplay.sequent,Marked.sequent;rewrite equivalence_code.
   change (hG schematic G ⨾ map (hL schematic) D ⨾ Marked.readings (TypedDisplay.readings H) ⊩ PIff (app2 (code (interpretation r)) (value schematic (Marked.marked_value (operational x)))
       (value schematic (Marked.marked_value (operational y)))) (PEq (hV schematic A)
       (value schematic (Marked.marked_value (operational x))) (value schematic (Marked.marked_value (operational y))))).
   rewrite V;apply D_IdExtV;apply value_typing.
Qed.
Print Assumptions value_rule.

From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require RelationFormation.
Lemma ordinary_formation G D A : plV A=true -> G ⨾ D ⊢ₗF relV A eqEnv:Rel A A.
Proof.
 intro P;pose proof (proj1 RelationFormation.relation_formation _ P G D eqEnv (RelationFormation.well_eq _ _)) as T.
 unfold tLV,tRV in T;cbn [eqEnv vL cL vR cR] in T;now rewrite instId'_vty in T.
Qed.
Theorem ordinary_value G D A (PA:plV A=true) (x y:Native.operand schematic G A) :
 exists p:Native.assertion schematic G D,
 display p=PIff (app2 (relV A eqEnv) (term x) (term y)) (PEq A (term x) (term y)) /\
 forall H,sequent H p.
Proof. apply value_rule;[exact PA|apply ordinary_formation,PA]. Qed.
Theorem ordinary_computation G D B m n : plC B=true -> G ⊢Fc m:B -> G ⊢Fc n:B ->
 exists p:Native.assertion schematic G D,
 display p=PIff (appC (relC B eqEnv) m n) (PEqC B m n) /\ forall H,sequent H p.
Proof.
 intros PB M N;destruct (Native.all_values schematic G (VThunk m) (TU B) basic_pl (T_Thunk _ _ _ _ _ M)) as [x X].
 destruct (Native.all_values schematic G (VThunk n) (TU B) basic_pl (T_Thunk _ _ _ _ _ N)) as [y Y].
 destruct (ordinary_value G D (TU B) PB x y) as (p & E & H);exists p;split;[rewrite E,X,Y;reflexivity|exact H].
Qed.
Print Assumptions ordinary_value.
Print Assumptions ordinary_computation.
