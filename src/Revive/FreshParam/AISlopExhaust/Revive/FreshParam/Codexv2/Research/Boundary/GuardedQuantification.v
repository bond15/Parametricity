(* Guarded universal quantification at a split native interface.  Both
   symbolic sides use the same map from public values. The section gives
   a uniform argument that makes this particular graph mark reflexive. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived Translate Safety.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts Adapters NativeAlgebra.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Reindex Marked TypedDisplay.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Native Equality.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Kernel Values Patterns Positive PositiveGraph NativeGraph ProgramTemplates ValueInstantiation.
Import ListNotations.

Definition fill v z := subst_vl var_vty var_cty (scons z var_vl) v.
Definition keyed O body z := PEq O body (ren_vl id id shift (fill body z)).
Definition guarded A T g p := PAllV A (PAllV T (PImp g (lift_vl p))).

Lemma lookup_guard O body z : instP_vl (keyed O body z) z = PEq O (fill body z) (fill body z).
Proof. unfold instP_vl,keyed;cbn [subst_ltm];rewrite subst_id_vty,subst_vl_shift;reflexivity. Qed.
Lemma inst_vl_lift_vl p z : instP_vl (lift_vl p) z=p.
Proof. unfold instP_vl,lift_vl;rewrite renSubst_ltm;apply idSubst_ltm;reflexivity. Qed.
Lemma eliminate_self p : instP_vl (ren_ltm id id (up_ren shift) id p) (var_vl 0)=p.
Proof. unfold instP_vl;rewrite renSubst_ltm;apply idSubst_ltm;intros [|i];reflexivity. Qed.
Lemma twice_weakened p :
 instP_vl (ren_ltm id id (up_ren shift) id (ren_ltm id id (up_ren shift) id p)) (var_vl 1)=lift_vl p.
Proof. unfold instP_vl,lift_vl;rewrite renRen_ltm,renSubst_ltm,rinstInst'_ltm;apply ext_ltm;intros [|i];reflexivity. Qed.
Lemma instantiate_assumption G D H A p : G ⨾ D ⨾ H ⊩ lift_vl (PAllV A p) -> G ⊢PLv var_vl 0:A -> G ⨾ D ⨾ H ⊩ p.
Proof.
 intros Hyp V;rewrite <-(eliminate_self p);eapply D_AllVE;[|exact V].
 unfold lift_vl in Hyp;cbn [ren_ltm] in Hyp;rewrite rinstId'_vty in Hyp;exact Hyp.
Qed.
Theorem from_ordinary G D H A T g p : G ⨾ D ⨾ H ⊩ PImp (PAllV A p) (guarded A T g p).
Proof.
 apply D_ImpI,D_AllVI,D_AllVI,D_ImpI.
 rewrite <-(twice_weakened p);eapply D_AllVE;[|apply T_Var;reflexivity].
 apply D_Hyp;right;left;unfold lift_vl;cbn [ren_ltm];now rewrite !rinstId'_vty.
Qed.
Theorem to_ordinary G D H A T O body z p : T::A::G ⊢PLv body:O -> A::G ⊢PLv z:T ->
 G ⨾ D ⨾ H ⊩ PImp (guarded A T (keyed O body z) p) (PAllV A p).
Proof.
 intros B Z;apply D_ImpI,D_AllVI.
 pose (H':=map lift_vl (guarded A T (keyed O body z) p :: H)).
 assert (All: A::G ⨾ D ⨾ H' ⊩ PAllV T (PImp (keyed O body z) (lift_vl p))).
 { eapply instantiate_assumption;[apply D_Hyp;left;reflexivity|apply T_Var;reflexivity]. }
 pose proof (D_AllVE _ _ _ _ _ _ All Z) as Inst.
 change (A::G ⨾ D ⨾ H' ⊩ PImp (instP_vl (keyed O body z) z) (instP_vl (lift_vl p) z)) in Inst.
 rewrite lookup_guard,inst_vl_lift_vl in Inst. eapply D_ImpE;[exact Inst|].
 apply D_Refl;eapply plug_values_typed;[apply head_values,Z|exact B].
Qed.

Lemma image_fill e p z : value e (fill p z)=fill (value e p) (value e z).
Proof. apply (proj1 abstract_program_substitution);intros [|i];reflexivity. Qed.
Lemma image_wk e p : value e (ren_vl id id shift p)=ren_vl id id shift (value e p).
Proof. exact (proj1 at_program _ _ _ _ _ _ _ _ (aligned_id e)). Qed.

Definition plug_operand {e G T O} (f:Marked.operand id e (T::G) O) (z:Marked.operand id e G T) : Marked.operand id e G O.
Proof.
 refine {|native_value:=fill (native_value f) (native_value z);marked_value:=fill (marked_value f) (marked_value z)|}.
 - apply (plug_values_typed _ _ _ _ _ _ (head_values _ _ _ _ (value_formation z)) (value_formation f)).
 - eapply item_substitution;[eapply head_assignment;exact (value_elaboration z)|exact (value_elaboration f)].
 - rewrite image_fill;apply (plug_values_typed _ _ _ _ _ _ (head_values _ _ _ _ (value_typing z)) (value_typing f)).
Defined.
Definition weaken_operand {e G O} T (f:Marked.operand id e G O) : Marked.operand id e (T::G) O.
Proof.
 refine {|native_value:=ren_vl id id shift (native_value f);marked_value:=ren_vl id id shift (marked_value f)|}.
 - apply typed_wk,value_formation.
 - pose proof (placed_slot _ _ _ _ _ _ _ _ _ _ _ _ (place_wk e G T) (value_elaboration f)) as K.
   now rewrite rinstId'_vty in K.
 - rewrite image_wk;apply weakenV,value_typing.
Defined.
Lemma weaken_equation G A T x y : vequation G A x y -> vequation (T::G) A (ren_vl id id shift x) (ren_vl id id shift y).
Proof.
 intro V;pose proof (Native.reindex _ _ _ _ V id id shift (T::G) (placed_native _ _ _ _ _ _ _ _ _ (place_wk schematic G T))) as E.
 now rewrite rinstId'_vty in E.
Qed.

(* The operation at public argument #0 may also depend on the ordinary
   argument #1 and on the ambient context. Its named section is sufficient
   for guarded quantification at this interface. *)
Record section_data e G A T O := {
 op : Marked.operand id e (T::A::G) O;
 witness : Marked.operand id e (A::G) T;
 private : vl;
 section_eq : vequation (A::G) O (native_value (plug_operand op witness)) private
}.
Arguments op {_ _ _ _ _} _.
Arguments witness {_ _ _ _ _} _.
Arguments private {_ _ _ _ _} _.
Arguments section_eq {_ _ _ _ _} _.

Definition graph_mark {e G D A T O} (S:section_data e G A T O) : Native.assertion e (T::A::G) D.
Proof.
 pose (l:=op S).
 pose (r:=weaken_operand T (plug_operand l (witness S))).
 exact (Equality.equality (present_operand (native_value l) l (value_refl _ _ _ (value_formation l)))
   (present_operand (ren_vl id id shift (private S)) r (weaken_equation _ _ _ _ _ (value_sym _ _ _ _ (section_eq S))))).
Defined.
Lemma graph_reading {e G D A T O} (S:section_data e G A T O) : code (interpretation (@graph_mark _ _ D _ _ _ S)) =
 keyed (hV e O) (value e (marked_value (op S))) (value e (marked_value (witness S))).
Proof.
 change (PEq (hV e O) (value e (marked_value (op S))) (value e (ren_vl id id shift (fill (marked_value (op S)) (marked_value (witness S))))) =
   keyed (hV e O) (value e (marked_value (op S))) (value e (marked_value (witness S)))).
 rewrite image_wk,image_fill;reflexivity.
Qed.
Definition protect {e G D A T O} (P:plenv e) (S:section_data e G A T O) (p:Native.assertion e (A::G) D) : Native.assertion e G D :=
 TypedDisplay.allV A P (TypedDisplay.allV T P (TypedDisplay.implication (graph_mark S) (TypedDisplay.wkV Native.reindex T p))).
Lemma protection_reading {e G D A T O} P (S:section_data e G A T O) (p:Native.assertion e (A::G) D) :
 code (interpretation (protect P S p))=guarded (hV e A) (hV e T)
   (keyed (hV e O) (value e (marked_value (op S))) (value e (marked_value (witness S)))) (code (interpretation p)).
Proof.
 change (guarded (hV e A) (hV e T) (code (interpretation (@graph_mark _ _ D _ _ _ S))) (code (interpretation p)) =
    guarded (hV e A) (hV e T) (keyed (hV e O) (value e (marked_value (op S))) (value e (marked_value (witness S)))) (code (interpretation p))).
 now rewrite graph_reading.
Qed.

Theorem native_guarded_quantification {e G D A T O} H P (S:section_data e G A T O) (p:Native.assertion e (A::G) D) :
 Native.sequent H (TypedDisplay.implication (TypedDisplay.allV A P p) (protect P S p)) /\
 Native.sequent H (TypedDisplay.implication (protect P S p) (TypedDisplay.allV A P p)).
Proof.
 split;unfold Native.sequent,TypedDisplay.sequent,Marked.sequent.
 - change (hG e G ⨾ map (hL e) D ⨾ Marked.readings (TypedDisplay.readings H) ⊩ PImp (PAllV (hV e A) (code (interpretation p))) (code (interpretation (protect P S p)))).
   rewrite protection_reading;apply from_ordinary.
 - change (hG e G ⨾ map (hL e) D ⨾ Marked.readings (TypedDisplay.readings H) ⊩ PImp (code (interpretation (protect P S p))) (PAllV (hV e A) (code (interpretation p)))).
   rewrite protection_reading;apply to_ordinary;[exact (value_typing (op S))|exact (value_typing (witness S))].
Qed.

Lemma ret_var_wk A : ren_vl id id shift (VThunk (ret A (var_vl 0)))=VThunk (ret A (var_vl 1)).
Proof. rewrite rinstInst'_vl;cbn [subst_vl];rewrite ret_sub;f_equal;f_equal;apply idSubst_vty;reflexivity. Qed.
Lemma shape_atom A x : atom A -> shaped A x.
Proof. destruct A;cbn;tauto. Qed.

Theorem adapter_section e G A : plenv e -> plV A=true -> atom A ->
 exists S:section_data e G A (trV A) (TU (FTy A)),
  (forall D,display (@graph_mark _ _ D _ _ _ S)=graph A (var_vl 0) (var_vl 1)) /\
  native_value (witness S)=converted false true A (var_vl 0).
Proof.
 intros P N K. set (x:=var_vl 0). set (z:=var_vl 0).
 assert (X:A::G ⊢Fv x:A) by (apply T_Var;reflexivity).
 assert (Z:trV A::A::G ⊢Fv z:trV A) by (apply T_Var;reflexivity).
 assert (Sx:shaped A x) by (apply shape_atom,K).
 assert (T:trV A::A::G ⊢Fv VThunk (return_map true false A z):TU (FTy A)).
 { apply T_Thunk;exact (return_typed true false _ _ _ N Z). }
 pose proof (converted_typed false true A _ x N Sx X) as W.
 destruct (Marked.all_values id e _ _ _ (fun _ _ _ T=>T) P T) as (fn & Fn).
 destruct (Marked.all_values id e _ _ _ (fun _ _ _ T=>T) P W) as (w & Wn).
 assert (Sec:vequation (A::G) (TU (FTy A)) (native_value (plug_operand fn w)) (VThunk (ret A x))).
 { change (vequation (A::G) (TU (FTy A)) (fill (native_value fn) (native_value w)) (VThunk (ret A x)));rewrite Fn,Wn.
   unfold fill;cbn [subst_vl];rewrite return_sub. apply value_thunk,export_eq;assumption. }
 exists {|op:=fn;witness:=w;private:=VThunk (ret A x);section_eq:=Sec|};split;[|exact Wn].
 intro D;change (PEq (TU (FTy A)) (native_value fn) (ren_vl id id shift (VThunk (ret A x))) = graph A (var_vl 0) (var_vl 1)).
 unfold x,z in *;rewrite Fn,ret_var_wk;reflexivity.
Qed.

Definition paper_guard A p := guarded A (trV A) (graph A (var_vl 0) (var_vl 1)) p.
Theorem adapter_quantification e G D A (p:Native.assertion e (A::G) D) P :
 plV A=true -> atom A ->
 exists q:Native.assertion e G D, display q=paper_guard A (display p) /\
 forall H, Native.sequent H (TypedDisplay.implication (TypedDisplay.allV A P p) q) /\
           Native.sequent H (TypedDisplay.implication q (TypedDisplay.allV A P p)).
Proof.
 intros N K;destruct (adapter_section e G A P N K) as (S & Eq & W).
 exists (protect P S p);split;[|intro H;apply native_guarded_quantification].
 change (guarded A (trV A) (display (@graph_mark _ _ D _ _ _ S)) (display p)=paper_guard A (display p)).
 now rewrite Eq.
Qed.
Print Assumptions native_guarded_quantification.
Print Assumptions adapter_quantification.
