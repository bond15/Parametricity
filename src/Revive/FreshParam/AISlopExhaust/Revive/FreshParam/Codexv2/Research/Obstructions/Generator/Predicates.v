(* Capture-avoiding substitution of arbitrary marked logical expressions.
   The expression being substituted can contain all native program forms;
   the predicate body can cross all four classes of binders. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Marked Reindex FreshFormulas.

Definition underL (s:nat->ltm) := scons (var_ltm 0) (fun i=>lift_ltm (s i)).
Fixpoint logical_sub (s:nat->ltm) (p:ltm) : ltm := match p with
 | var_ltm i=>s i
 | LLamV A p=>LLamV A (logical_sub (fun i=>lift_vl (s i)) p)
 | LAppV f v=>LAppV (logical_sub s f) v
 | LLamL t p=>LLamL t (logical_sub (underL s) p)
 | LAppL f p=>LAppL (logical_sub s f) (logical_sub s p)
 | PEq A v w=>PEq A v w
 | PImp p q=>PImp (logical_sub s p) (logical_sub s q)
 | PAllV A p=>PAllV A (logical_sub (fun i=>lift_vl (s i)) p)
 | PAllL t p=>PAllL t (logical_sub (underL s) p)
 | PAllTV p=>PAllTV (logical_sub (fun i=>lift_vty (s i)) p)
 | PAllTC p=>PAllTC (logical_sub (fun i=>lift_cty (s i)) p)
 | PAdm B C p=>PAdm B C (logical_sub s p)
 end.
Lemma logical_substitution p : forall s,
 logical_sub s p=subst_ltm var_vty var_cty var_vl s p.
Proof.
 induction p;intros;cbn [logical_sub subst_ltm];rewrite ?IHp,?IHp1,?IHp2,
 ?instId'_vty,?instId'_cty,?instId'_vl,?instId'_lty;
 try reflexivity;f_equal;apply ext_ltm;intros [|i];reflexivity.
Qed.
Lemma logical_ext s t p : (forall i,s i=t i) -> logical_sub s p=logical_sub t p.
Proof. intros E;rewrite !logical_substitution;apply ext_ltm;trivial. Qed.
Lemma logical_natural N (F:natural_values N) p : forall s,
 map_values N (logical_sub s p)=logical_sub (fun i=>map_values N (s i)) (map_values N p).
Proof.
 induction p;intros;cbn [logical_sub map_values];rewrite ?IHp,?IHp1,?IHp2;try reflexivity;
 f_equal;apply logical_ext;intros [|i];unfold underL,scons,lift_vl,lift_ltm,lift_vty,lift_cty;
 rewrite ?(natural_formula _ F);reflexivity.
Qed.

Theorem logical_representation e G p q : formula e G p q ->
 forall s t,(forall i, formula e G (s i) (t i)) -> formula e G (logical_sub s p) (logical_sub t q).
Proof.
 induction 1;intros s0 t0 T;cbn [logical_sub];try solve [auto|econstructor;eauto].
 all: econstructor;eapply IHformula;intros;first
  [apply (represented_renaming _ _ _ _ (T _) _ _ _ _ _ _ _ _ (place_wk _ _ _))
  |apply (represented_renaming _ _ _ _ (T _) _ _ _ _ _ _ _ _ (place_Vwk _ _))
  |apply (represented_renaming _ _ _ _ (T _) _ _ _ _ _ _ _ _ (place_Cwk _ _))
  |unfold underL;match goal with |- formula _ _ (scons _ _ ?i) _=>destruct i;[apply I_logvar|
        apply (represented_renaming _ _ _ _ (T _) _ _ _ _ _ _ _ _ (place_id _ _))] end].
Qed.

Definition formation := list vty -> list lty -> ltm -> lty -> Prop.
Definition has_renaming (F:formation) :=
 forall G D p t,F G D p t -> forall a b g l K J,
 ren_ok a b g G K -> lscope a b l D J -> F K J (ren_ltm a b g l p) (ren_lty a b t).
Definition has_variable (F:formation) :=
 forall G D i t,nth_error D i=Some t -> F G D (var_ltm i) t.
Definition assignment (F:formation) G D J s := forall i t,nth_error D i=Some t -> F G J (s i) t.
Lemma assign_value F (R:has_renaming F) G D J s A :
 assignment F G D J s -> assignment F (A::G) D J (fun i=>lift_vl (s i)).
Proof.
 intros T i t I;rewrite <-(rinstId'_lty t);apply (R _ _ _ _ (T _ _ I));[apply same_scope|apply lscope_id].
Qed.
Lemma assign_logical F (R:has_renaming F) (V:has_variable F) G D J s t :
 assignment F G D J s -> assignment F G (t::D) (t::J) (underL s).
Proof.
 intros T [|i] u I;[apply V,I|]. change (F G (t::J) (lift_ltm (s i)) u).
 rewrite <-(rinstId'_lty u);apply (R _ _ _ _ (T _ _ I));[apply same_scope|apply lscope_wk].
Qed.
Lemma assign_vtype F (R:has_renaming F) G D J s :
 assignment F G D J s -> assignment F (shiftV G) (shiftLV D) (shiftLV J) (fun i=>lift_vty (s i)).
Proof.
 intros T i t;unfold shiftLV;rewrite nth_error_map;destruct (nth_error D i) eqn:I;[|discriminate].
 intros [= <-];apply (R _ _ _ _ (T _ _ I));[intro;apply nth_error_map|apply lscope_Vwk].
Qed.
Lemma assign_ctype F (R:has_renaming F) G D J s :
 assignment F G D J s -> assignment F (shiftC G) (shiftLC D) (shiftLC J) (fun i=>lift_cty (s i)).
Proof.
 intros T i t;unfold shiftLC;rewrite nth_error_map;destruct (nth_error D i) eqn:I;[|discriminate].
 intros [= <-];apply (R _ _ _ _ (T _ _ I));[intro;apply nth_error_map|apply lscope_Cwk].
Qed.
Definition native_moves : has_renaming fltyped := retype_native.
Definition native_vars : has_variable fltyped := FL_Var.
Definition code_moves : has_renaming ltyped := retype_code.
Definition code_vars : has_variable ltyped := L_Var.
Lemma sub_native G D p t : G ⨾ D ⊢ₗF p:t -> forall s J, assignment fltyped G D J s ->
 G ⨾ J ⊢ₗF logical_sub s p:t.
Proof.
 induction 1;intros;cbn [logical_sub];try solve [eauto|econstructor;eauto 7 using
 assign_value,assign_vtype,assign_ctype,assign_logical,native_moves,native_vars].
 all: match goal with H:assignment _ _ _ _ _ |- _=>eapply H;eassumption end.
Qed.
Lemma sub_code G D p t : G ⨾ D ⊢ₗ p:t -> forall s J, assignment ltyped G D J s ->
 G ⨾ J ⊢ₗ logical_sub s p:t.
Proof.
 induction 1;intros;cbn [logical_sub];try solve [eauto|econstructor;eauto 7 using
 assign_value,assign_vtype,assign_ctype,assign_logical,code_moves,code_vars].
 all: match goal with H:assignment _ _ _ _ _ |- _=>eapply H;eassumption end.
Qed.
Lemma assign_one F (V:has_variable F) G D q t : F G D q t ->
 assignment F G (t::D) D (scons q var_ltm).
Proof. intros T [|i] u E;[injection E as <-;exact T|apply V,E]. Qed.

Definition substitute {N e G D t u} (F:natural_values N)
 (p:expression N e G (t::D) u) (x:expression N e G D t) : expression N e G D u.
Proof.
 refine {|surface:=instP_ltm (surface p) (surface x);code:=instP_ltm (code p) (code x)|}.
 - unfold instP_ltm;rewrite <-logical_substitution;eapply sub_native;[exact (native_formation p)|].
   apply assign_one;[exact FL_Var|exact (native_formation x)].
 - unfold instP_ltm;rewrite <-!logical_substitution,logical_natural by exact F.
   eapply logical_representation;[apply elaborates|intros [|i];[apply elaborates|apply I_logvar]].
 - unfold instP_ltm;rewrite <-logical_substitution;eapply sub_code;[exact (code_formation p)|].
   apply assign_one;[exact L_Var|exact (code_formation x)].
Defined.
Theorem instantiate_predicate {N e G D t} (F:natural_values N) E H
 (p:assertion N e G (t::D)) (x:expression N e G D t) :
 sequent H (allL t E p) -> sequent H (substitute F p x).
Proof. apply (logical_elim E H p x (substitute F p x));split;reflexivity. Qed.
Print Assumptions instantiate_predicate.
