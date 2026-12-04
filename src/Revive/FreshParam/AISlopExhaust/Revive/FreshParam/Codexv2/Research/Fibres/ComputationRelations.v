(* Native interpretation of the relation constructors occurring in PL's
   CompRel rule. Type codes range over FPL syntax. Logical relations at
   value variables are extensional; computation variables additionally
   carry the two independent pointedness and admissibility laws. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Translate CtxEquiv.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import PublicPredicates ProgramPredicates.
From Revive.FreshParam.Codexv2.Research.Fibres Require Import RelationFormers TypeQuantifiers.
Import ListNotations.
Record span := Span { left:assignment;right:assignment;vrel:nat->vl->vl->Prop;crel:nat->cm->cm->Prop }.
Definition vobj a A := eval_type positive a A.
Definition cobj a B := eval_type negative a B.
Definition bindV e A B R := Span (add positive (left e) A) (add positive (right e) B) (scons R (vrel e)) (crel e).
Definition bindC e A B R := Span (add negative (left e) A) (add negative (right e) B) (vrel e) (scons R (crel e)).
Definition value_condition G A D C (r:vl->vl->Prop) :=
 forall v v' w w',ctx_equiv_v FPL G v v' A -> ctx_equiv_v FPL D w w' C -> (r v w<->r v' w').
Definition well G D e := forall i,computation_relation G (neg (left e) i) D (neg (right e) i) (crel e i).
Lemma wellV G D e A B R : well G D e -> well G D (bindV e A B R).
Proof. exact (fun H=>H). Qed.
Lemma wellC G D e A B R : well G D e -> computation_relation G A D B R -> well G D (bindC e A B R).
Proof. intros H S [|i];[exact S|apply H]. Qed.

Section interpretation.
Context (G D:list vty) (observe:cm->cm->Prop).
Fixpoint V (A:vty) (e:span) (v w:vl) : Prop := match A with
 |var_vty i=>vrel e i v w
 |TBool=>(v=VTru /\ w=VTru) \/ (v=VFls /\ w=VFls)
 |TProd A B=>exists x y a b,v=VPair x y /\ w=VPair a b /\ V A e x a /\ V B e y b
 |TU B=>C B e (Force v) (Force w)
 |TCase _|TOSum=>False end
with C (B:cty) (e:span) (m n:cm) : Prop := match B with
 |var_cty i=>crel e i m n
 |TObs=>observe m n
 |TArr A T=>forall v,FPL ∣ [] ∣ G ⊢v v:vobj (left e) A -> forall w,FPL ∣ [] ∣ D ⊢v w:vobj (right e) A ->
    V A e v w -> C T e (App m v) (App n w)
 |TAllV T=>forall A A' (r:vl->vl->Prop),value_condition G A D A' r -> C T (bindV e A A' r) (TAppV m A) (TAppV n A')
 |TAllC T=>forall B B' (r:cm->cm->Prop),computation_relation G B D B' r ->
    C T (bindC e B B' r) (TAppC m B) (TAppC n B')
 end.
End interpretation.

Lemma cancel_vtype (a:assignment) B A :
 vinst (subst_cty (up_vty_vty (pos a)) (up_vty_cty (neg a)) B) A=cobj (add positive a A) B.
Proof.
 unfold vinst,cobj;cbn [add eval_type pos neg];rewrite substSubst_cty;apply ext_cty.
 - intros [|i];[reflexivity|]. unfold funcomp,up_vty_vty,scons;cbn;unfold funcomp;rewrite renSubst_vty;apply idSubst_vty;reflexivity.
 - intro i;unfold funcomp,up_vty_cty;cbn;unfold funcomp;rewrite renSubst_cty;apply idSubst_cty;reflexivity.
Qed.
Lemma cancel_ctype (a:assignment) B T :
 cinst (subst_cty (up_cty_vty (pos a)) (up_cty_cty (neg a)) B) T=cobj (add negative a T) B.
Proof.
 unfold cinst,cobj;cbn [add eval_type pos neg];rewrite substSubst_cty;apply ext_cty.
 - intro i;unfold funcomp,up_cty_vty;cbn;unfold funcomp;rewrite renSubst_vty;apply idSubst_vty;reflexivity.
 - intros [|i];[reflexivity|]. unfold funcomp,up_cty_cty,scons;cbn;unfold funcomp;rewrite renSubst_cty;apply idSubst_cty;reflexivity.
Qed.

Theorem formation G D O : computation_relation G TObs D TObs O -> forall B e,well G D e ->
 computation_relation G (cobj (left e) B) D (cobj (right e) B) (C G D O B e).
Proof.
 intro Obs;induction B;intros e W.
 - apply W.
 - exact Obs.
 - cbn [C cobj eval_type subst_cty].
   apply intersections;intro z;apply guard;intro Vv;apply intersections;intro w;apply guard;intro Vw;apply guard;intro E.
   exact (pull (argument G _ _ z Vv) (argument D _ _ w Vw) _ (IHB e W)).
 - cbn [C cobj eval_type subst_cty].
   apply intersections;intro A;apply intersections;intro A';apply intersections;intro r;apply guard;intro R.
   eapply (pull (vtype G _ A) (vtype D _ A'));rewrite !cancel_vtype;exact (IHB (bindV e A A' r) (wellV _ _ _ _ _ _ W)).
 - cbn [C cobj eval_type subst_cty].
   apply intersections;intro A;apply intersections;intro A';apply intersections;intro r;apply guard;intro R.
   eapply (pull (ctype G _ A) (ctype D _ A'));rewrite !cancel_ctype;exact (IHB (bindC e A A' r) (wellC _ _ _ _ _ _ W R)).
Qed.
Definition native_relation G := C G G (fun m n=>ctx_equiv FPL G m n TObs).
Theorem native_formation G B e : well G G e ->
 computation_relation G (cobj (left e) B) G (cobj (right e) B) (native_relation G B e).
Proof. apply formation,same_result. Qed.
Print Assumptions native_formation.
