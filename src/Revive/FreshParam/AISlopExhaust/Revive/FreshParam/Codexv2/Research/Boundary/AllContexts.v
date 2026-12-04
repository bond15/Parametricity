(* Congruence of the generic proof semantics in every typed native FPL
   program context, including contexts that bind variables of the hole. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import ProgramTemplates UniformContexts UniformOperations OrdinaryCongruence.
Import ListNotations.

Definition compatible_v G A x y := exists p q, lowerV (compiler_env G) x p /\ lowerV (compiler_env G) y q /\ val_eq (backend G) (convertV A) p q.
Definition compatible_c G B m n := exists p q, lowerC (compiler_env G) m p /\ lowerC (compiler_env G) n q /\ comp_eq (backend G) (convertC B) p q.

Lemma computation_certificate G B m n : compatible_c G B m n <-> proves G [] [] (PEqC B m n).
Proof.
 split.
 - intros (p & q & L & R & E);eapply introduce;[split;[exact L|exact (c_left _ _ _ _ E)]|
   split;[exact R|exact (c_right _ _ _ _ E)]|exact (symbolic E)].
 - intro E;destruct (eliminate _ _ _ _ E) as (p & q & [L T] & [R U] & D).
   exists p,q;split;[exact L|split;[exact R|]]. apply build_c;[exact T|exact U|
   exact (proj2 (lowered_ordinary _) _ _ L (basic_ordinary G))|exact (proj2 (lowered_ordinary _) _ _ R (basic_ordinary G))|exact D].
Qed.
Lemma value_certificate G A x y : compatible_v G A x y <-> proves G [] [] (PEq A x y).
Proof.
 split.
 - intros (p & q & L & R & E);exists [],(PEq (hV schematic A) (value schematic p) (value schematic q)). split;[constructor|].
   split;[eapply I_eq;[split;[exact L|exact (left_type E)]|split;[exact R|exact (right_type E)]]|exact (symbolic E)].
 - intros (K & f & H & F & D);inversion H;subst.
   inversion F as [| | | | |? ? p ? q [L T] [R U]| | | | | | ];subst.
   exists p,q;split;[exact L|split;[exact R|]]. constructor;[exact T|exact U|
   exact (proj1 (lowered_ordinary _) _ _ L (basic_ordinary G))|exact (proj1 (lowered_ordinary _) _ _ R (basic_ordinary G))|exact D].
Qed.
Lemma reflex_v G A x : [] ∣ G ⊢FPLv x:A -> compatible_v G A x x.
Proof. intro T;destruct (basic_value _ _ _ T) as (p & L & H);exists p,p;split;[exact L|split;[exact L|]].
 apply reflexive_v;[exact H|exact (proj1 (lowered_ordinary _) _ _ L (basic_ordinary G))]. Qed.
Lemma reflex_c G B x : [] ∣ G ⊢FPLc x:B -> compatible_c G B x x.
Proof. intro T;destruct (basic_computation _ _ _ T) as (p & L & H);exists p,p;split;[exact L|split;[exact L|]].
 apply reflexive_c;[exact H|exact (proj2 (lowered_ordinary _) _ _ L (basic_ordinary G))]. Qed.

Ltac raw_args :=
 repeat match goal with
 | H : compatible_c _ _ _ _ |- _ => destruct H as (?p & ?q & ?L & ?R & ?E)
 | H : compatible_v _ _ _ _ |- _ => destruct H as (?p & ?q & ?L & ?R & ?E)
 end.
Ltac raw_lift :=
 raw_args;do 2 eexists;split;[econstructor;eassumption|split;[econstructor;eassumption|]].

Lemma pair G A D x y p q : compatible_v G A x y -> compatible_v G D p q -> compatible_v G (TProd A D) (VPair x p) (VPair y q).
Proof. intros;raw_lift;apply pair_congruence;assumption. Qed.
Lemma thunk G B m n : compatible_c G B m n -> compatible_v G (TU B) (VThunk m) (VThunk n).
Proof. intros;raw_lift;assumption. Qed.
Lemma force G B x y : compatible_v G (TU B) x y -> compatible_c G B (Force x) (Force y).
Proof. intros;raw_lift;apply force_congruence;assumption. Qed.
Lemma inj G A x y p q : compatible_v G (TCase A) x y -> compatible_v G A p q -> compatible_v G TOSum (VInj x p) (VInj y q).
Proof. intros;raw_lift;eapply pack_congruence;eassumption. Qed.
Lemma halt G x y : compatible_v G TBool x y -> compatible_c G TObs (Halt x) (Halt y).
Proof. intros;raw_lift;apply halt_congruence;assumption. Qed.
Lemma lam G A B x y : compatible_c (A::G) B x y -> compatible_c G (TArr A B) (Lam A x) (Lam A y).
Proof. intros;raw_lift;apply lam_congruence;assumption. Qed.
Lemma app G A B p q x y : compatible_c G (TArr A B) p q -> compatible_v G A x y ->
 compatible_c G B (App p x) (App q y).
Proof. intros;raw_lift;eapply app_congruence;eassumption. Qed.
Lemma tv G B p q : compatible_c (shiftV G) B p q -> compatible_c G (TAllV B) (TLamV p) (TLamV q).
Proof.
 intros;raw_args;do 2 eexists;split;[constructor;rewrite scope_env_V;eassumption|split;[constructor;rewrite scope_env_V;eassumption|]].
 apply lamv_congruence;rewrite backend_V;assumption.
Qed.
Lemma tc G B p q : compatible_c (shiftC G) B p q -> compatible_c G (TAllC B) (TLamC p) (TLamC q).
Proof.
 intros;raw_args;do 2 eexists;split;[constructor;rewrite scope_env_C;eassumption|split;[constructor;rewrite scope_env_C;eassumption|]].
 apply lamc_congruence;rewrite backend_C;assumption.
Qed.
Lemma av G B A p q : compatible_c G (TAllV B) p q -> compatible_c G (vinst B A) (TAppV p A) (TAppV q A).
Proof. intros;raw_lift;rewrite convert_vinst;apply instv_congruence;assumption. Qed.
Lemma ac G B C p q : compatible_c G (TAllC B) p q -> compatible_c G (cinst B C) (TAppC p C) (TAppC q C).
Proof. intros;raw_lift;rewrite convert_cinst;apply instc_congruence;assumption. Qed.
Lemma select G B x y m m' n n' : compatible_v G TBool x y -> compatible_c G B m m' -> compatible_c G B n n' ->
 compatible_c G B (RecB x m n) (RecB y m' n').
Proof. intros;raw_lift;apply select_congruence;assumption. Qed.
Lemma split_pair G A D B x y m n : compatible_v G (TProd A D) x y -> compatible_c (D::A::G) B m n ->
 compatible_c G B (RecProd x m) (RecProd y n).
Proof. intros;raw_lift;eapply split_congruence;eassumption. Qed.
Lemma fixpoint G B x y : compatible_c (TU B::G) B x y -> compatible_c G B (Fix B x) (Fix B y).
Proof. intros;raw_lift;apply fix_congruence;assumption. Qed.
Lemma new G A B r s : compatible_c (TCase A::G) B r s -> compatible_c G B (New A r) (New A s).
Proof. rewrite !computation_certificate;apply new_congruence. Qed.
Lemma match_sum G A B s t v w k k' n n' : compatible_v G (TCase A) s t -> compatible_v G TOSum v w ->
 compatible_c (A::G) B k k' -> compatible_c G B n n' ->
 compatible_c G B (RecOSum s v k n) (RecOSum t w k' n').
Proof.
 intros;raw_args;do 2 eexists;split;[apply (lc_case _ (convertV A) (convertC B));eassumption|
 split;[apply (lc_case _ (convertV A) (convertC B));eassumption|]].
 apply match_congruence with (X:=convertV A);try assumption. apply lam_congruence;assumption.
Qed.

Theorem context_closure G B m n : compatible_c G B m n ->
 (forall C K D, FPL ∣ G ⊢ B ⇝c C : K ⊢ D -> compatible_c K D (cplug C m) (cplug C n)) /\
 (forall C K A, FPL ∣ G ⊢ B ⇝v C : K ⊢ A -> compatible_v K A (vplug C m) (vplug C n)).
Proof.
 intro R;apply ctx_typed_ind;intros;cbn [cplug vplug];eauto 4 using
   reflex_v,reflex_c,force,lam,app,tv,av,tc,ac,select,split_pair,halt,fixpoint,new,match_sum,pair,thunk,inj.
 all: eapply match_sum with (A:=A);eauto using reflex_v,reflex_c.
Qed.
Theorem computation_context G B C K D m n : FPL ∣ G ⊢ B ⇝c C : K ⊢ D ->
 proves G [] [] (PEqC B m n) -> proves K [] [] (PEqC D (cplug C m) (cplug C n)).
Proof. rewrite <-!computation_certificate;intros Cty E;exact (proj1 (context_closure _ _ _ _ E) _ _ _ Cty). Qed.
Theorem value_context G B C K A m n : FPL ∣ G ⊢ B ⇝v C : K ⊢ A ->
 proves G [] [] (PEqC B m n) -> proves K [] [] (PEq A (vplug C m) (vplug C n)).
Proof. rewrite <-computation_certificate,<-value_certificate;intros Cty E;exact (proj2 (context_closure _ _ _ _ E) _ _ _ Cty). Qed.
Print Assumptions computation_context.
Print Assumptions value_context.
