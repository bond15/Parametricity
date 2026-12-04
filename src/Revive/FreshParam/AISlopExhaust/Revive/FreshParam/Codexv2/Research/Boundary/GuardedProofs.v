(* Simultaneous proposition and hypothesis translation. Predicate
   applications are atoms; the transformation descends through implication
   and all four universal binders. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived Translate.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL LocalPrograms.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Reindex Marked TypedDisplay FreshFormulas.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Native Presentation.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import Values LogicalGraph ProductQuantification PointwiseQuantification.
Import ListNotations.

Fixpoint guards p := match p with
 | PImp x y => PImp (guards x) (guards y)
 | PAllV A q => positive_guard A (guards q)
 | PAllL t q => extensional_guard t (guards q)
 | PAllTV q => PAllTV (guards q)
 | PAllTC q => PAllTC (guards q)
 | _ => p end.
Fixpoint source_domains p : Prop := match p with
 | PImp x y => source_domains x /\ source_domains y
 | PAllV A q => plV A=true /\ source_domains q
 | PAllL t q => source_sort t /\ source_domains q
 | PAllTV q | PAllTC q =>source_domains q
 | _=>True end.

Definition assemble {e G D t p u k} (S:shown vequation G D t p u)
 (T:G ⨾ D ⊢ₗF u:t) (F:formula e G u k) (K:hG e G ⨾ map (hL e) D ⊢ₗ k:hL e t) : Native.expression e G D t.
Proof.
 refine (Build_expression _ _ _ _ _ p (Marked.Build_expression id e G D t u k T _ K) S).
 rewrite Presentation.leaves_identity;exact F.
Defined.
Ltac unmark p :=
 destruct p as [d [u k Nt Fm Ct] Sh];cbn in *;subst d;
 rewrite Presentation.leaves_identity in Fm;
 inversion Sh;subst;inversion Nt;subst;inversion Fm;subst;inversion Ct;subst.
Ltac subexpression a :=
 match goal with S:shown vequation ?G ?D ?t a ?u, F:formula ?e ?G ?u ?k |- _ =>
 let x:=constr:(@assemble e G D t a u k S ltac:(assumption) F ltac:(assumption)) in exists x end.
Lemma view_imp e G D (p:Native.assertion e G D) a b : display p=PImp a b ->
 exists x y:Native.assertion e G D, display x=a /\ display y=b /\
 code (interpretation p)=PImp (code (interpretation x)) (code (interpretation y)).
Proof. intro E;unmark p;subexpression a;subexpression b;repeat split;reflexivity. Qed.
Lemma view_val e G D (p:Native.assertion e G D) A a : display p=PAllV A a ->
 exists x:Native.assertion e (A::G) D, display x=a /\ code (interpretation p)=PAllV (hV e A) (code (interpretation x)).
Proof. intro E;unmark p;subexpression a;split;reflexivity. Qed.
Lemma view_log e G D (p:Native.assertion e G D) T a : display p=PAllL T a ->
 exists x:Native.assertion e G (T::D), display x=a /\ code (interpretation p)=PAllL (hL e T) (code (interpretation x)).
Proof. intro E;unmark p;subexpression a;split;reflexivity. Qed.
Lemma view_tv e G D (p:Native.assertion e G D) a : display p=PAllTV a ->
 exists x:Native.assertion (liftV e) (shiftV G) (shiftLV D),display x=a /\ code (interpretation p)=PAllTV (code (interpretation x)).
Proof. intro E;unmark p;rewrite <-hv_context,<-hv_logical in *;subexpression a;split;reflexivity. Qed.
Lemma view_tc e G D (p:Native.assertion e G D) a : display p=PAllTC a ->
 exists x:Native.assertion (liftC e) (shiftC G) (shiftLC D),display x=a /\ code (interpretation p)=PAllTC (code (interpretation x)).
Proof. intro E;unmark p;rewrite <-hc_context,<-hc_logical in *;subexpression a;split;reflexivity. Qed.

Lemma self_equiv G D p : equivalent G D p p.
Proof. intros H;split;apply D_ImpI,D_Hyp;left;reflexivity. Qed.
Lemma imp_map G D H a b u v :
 G ⨾ D ⨾ u::PImp a b::H ⊩ PImp u a ->
 G ⨾ D ⨾ u::PImp a b::H ⊩ PImp b v ->
 G ⨾ D ⨾ H ⊩ PImp (PImp a b) (PImp u v).
Proof.
 intros E F;apply D_ImpI,D_ImpI;eapply D_ImpE;[exact F|].
 eapply D_ImpE;[apply D_Hyp;right;left;reflexivity|].
 eapply D_ImpE;[exact E|apply D_Hyp;left;reflexivity].
Qed.
Lemma imp_equiv G D a b u v : equivalent G D a u -> equivalent G D b v -> equivalent G D (PImp a b) (PImp u v).
Proof. intros X Y H;split;apply imp_map;first [apply X|apply Y]. Qed.
Lemma log_equiv G D t p q : equivalent G (t::D) p q -> equivalent G D (PAllL t p) (PAllL t q).
Proof.
 intros F H;split;apply D_ImpI,D_AllLI.
 - eapply D_ImpE;[apply (proj1 (F _))|];eapply PredicateQuantification.open_pred_assumption;[apply D_Hyp;left;reflexivity|apply L_Var;reflexivity].
 - eapply D_ImpE;[apply (proj2 (F _))|];eapply PredicateQuantification.open_pred_assumption;[apply D_Hyp;left;reflexivity|apply L_Var;reflexivity].
Qed.
Lemma cancel_tv p : instP_vty (ren_ltm (up_ren shift) id id id p) (var_vty 0)=p.
Proof. unfold instP_vty;rewrite renSubst_ltm;apply idSubst_ltm;intros [|i];reflexivity. Qed.
Lemma cancel_tc p : instP_cty (ren_ltm id (up_ren shift) id id p) (var_cty 0)=p.
Proof. unfold instP_cty;rewrite renSubst_ltm;apply idSubst_ltm;intros [|i];reflexivity. Qed.
Lemma tv_assumption G D H p : G ⨾ D ⨾ H ⊩ lift_vty (PAllTV p) -> G ⨾ D ⨾ H ⊩ p.
Proof. intro P;rewrite <-(cancel_tv p);eapply D_AllTVE;[exact P|reflexivity]. Qed.
Lemma tc_assumption G D H p : G ⨾ D ⨾ H ⊩ lift_cty (PAllTC p) -> G ⨾ D ⨾ H ⊩ p.
Proof. intro P;rewrite <-(cancel_tc p);eapply D_AllTCE;[exact P|reflexivity]. Qed.
Lemma tv_equiv G D p q : equivalent (shiftV G) (shiftLV D) p q -> equivalent G D (PAllTV p) (PAllTV q).
Proof.
 intros F H;split;apply D_ImpI,D_AllTVI.
 - eapply D_ImpE;[apply (proj1 (F _))|];apply tv_assumption,D_Hyp;left;reflexivity.
 - eapply D_ImpE;[apply (proj2 (F _))|];apply tv_assumption,D_Hyp;left;reflexivity.
Qed.
Lemma tc_equiv G D p q : equivalent (shiftC G) (shiftLC D) p q -> equivalent G D (PAllTC p) (PAllTC q).
Proof.
 intros F H;split;apply D_ImpI,D_AllTCI.
 - eapply D_ImpE;[apply (proj1 (F _))|];apply tc_assumption,D_Hyp;left;reflexivity.
 - eapply D_ImpE;[apply (proj2 (F _))|];apply tc_assumption,D_Hyp;left;reflexivity.
Qed.
Definition expansion {e G D} (p q:Native.assertion e G D) :=
 display q=guards (display p) /\ equivalent (hG e G) (map (hL e) D) (code (interpretation p)) (code (interpretation q)).
Theorem expand_formula t : source_domains t -> forall e G D (P:plenv e) (p:Native.assertion e G D),display p=t ->
 exists q:Native.assertion e G D, expansion p q.
Proof.
 induction t;intros S e G D P p E;try solve [exists p;split;[rewrite E;reflexivity|apply self_equiv]].
 - destruct S as [S1 S2];destruct (view_imp _ _ _ p _ _ E) as (x & y & X & Y & C).
   destruct (IHt1 S1 _ _ _ P x X) as (a & A & A');destruct (IHt2 S2 _ _ _ P y Y) as (b & B & B').
   exists (TypedDisplay.implication a b);split;[change (PImp (display a) (display b)=guards (display p));now rewrite E,A,B,X,Y|].
   rewrite C;apply imp_equiv;assumption.
 - destruct S as [S U];destruct (view_val _ _ _ p _ _ E) as (x & X & C).
   destruct (IHt U _ _ _ P x X) as (y & Y & F);destruct (guard_positive _ S _ _ _ P y) as (q & Q & R).
   exists q;split;[now rewrite Q,Y,X,E|rewrite C;eapply compose_equiv;[apply forall_extends;exact F|exact R]].
 - destruct S as [S U];destruct (view_log _ _ _ p _ _ E) as (x & X & C).
   destruct (IHt U _ _ _ P x X) as (y & Y & F);destruct (pointwise_mark _ _ _ _ P y S) as (q & Q & R).
   exists q;split;[now rewrite Q,Y,X,E|rewrite C;eapply compose_equiv;[apply log_equiv;exact F|exact R]].
 - destruct (view_tv _ _ _ p _ E) as (x & X & C);destruct (IHt S _ _ _ (plenvV _ P) x X) as (q & Q & R).
   exists (TypedDisplay.allTV q);split;[change (PAllTV (display q)=guards (display p));now rewrite Q,X,E|].
   rewrite C;apply tv_equiv;rewrite <-hv_context,<-hv_logical;exact R.
 - destruct (view_tc _ _ _ p _ E) as (x & X & C);destruct (IHt S _ _ _ (plenvC _ P) x X) as (q & Q & R).
   exists (TypedDisplay.allTC q);split;[change (PAllTC (display q)=guards (display p));now rewrite Q,X,E|].
   rewrite C;apply tc_equiv;rewrite <-hc_context,<-hc_logical;exact R.
Qed.

Lemma derive_assumptions G D H K :
 (forall h,In h H -> G ⨾ D ⨾ K ⊩ h) -> forall p,G ⨾ D ⨾ H ⊩ p -> G ⨾ D ⨾ K ⊩ p.
Proof.
 induction H as [|h H IH];intros F p P.
 - eapply PLRules.weaken;[exact P|intros q []].
 - eapply D_ImpE;[apply IH;[intros q Q;apply F;right;exact Q|apply D_ImpI;exact P]|apply F;left;reflexivity].
Qed.
Lemma expand_member {e G D} H K : Forall2 (@expansion e G D) H K ->
 forall p,In p H -> exists q,In q K /\ expansion p q.
Proof.
 induction 1;intros p I;[inversion I|];destruct I as [<-|I].
 - eexists;split;[left;reflexivity|assumption].
 - destruct (IHForall2 p I) as [q [Q R]];exists q;split;[right;exact Q|exact R].
Qed.
Theorem transport {e G D} H K (p q:Native.assertion e G D) :
 Forall2 expansion H K -> expansion p q -> Native.sequent H p -> Native.sequent K q.
Proof.
 intros L [_ E] P;eapply D_ImpE;[apply (proj1 (E _))|].
 unfold Native.sequent,TypedDisplay.sequent,Marked.sequent,TypedDisplay.readings,Marked.readings in *.
 rewrite map_map in *;eapply derive_assumptions;[|exact P].
 intros h I;apply in_map_iff in I as [r [<- I]];destruct (expand_member _ _ L r I) as [s [J [_ F]]].
 eapply D_ImpE;[apply (proj2 (F _))|apply D_Hyp;apply in_map_iff;exists s;auto].
Qed.
Lemma expand_hypotheses {e G D} (P:plenv e) (H:list (Native.assertion e G D)) :
 Forall (fun h=>source_domains (display h)) H -> exists K,Forall2 expansion H K.
Proof.
 induction 1;[exists [];constructor|].
 destruct (expand_formula _ H _ _ _ P x eq_refl) as [q Q];destruct IHForall as [K R];exists (q::K);now constructor.
Qed.
Lemma source_sort_formed t : plL t=true -> source_sort t.
Proof.
 induction t;cbn;intros P;try exact I;apply Bool.andb_true_iff in P as [A B];auto.
Qed.
Lemma typed_domains G D p t : G ⨾ D ⊢ₗ p:t -> source_domains (fresh_formula p).
Proof. induction 1;cbn [fresh_formula map_values source_domains];auto using source_sort_formed. Qed.
Lemma origins_display G D H PG PD T :
 map display (Native.source_hypotheses G D H PG PD T)=map fresh_formula H.
Proof. induction H;[reflexivity|cbn;f_equal;apply IHlist]. Qed.
Lemma expanded_display {e G D} H K : Forall2 (@expansion e G D) H K ->
 map display K=map (fun h=>guards (display h)) H.
Proof. induction 1;[reflexivity|cbn;f_equal;[apply H|assumption]]. Qed.
Definition guarded_source (p:ltm) := guards (fresh_formula p).
Theorem translate G D H p (PG:Literal.pureG G) (PD:Forall (fun t=>plL t=true) D)
 (TH:Forall (fun h=>G ⨾ D ⊢ₗ h:LProp) H) (Tp:G ⨾ D ⊢ₗ p:LProp) :
 G ⨾ D ⨾ H ⊩ p ->
 exists (K:list (Native.assertion schematic G D)) (q:Native.assertion schematic G D),
 map display K=map guarded_source H /\ display q=guarded_source p /\ Native.sequent K q.
Proof.
 intro P;set (hs:=Native.source_hypotheses G D H PG PD TH).
 set (r:=Native.source_statement G D p LProp PG PD Tp eq_refl).
 assert (T:Forall (fun h=>source_domains (display h)) hs).
 { apply Forall_forall;intros h I;apply (in_map display) in I;unfold hs in I;rewrite origins_display,in_map_iff in I.
   destruct I as [s [E J]];rewrite <-E;eapply typed_domains;exact (proj1 (Forall_forall _ _) TH s J). }
 destruct (expand_hypotheses basic_pl hs T) as [K L].
 destruct (expand_formula _ (typed_domains _ _ _ _ Tp) _ _ _ basic_pl r eq_refl) as [q Q].
 exists K,q;split.
 - rewrite (expanded_display _ _ L),<-map_map;unfold hs;rewrite origins_display,map_map;reflexivity.
 - split;[exact (proj1 Q)|eapply transport;[exact L|exact Q|apply Native.translate;exact P]].
Qed.
Print Assumptions expand_formula.
Print Assumptions transport.
Print Assumptions translate.
