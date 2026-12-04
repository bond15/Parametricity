(* Binary compatibility for programs with independent substitutions on the
   two sides. The three FPL primitives are arguments of the fundamental
   theorem. PL discharges them by inversion; a native implementation
   supplies its own rules for creating, filling and inspecting keys. *)
From Stdlib Require Import List Bool.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import Syntax Typing Safety FPLSubst.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality Recursion Substitution Programs EndpointLaws PredicateSpans AdmissiblePredicates RelativePredicates RelativeFixpoints DynamicPredicates LogicalTypes LogicalSubstitution.
Import ListNotations.

Lemma pure_context_shift a b Γ:Forall(fun A=>plV A=true) Γ->Forall(fun A=>plV A=true)(map(ren_vty a b)Γ).
Proof. induction 1;constructor;[rewrite(proj1 pl_ren);assumption|assumption]. Qed.
Lemma pure_types_of_PL:
 (forall Σ Γ v A,PL ∣ Σ ∣ Γ ⊢v v:A -> Forall(fun A=>plV A=true) Γ->plV A=true) /\
 (forall Σ Γ m B,PL ∣ Σ ∣ Γ ⊢c m:B -> Forall(fun A=>plV A=true) Γ->plC B=true).
Proof.
 apply typed_ind;intros;cbn in *;try discriminate;try reflexivity;try solve[auto|apply andb_true_iff;auto|apply IHctyped;auto using pure_context_shift].
 - eapply (proj1(Forall_forall _ _) H);eapply nth_error_In;eassumption.
 - exact(proj2(proj1(andb_true_iff _ _)(H H1))).
 - apply H,pure_context_shift;assumption.
 - apply(okC_subst PL);[apply(okS_instV PL),o|apply H,H0].
 - apply H,pure_context_shift;assumption.
 - apply(okC_subst PL);[apply(okS_instC PL),o|apply H,H0].
 - specialize(H H1);apply andb_true_iff in H as [X Y];apply H0;constructor;[exact Y|constructor;assumption].
Qed.
Lemma into_target L:
 (forall Σ Γ v A,L ∣ Σ ∣ Γ ⊢v v:A -> FPL ∣ Σ ∣ Γ ⊢v v:A) /\
 (forall Σ Γ m B,L ∣ Σ ∣ Γ ⊢c m:B -> FPL ∣ Σ ∣ Γ ⊢c m:B).
Proof. apply typed_ind;intros;econstructor;eauto;exact Logic.I. Qed.
Lemma typed_left {L} Γ m B:L ∣ [] ∣ Γ ⊢c m:B->forall (I J:Set) (e:env I) n (f:J->I) w α β γ,
 well_formed e->bindings e n f w Γ γ->C B e n J f w (fun j=>subst_cm(α j)(β j)(γ j)m).
Proof. intros T I J e n f w α β γ W G;exact(proj2(fundamental unit) _ _ _ _ (proj2(into_target L) _ _ _ _ T) eq_refl I J (constant tt) e n f w α β γ W G). Qed.
Lemma typed_value {L} Γ x A:L ∣ [] ∣ Γ ⊢v x:A->forall (I J:Set) (e:env I) n (f:J->I) w α β γ,
 well_formed e->bindings e n f w Γ γ->V A e n J f w (fun j=>subst_vl(α j)(β j)(γ j)x).
Proof. intros T I J e n f w α β γ W G;exact(proj1(fundamental unit) _ _ _ _ (proj1(into_target L) _ _ _ _ T) eq_refl I J (constant tt) e n f w α β γ W G). Qed.
Lemma predicate_expansion {I J:Set}(P Q:@family cm I)(D:predicate cm I) n (f:J->I) w x y x' y':
 computation P->computation Q->stable P Q D->P n J f w x'->Q n J f w y'->
 (forall i,same_tests(x i)(x' i))->(forall i,same_tests(y i)(y' i))->D n J f w x' y'->D n J f w x y.
Proof.
 intros [SP CP][SQ CQ] SD X Y L R H;eapply(pred_respects SD _ _ _ _ x' y');[exact X|exact Y| | |exact H].
 - apply(proj2(proj1(equal_iff _ _ _ _ _ _ SP)(equal_sym _ _ _ _ _ _ SP (tests_equal_right P _ _ _ x x' SP CP X L)))).
 - apply(proj2(proj1(equal_iff _ _ _ _ _ _ SQ)(equal_sym _ _ _ _ _ _ SQ (tests_equal_right Q _ _ _ y y' SQ CQ Y R)))).
Qed.
Lemma context_shifted L a b Γ:Forall(okV L) Γ->Forall(okV L)(map(ren_vty a b)Γ).
Proof. induction 1;constructor;[apply okV_ren|];assumption. Qed.
Lemma typed_classes L:
 (forall Σ Γ v A,L ∣ Σ ∣ Γ ⊢v v:A->Forall(okV L) Γ->okV L A) /\
 (forall Σ Γ m B,L ∣ Σ ∣ Γ ⊢c m:B->Forall(okV L) Γ->okC L B).
Proof. destruct L;[exact pure_types_of_PL|split;intros;exact Logic.I]. Qed.
Lemma product_classes L A B:okV L (TProd A B)->okV L A /\ okV L B.
Proof. destruct L;[apply andb_true_iff|auto]. Qed.
Fixpoint safe_value (allow:vty->Prop)(v:vl) :Prop :=match v with
 | VPair x y | VInj x y=>safe_value allow x /\ safe_value allow y | VThunk m=>safe_comp allow m | _=>True end
with safe_comp (allow:vty->Prop)(m:cm):Prop:=match m with
 | Force v | Halt v =>safe_value allow v | App m v=>safe_comp allow m /\ safe_value allow v
 | Lam _ m | TLamV m | TLamC m | TAppV m _ | TAppC m _ | Fix _ m=>safe_comp allow m
 | RecB v p q=>safe_value allow v /\ safe_comp allow p /\ safe_comp allow q
 | RecProd v p=>safe_value allow v /\ safe_comp allow p
 | RecOSum a v p q=>safe_value allow a /\ safe_value allow v /\ safe_comp allow p /\ safe_comp allow q
 | New A m=>allow A /\ safe_comp allow m | Err=>True end.
Scheme safe_v_ind := Induction for vl Sort Prop with safe_c_ind := Induction for cm Sort Prop.
Combined Scheme safe_terms_ind from safe_v_ind,safe_c_ind.
Lemma all_safe:(forall v,safe_value (fun _=>True) v) /\ (forall m,safe_comp(fun _=>True)m).
Proof. apply safe_terms_ind;cbn;tauto. Qed.
Section programs.
Variable packets:dynamic_predicates.
Variable language:lang.
Context (rv:relation_sort vl)(rc:relation_sort cm).
Local Abbreviation LV := (generalV packets rv rc).
Local Abbreviation LC := (generalC packets rv rc).
Context (permitted:forall I:Set,assignment I->Prop).
Context (is_valid:forall I e,permitted I e->valid e).
Context (is_projected:forall (I J:Set)(g:J->I) e,permitted I e->permitted J (project_assignment g e)).
Context (add_v:forall I e r s d,permitted I e->span r->span s->rv I r s d->permitted I (add_value r s d e)).
Context (add_c:forall I e r s d,permitted I e->computation r->computation s->rc I r s d->permitted I (add_comp r s d e)).
Context (v_stable:forall I r s d,rv I r s d->stable r s d)(c_stable:forall I r s d,rc I r s d->relative_relation r s d).
Context (v_along:forall (I J:Set)(f:J->I)p q d,rv I p q d->rv J (along f p)(along f q)(pred_along f d))
 (c_along:forall (I J:Set)(f:J->I)p q d,rc I p q d->rc J (along f p)(along f q)(pred_along f d)).
Context (type_v:forall A,okV language A->forall I e,permitted I e->rv I (V A(left_env e))(V A(right_env e))(LV A e))
 (type_c:forall B,okC language B->forall I e,permitted I e->rc I (C B(left_env e))(C B(right_env e))(LC B e)).

Definition program_substitutions {I J:Set}(e:assignment I) n (f:J->I) w Γ γ δ :=
 bindings(left_env e) n f w Γ γ /\ bindings(right_env e) n f w Γ δ /\
 forall x A,nth_error Γ x=Some A->LV A e n J f w (fun j=>γ j x)(fun j=>δ j x).
Lemma subst_cons {I J:Set}(e:assignment I) n (f:J->I) w Γ γ δ A x y :
 program_substitutions e n f w Γ γ δ ->V A(left_env e) n J f w x->V A(right_env e) n J f w y->LV A e n J f w x y->
 program_substitutions e n f w (A::Γ)(fun j=>scons (x j)(γ j))(fun j=>scons (y j)(δ j)).
Proof.
 intros [L [R D]] X Y T;split;[apply bindings_cons;assumption|];split;[apply bindings_cons;assumption|].
 intros [|i] B H;cbn in H;[injection H as <-;exact T|apply D,H].
Qed.
Lemma subst_future {I J K:Set}(e:assignment I) n (f:J->I) w Γ γ δ (g:K->J) k u:
 permitted I e->Forall(okV language) Γ->program_substitutions e n f w Γ γ δ->access n (pull n g w) k u->
 program_substitutions e k (compose f g) u Γ (compose γ g)(compose δ g).
Proof.
 intros G Pure [L [R D]] F;pose proof(is_valid _ _ G) as W.
 split;[eapply bindings_future;[apply W|exact L|exact F]|];split;[eapply bindings_future;[apply W|exact R|exact F]|].
 intros x A H;assert (PA:okV language A) by (apply(proj1(Forall_forall _ _) Pure);eapply nth_error_In;eassumption).
 exact(pred_future _ _ _ _ _ _ _ _ g k u (v_stable _ _ _ _ (type_v A PA _ e G)) (D x A H) F).
Qed.
Lemma subst_project {I J:Set}(e:assignment I) n (f:J->I) w Γ γ δ:program_substitutions e n f w Γ γ δ->
 program_substitutions (project_assignment f e) n identifier w Γ γ δ.
Proof.
 intros [L [R D]];split;[apply bindings_project,L|];split;[apply bindings_project,R|].
 intros i A H;apply(proj1(general_project packets rv rc) A _ _ _ _ _ (actual_projection e f)),D,H.
Qed.
Lemma subst_shift_v {I J:Set}(e:assignment I) n (f:J->I) w Γ γ δ r s V:program_substitutions e n f w Γ γ δ->
 program_substitutions (add_value r s V e) n f w (shiftV Γ) γ δ.
Proof.
 intros [L [R D]];split;[apply bindings_shiftV,L|];split;[apply bindings_shiftV,R|].
 intros x A H;unfold shiftV in H;rewrite nth_error_map in H;destruct(nth_error Γ x) as [B|] eqn:T;[injection H as <-|discriminate].
 apply(proj1(general_rename packets rv rc) _ _ _ _ _ _ (drop_value_assignment e r s V)),D,T.
Qed.
Lemma subst_shift_c {I J:Set}(e:assignment I) n (f:J->I) w Γ γ δ r s V:program_substitutions e n f w Γ γ δ->
 program_substitutions (add_comp r s V e) n f w (shiftC Γ) γ δ.
Proof.
 intros [L [R D]];split;[apply bindings_shiftC,L|];split;[apply bindings_shiftC,R|].
 intros x A H;unfold shiftC in H;rewrite nth_error_map in H;destruct(nth_error Γ x) as [B|] eqn:T;[injection H as <-|discriminate].
 apply(proj1(general_rename packets rv rc) _ _ _ _ _ _ (drop_comp_assignment e r s V)),D,T.
Qed.
Definition binary_v Γ (v:bool->vl) A :=forall (I J:Set)(e:assignment I) n (f:J->I) w α β γ α' β' δ,
 permitted I e->program_substitutions e n f w Γ γ δ->LV A e n J f w
 (fun j=>subst_vl(α j)(β j)(γ j)(v false))(fun j=>subst_vl(α' j)(β' j)(δ j)(v true)).
Definition binary_c Γ (m:bool->cm) B :=forall (I J:Set)(e:assignment I) n (f:J->I) w α β γ α' β' δ,
 permitted I e->program_substitutions e n f w Γ γ δ->LC B e n J f w
 (fun j=>subst_cm(α j)(β j)(γ j)(m false))(fun j=>subst_cm(α' j)(β' j)(δ j)(m true)).
Lemma both_v Γ v A:(forall z,language ∣ [] ∣ Γ ⊢v v z:A)->binary_v Γ v A->forall (I J:Set)(e:assignment I) n (f:J->I) w α β γ α' β' δ,
 permitted I e->program_substitutions e n f w Γ γ δ->
 let x:=fun j=>subst_vl(α j)(β j)(γ j)(v false) in let y:=fun j=>subst_vl(α' j)(β' j)(δ j)(v true) in
 V A(left_env e) n J f w x /\ V A(right_env e) n J f w y /\ LV A e n J f w x y.
Proof.
 intros T R I J e n f w α β γ α' β' δ W G;pose proof(is_valid I e W) as E.
 split;[apply(typed_value _ _ _ (T false));[apply E|apply G]|];split;[apply(typed_value _ _ _ (T true));[apply E|apply G]|apply R;assumption].
Qed.
Lemma both_c Γ m B:(forall z,language ∣ [] ∣ Γ ⊢c m z:B)->binary_c Γ m B->forall (I J:Set)(e:assignment I) n (f:J->I) w α β γ α' β' δ,
 permitted I e->program_substitutions e n f w Γ γ δ->
 let x:=fun j=>subst_cm(α j)(β j)(γ j)(m false) in let y:=fun j=>subst_cm(α' j)(β' j)(δ j)(m true) in
 C B(left_env e) n J f w x /\ C B(right_env e) n J f w y /\ LC B e n J f w x y.
Proof.
 intros T R I J e n f w α β γ α' β' δ W G;pose proof(is_valid I e W) as E.
 split;[apply(typed_left _ _ _ (T false));[apply E|apply G]|];split;[apply(typed_left _ _ _ (T true));[apply E|apply G]|apply R;assumption].
Qed.
Lemma expand B {I J:Set}(e:assignment I) n (f:J->I) w x y x' y':
 okC language B->permitted I e->C B(left_env e) n J f w x'->C B(right_env e) n J f w y'->
 (forall i,same_tests(x i)(x' i))->(forall i,same_tests(y i)(y' i))->LC B e n J f w x' y'->LC B e n J f w x y.
Proof.
 intros Pure W;eapply predicate_expansion;[apply typed_comp,(is_valid _ _ W)|apply typed_comp,(is_valid _ _ W)|apply(c_stable _ _ _ _ (type_c B Pure I e W))].
Qed.
Lemma force_related Γ v B:(forall z,language ∣ [] ∣ Γ ⊢v v z:TU B)->okC language B->binary_v Γ v (TU B)->binary_c Γ (fun z=>Force(v z)) B.
Proof.
 intros Tv Pure V I J e n f w α β γ α' β' δ W G.
 set (x:=fun j=>subst_vl(α j)(β j)(γ j)(v false));set(y:=fun j=>subst_vl(α' j)(β' j)(δ j)(v true)).
 destruct(both_v _ _ _ Tv V I J e n f w α β γ α' β' δ W G) as [L [R D]].
 pose proof(proj1(thunk_parts _ _ (proj1(proj2(proj2 type_spans B _ _ (proj1(is_valid _ _ W))))) n J f w x) L) as [Lx X].
 pose proof(proj1(thunk_parts _ _ (proj1(proj2(proj2 type_spans B _ _ (proj1(proj2(is_valid _ _ W)))))) n J f w y) R) as [Ly Y].
 eapply(expand B e n f w);[exact Pure|exact W|exact X|exact Y| | |exact D];intro i;apply beta_tests;
 [intro h;change(step h (Force(x i)) h (body(x i)));rewrite (Lx i) at 1;constructor|reflexivity|
  intro h;change(step h (Force(y i)) h (body(y i)));rewrite (Ly i) at 1;constructor|reflexivity].
Qed.
Lemma lambda_related Γ A B m:Forall(okV language) Γ ->(forall z,language ∣ [] ∣ A::Γ ⊢c m z:B) ->okC language B->
 binary_c (A::Γ) m B->binary_c Γ (fun z=>Lam A(m z)) (TArr A B).
Proof.
 intros PureG T Pure Body I J e n f w α β γ α' β' δ W Sub K g k u F x y X Y V.
 set (γ':=fun i=>scons (x i)(γ(g i)));set(δ':=fun i=>scons(y i)(δ(g i))).
 assert(G:program_substitutions e k (compose f g) u (A::Γ) γ' δ') by (apply subst_cons;[apply(subst_future e n f w Γ γ δ g k u W PureG Sub F)|exact X|exact Y|exact V]).
 destruct(both_c _ _ _ T Body I K e k (compose f g) u (compose α g)(compose β g)γ'(compose α' g)(compose β' g)δ' W G) as [L [R H]].
 eapply(expand B e k (compose f g) u);[exact Pure|exact W|exact L|exact R| | |exact H];intro i;apply beta_tests;
 [intro h;unfold γ',compose;cbn [subst_cm];rewrite <-sub_vl1;constructor|reflexivity|
  intro h;unfold δ',compose;cbn [subst_cm];rewrite <-sub_vl1;constructor|reflexivity].
Qed.
Lemma apply_related Γ A B m v:(forall z,language ∣ [] ∣ Γ ⊢v v z:A)->binary_c Γ m (TArr A B)->binary_v Γ v A->binary_c Γ (fun z=>App(m z)(v z)) B.
Proof.
 intros Tv M V I J e n f w α β γ α' β' δ W Sub;destruct(both_v _ _ _ Tv V I J e n f w α β γ α' β' δ W Sub) as [X [Y D]].
 eapply(M I J e n f w α β γ α' β' δ W Sub J identifier n w);[rewrite pull_identity;constructor|exact X|exact Y|exact D].
Qed.
Lemma abstract_value Γ m B:Forall(okV language) Γ->(forall z,language ∣ [] ∣ shiftV Γ ⊢c m z:B)->okC language B ->
 binary_c (shiftV Γ) m B->binary_c Γ (fun z=>TLamV(m z))(TAllV B).
Proof.
 intros PureG T Pure Body I J e n f w α β γ α' β' δ W Sub K g k u F a b r s D Sr Ss SD.
 set(e':=add_value r s D (project_assignment (compose f g) e)).
 assert(W':permitted K e') by (apply add_v;[apply is_projected,W|exact Sr|exact Ss|exact SD]).
 assert(G:program_substitutions e' k identifier u (shiftV Γ) (compose γ g)(compose δ g)) by
  (apply subst_shift_v,subst_project;exact(subst_future e n f w Γ γ δ g k u W PureG Sub F)).
 destruct(both_c _ _ _ T Body _ _ e' k identifier u (fun i=>scons(a i)(α(g i)))(compose β g)(compose γ g)
   (fun i=>scons(b i)(α'(g i)))(compose β' g)(compose δ g) W' G) as [L [R H]].
 eapply(expand B e' k identifier u);[exact Pure|exact W'|exact L|exact R| | |exact H];intros i;apply beta_tests;
  [intro h;unfold compose;cbn [subst_cm perform];rewrite <-sub_tyV;constructor|reflexivity|
   intro h;unfold compose;cbn [subst_cm perform];rewrite <-sub_tyV;constructor|reflexivity].
Qed.
Lemma abstract_comp Γ m B:Forall(okV language) Γ->(forall z,language ∣ [] ∣ shiftC Γ ⊢c m z:B)->okC language B ->
 binary_c (shiftC Γ) m B->binary_c Γ (fun z=>TLamC(m z))(TAllC B).
Proof.
 intros PureG T Pure Body I J e n f w α β γ α' β' δ W Sub K g k u F a b r s D Sr Ss SD.
 set(e':=add_comp r s D (project_assignment (compose f g) e)).
 assert(W':permitted K e') by (apply add_c;[apply is_projected,W|exact Sr|exact Ss|exact SD]).
 assert(G:program_substitutions e' k identifier u (shiftC Γ) (compose γ g)(compose δ g)) by
  (apply subst_shift_c,subst_project;exact(subst_future e n f w Γ γ δ g k u W PureG Sub F)).
 destruct(both_c _ _ _ T Body _ _ e' k identifier u (compose α g)(fun i=>scons(a i)(β(g i)))(compose γ g)
   (compose α' g)(fun i=>scons(b i)(β'(g i)))(compose δ g) W' G) as [L [R H]].
 eapply(expand B e' k identifier u);[exact Pure|exact W'|exact L|exact R| | |exact H];intros i;apply beta_tests;
  [intro h;unfold compose;cbn [subst_cm perform];rewrite <-sub_tyC;constructor|reflexivity|
   intro h;unfold compose;cbn [subst_cm perform];rewrite <-sub_tyC;constructor|reflexivity].
Qed.
Lemma instantiate_value Γ m B A:okV language A->binary_c Γ m (TAllV B)->binary_c Γ (fun z=>TAppV(m z) A)(vinst B A).
Proof.
 intros Pure M I J e n f w α β γ α' β' δ W G;pose proof(is_valid _ _ W) as E.
 set(p:=V A (left_env e));set(q:=V A(right_env e));set(d:=LV A e).
 assert(SP:span(along f p)) by (apply span_along,(proj1 type_spans),E).
 assert(SQ:span(along f q)) by (apply span_along,(proj1 type_spans),E).
 assert(SD:rv J (along f p)(along f q)(pred_along f d)) by (apply v_along,type_v;assumption).
 assert(T:assignment_tracks f (add_value(along f p)(along f q)(pred_along f d)(project_assignment f e))(add_value p q d e)).
 { split;[apply projects_V|];split;[apply projects_V|];split;[intros [|i]|intro i];intros k K l v x y;reflexivity. }
 apply(general_value_instance packets rv rc B A I e);apply(proj1(proj2(general_project packets rv rc) B I J f _ _ T n J identifier w _ _)).
 apply(M I J e n f w α β γ α' β' δ W G J identifier n w);[rewrite pull_identity;constructor|exact SP|exact SQ|exact SD].
Qed.
Lemma instantiate_comp Γ m B A:okC language A->binary_c Γ m (TAllC B)->binary_c Γ (fun z=>TAppC(m z) A)(cinst B A).
Proof.
 intros Pure M I J e n f w α β γ α' β' δ W G;pose proof(is_valid _ _ W) as E.
 set(p:=C A(left_env e));set(q:=C A(right_env e));set(d:=LC A e).
 assert(SP:computation(along f p)) by (apply computation_along,typed_comp,E).
 assert(SQ:computation(along f q)) by (apply computation_along,typed_comp,E).
 assert(SD:rc J (along f p)(along f q)(pred_along f d)) by (apply c_along,type_c;assumption).
 assert(T:assignment_tracks f (add_comp(along f p)(along f q)(pred_along f d)(project_assignment f e))(add_comp p q d e)).
 { split;[apply projects_C|];split;[apply projects_C|];split;[intro i|intros [|i]];intros k K l v x y;reflexivity. }
 apply(general_comp_instance packets rv rc B A I e);apply(proj1(proj2(general_project packets rv rc) B I J f _ _ T n J identifier w _ _)).
 apply(M I J e n f w α β γ α' β' δ W G J identifier n w);[rewrite pull_identity;constructor|exact SP|exact SQ|exact SD].
Qed.
Lemma common_boolean {I J:Set}(e:assignment I) n (f:J->I) w x y:LV TBool e n J f w x y ->
 exists b,forall j,x j=(if b:bool then VTru else VFls) /\ y j=(if b then VTru else VFls).
Proof. intros [b E];exists b;intro j;split;[exact(E(false,j))|exact(E(true,j))]. Qed.
Lemma boolean_case Γ v m p B:okC language B->(forall z,language ∣ [] ∣ Γ ⊢c m z:B)->(forall z,language ∣ [] ∣ Γ ⊢c p z:B)->
 binary_v Γ v TBool->binary_c Γ m B->binary_c Γ p B->binary_c Γ(fun z=>RecB(v z)(m z)(p z)) B.
Proof.
 intros Pure Tm Tp V M P I J e n f w α β γ α' β' δ W G.
 destruct(common_boolean e n f w _ _ (V _ _ e n f w α β γ α' β' δ W G)) as [b Eq].
 destruct b.
 - destruct(both_c _ _ _ Tm M _ _ e n f w α β γ α' β' δ W G) as [X [Y H]].
   eapply(expand B e n f w);[exact Pure|exact W|exact X|exact Y| | |exact H];intro i;apply beta_tests;
    [intro l;cbn [subst_cm];rewrite(proj1(Eq i));constructor|reflexivity|intro l;cbn [subst_cm];rewrite(proj2(Eq i));constructor|reflexivity].
 - destruct(both_c _ _ _ Tp P _ _ e n f w α β γ α' β' δ W G) as [X [Y H]].
   eapply(expand B e n f w);[exact Pure|exact W|exact X|exact Y| | |exact H];intro i;apply beta_tests;
    [intro l;cbn [subst_cm];rewrite(proj1(Eq i));constructor|reflexivity|intro l;cbn [subst_cm];rewrite(proj2(Eq i));constructor|reflexivity].
Qed.
Lemma product_case Γ v m A B C':okC language C'->(forall z,language ∣ [] ∣ Γ ⊢v v z:TProd A B) ->(forall z,language ∣ [] ∣ B::A::Γ ⊢c m z:C') ->
 binary_v Γ v (TProd A B)->binary_c (B::A::Γ) m C'->binary_c Γ (fun z=>RecProd(v z)(m z)) C'.
Proof.
 intros Pure Tv Tm V M I J e n f w α β γ α' β' δ W G;pose proof(is_valid _ _ W) as E.
 set(x:=fun j=>subst_vl(α j)(β j)(γ j)(v false));set(y:=fun j=>subst_vl(α' j)(β' j)(δ j)(v true)).
 destruct(both_v _ _ _ Tv V _ _ e n f w α β γ α' β' δ W G) as [L [R [DL DR]]].
 assert(Pt:forall A e,well_formed e->pointwise(Orthogonality.V A e)) by (intros A0 e0 WE;apply(proj1 type_spans A0 I e0 WE)).
 destruct(proj1(product_parts I _ _ (Pt A _ (proj1 E))(Pt B _ (proj1 E)) n J f w x) L) as [FormL [Xa Xb]].
 destruct(proj1(product_parts I _ _ (Pt A _ (proj1(proj2 E)))(Pt B _ (proj1(proj2 E))) n J f w y) R) as [FormR [Ya Yb]].
 set (γ':=fun i=>scons(right_field(x i))(scons(left_field(x i))(γ i)));set(δ':=fun i=>scons(right_field(y i))(scons(left_field(y i))(δ i))).
 assert(G':program_substitutions e n f w (B::A::Γ) γ' δ') by (apply subst_cons;[apply subst_cons;assumption|exact Xb|exact Yb|exact DR]).
 destruct(both_c _ _ _ Tm M _ _ e n f w α β γ' α' β' δ' W G') as [U [T H]].
 eapply(expand C' e n f w);[exact Pure|exact W|exact U|exact T| | |exact H];intro i;apply beta_tests;
 [intro l;unfold γ';cbn [subst_cm];fold (x i);rewrite(FormL i) at 1;rewrite <-sub_vl2;constructor|reflexivity|
  intro l;unfold δ';cbn [subst_cm];fold (y i);rewrite(FormR i) at 1;rewrite <-sub_vl2;constructor|reflexivity].
Qed.
Lemma halt_related Γ v:binary_v Γ v TBool ->binary_c Γ (fun z=>Halt(v z)) TObs.
Proof.
 intros V I J e n f w α β γ α' β' δ W G;destruct(common_boolean e n f w _ _ (V _ _ e n f w α β γ α' β' δ W G)) as [b Eq].
 intros K g k u F i j;set (t:=if b then VTru else VFls).
 assert (Hs:forall z,choose (fun j=>subst_cm(α j)(β j)(γ j)(Halt(v false)))(fun j=>subst_cm(α' j)(β' j)(δ j)(Halt(v true))) z=Halt t).
 { intros [[] l];cbn [choose subst_cm fst snd];[rewrite(proj2(Eq l))|rewrite(proj1(Eq l))];reflexivity. }
 unfold compose;rewrite !Hs;apply halt_agrees.
Qed.
Lemma fixpoint_related Γ B m:okC language B->(forall z,language ∣ [] ∣ TU B::Γ ⊢c m z:B)->binary_c (TU B::Γ) m B->binary_c Γ (fun z=>Fix B(m z)) B.
Proof.
 intros Pure Tm M I J e n f w α β γ α' β' δ W G;pose proof(is_valid _ _ W) as E;cbn [subst_cm].
 apply(relative_fixpoints (C B(left_env e))(C B(right_env e))(LC B e));[apply typed_comp,E|apply typed_comp,E|apply(c_stable _ _ _ _ (type_c B Pure _ e W))| | |].
 - intros x X;eapply(proj1(proj2(proj2 type_spans B _ _ (proj1 E))));[|eapply(typed_left _ _ _ (Tm false) I J (left_env e) n f w α β (fun i=>scons(VThunk(x i))(γ i)) (proj1 E));apply bindings_cons;[exists x;auto|apply G]].
   intro i;symmetry;apply sub_vl1.
 - intros y Y;eapply(proj1(proj2(proj2 type_spans B _ _ (proj1(proj2 E)))));[|eapply(typed_left _ _ _ (Tm true) I J (right_env e) n f w α' β' (fun i=>scons(VThunk(y i))(δ i)) (proj1(proj2 E)));apply bindings_cons;[exists y;auto|apply G]].
   intro i;symmetry;apply sub_vl1.
 - intros x y X Y H;set (γ':=fun i=>scons(VThunk(x i))(γ i));set(δ':=fun i=>scons(VThunk(y i))(δ i)).
   assert(G':program_substitutions e n f w (TU B::Γ) γ' δ') by (apply subst_cons;[exact G|exists x;auto|exists y;auto|exact H]).
   destruct(both_c _ _ _ Tm M _ _ e n f w α β γ' α' β' δ' W G') as [L [R D]].
   eapply(expand B e n f w);[exact Pure|exact W|exact L|exact R| | |exact D];intro i;rewrite sub_vl1;intros k h s S;apply compare_refl.
Qed.
Definition relational_v Γ v A:=binary_v Γ (constant v) A.
Definition relational_c Γ m B:=binary_c Γ (constant m) B.
Variable (allow:vty->Prop).
Hypothesis injection_rule:language=FPL->forall Γ a v A,language ∣ [] ∣ Γ ⊢v a:TCase A->language ∣ [] ∣ Γ ⊢v v:A->
 relational_v Γ a (TCase A)->relational_v Γ v A->relational_v Γ (VInj a v) TOSum.
Hypothesis fresh_rule:language=FPL->forall Γ A m B,allow A->language ∣ [] ∣ TCase A::Γ ⊢c m:B->
 relational_c (TCase A::Γ) m B->relational_c Γ (New A m) B.
Hypothesis inspect_rule:language=FPL->forall Γ a v m p A B,language ∣ [] ∣ Γ ⊢v a:TCase A->language ∣ [] ∣ Γ ⊢v v:TOSum->
 language ∣ [] ∣ A::Γ ⊢c m:B->language ∣ [] ∣ Γ ⊢c p:B->relational_v Γ a (TCase A)->relational_v Γ v TOSum->
 relational_c (A::Γ) m B->relational_c Γ p B->relational_c Γ (RecOSum a v m p) B.
Theorem fundamental_with_effects:
 (forall Σ Γ v A,language ∣ Σ ∣ Γ ⊢v v:A->Σ=[]->Forall(okV language) Γ->safe_value allow v->relational_v Γ v A) /\
 (forall Σ Γ m B,language ∣ Σ ∣ Γ ⊢c m:B->Σ=[]->Forall(okV language) Γ->safe_comp allow m->relational_c Γ m B).
Proof.
 apply typed_ind.
 - intros Σ Γ i A H _ Pure _ I J e n f w α β γ α' β' δ W Sub;apply(proj2(proj2 Sub) i A H).
 - intros Σ Γ _ Pure _ I J e n f w α β γ α' β' δ W Sub;exists true;intros [[] j];reflexivity.
 - intros Σ Γ _ Pure _ I J e n f w α β γ α' β' δ W Sub;exists false;intros [[] j];reflexivity.
 - intros Σ Γ x y A B Tx X Ty Y F Pure Safe I J e n f w α β γ α' β' δ W Sub;split;[apply(X F Pure (proj1 Safe))|apply(Y F Pure (proj2 Safe))];assumption.
 - intros Σ Γ m B T M F Pure Safe I J e n f w α β γ α' β' δ W Sub;apply(M F Pure Safe);assumption.
 - intros Σ Γ a v A E T H T' V -> Pure [Sa Sv];eapply(injection_rule E);[exact T|exact T'|apply H;auto|apply V;auto].
 - intros Σ Γ i A E Bad ->;destruct i;discriminate.
 - intros Σ Γ v B T V -> Pure Safe;apply (force_related _ (constant v) _);[exact (fun _=>T)|apply(proj1 (typed_classes language) _ _ _ _ T Pure)|apply V;auto].
 - intros Σ Γ A m B PA T M -> Pure Safe;assert(Pure':Forall(okV language)(A::Γ)) by (constructor;assumption).
   apply (lambda_related _ _ _ (constant m));[exact Pure|exact (fun _=>T)|apply(proj2 (typed_classes language) _ _ _ _ T Pure')|apply M;auto].
 - intros Σ Γ m v A B Tm M Tv V -> Pure [Sm Sv];eapply (apply_related _ _ _ (constant m)(constant v));[exact (fun _=>Tv)|apply M;auto|apply V;auto].
 - intros Σ Γ m B T M -> Pure Safe;assert(Pure':Forall(okV language)(shiftV Γ)) by (apply context_shifted,Pure).
   apply (abstract_value _ (constant m) _);[exact Pure|exact (fun _=>T)|apply(proj2 (typed_classes language) _ _ _ _ T Pure')|apply M;auto].
 - intros Σ Γ m B A PA T M -> Pure Safe;apply (instantiate_value _ (constant m) _ _);[exact PA|apply M;auto].
 - intros Σ Γ m B T M -> Pure Safe;assert(Pure':Forall(okV language)(shiftC Γ)) by (apply context_shifted,Pure).
   apply (abstract_comp _ (constant m) _);[exact Pure|exact (fun _=>T)|apply(proj2 (typed_classes language) _ _ _ _ T Pure')|apply M;auto].
 - intros Σ Γ m B A PA T M -> Pure Safe;apply (instantiate_comp _ (constant m) _ _);[exact PA|apply M;auto].
 - intros Σ Γ v m p B Tv V Tm M Tp P -> Pure [Sv [Sm Sp]];apply (boolean_case _ (constant v)(constant m)(constant p) _);[apply(proj2 (typed_classes language) _ _ _ _ Tm Pure)|exact (fun _=>Tm)|exact (fun _=>Tp)|apply V;auto|apply M;auto|apply P;auto].
 - intros Σ Γ v m A A' B Tv V Tm M -> Pure [Sv Sm];pose proof(proj1 (typed_classes language) _ _ _ _ Tv Pure) as Pair;apply product_classes in Pair as [PA PA'].
   assert(Pure':Forall(okV language)(A'::A::Γ)) by (constructor;[exact PA'|constructor;assumption]).
   eapply (product_case _ (constant v)(constant m) _ _ _);[apply(proj2 (typed_classes language) _ _ _ _ Tm Pure')|exact (fun _=>Tv)|exact (fun _=>Tm)|apply V;auto|apply M;auto].
 - intros Σ Γ v Tv V -> Pure Safe;apply (halt_related _ (constant v)),V;auto.
 - intros Σ Γ B PB -> Pure _ I J e n f w α β γ α' β' δ W G;apply(relative_errors (C B(left_env e))(C B(right_env e))(LC B e));[apply typed_comp,(is_valid _ _ W)|apply typed_comp,(is_valid _ _ W)|apply(c_stable _ _ _ _ (type_c B PB _ e W))].
 - intros Σ Γ B m PB T M -> Pure Safe;apply (fixpoint_related _ _ (constant m));[exact PB|exact (fun _=>T)|apply M;[reflexivity|constructor;assumption|exact Safe]].
 - intros Σ Γ A m B E T M -> Pure [Can Sm];subst language;apply(fresh_rule eq_refl Γ A m B Can T);apply M;[reflexivity|constructor;[exact Logic.I|exact Pure]|exact Sm].
 - intros Σ Γ a v m p A B E Ta Arel Tv V Tm M Tp P -> Pure [Sa [Sv [Sm Sp]]];subst language.
   eapply(inspect_rule eq_refl);[exact Ta|exact Tv|exact Tm|exact Tp|apply Arel;auto|apply V;auto|apply M;[reflexivity|constructor;[exact Logic.I|exact Pure]|exact Sm]|apply P;auto].
Qed.
End programs.
Definition substitutions :=program_substitutions no_dynamic.
Arguments substitutions _ _ {I J} e n f w Γ γ δ.
Section source_programs.
Context (rv:relation_sort vl)(rc:relation_sort cm)(permitted:forall I:Set,assignment I->Prop)
 (is_valid:forall I e,permitted I e->valid e)
 (is_projected:forall (I J:Set)(g:J->I) e,permitted I e->permitted J (project_assignment g e))
 (add_v:forall I e r s d,permitted I e->span r->span s->rv I r s d->permitted I (add_value r s d e))
 (add_c:forall I e r s d,permitted I e->computation r->computation s->rc I r s d->permitted I (add_comp r s d e))
 (v_stable:forall I r s d,rv I r s d->stable r s d)(c_stable:forall I r s d,rc I r s d->relative_relation r s d)
 (v_along:forall (I J:Set)(f:J->I)p q d,rv I p q d->rv J (along f p)(along f q)(pred_along f d))
 (c_along:forall (I J:Set)(f:J->I)p q d,rc I p q d->rc J (along f p)(along f q)(pred_along f d))
 (type_v:forall A,plV A=true->forall I e,permitted I e->rv I (V A(left_env e))(V A(right_env e))(interpretV rv rc A e))
 (type_c:forall B,plC B=true->forall I e,permitted I e->rc I (C B(left_env e))(C B(right_env e))(interpretC rv rc B e)).
Theorem relational_fundamental:
 (forall Σ Γ v A,PL ∣ Σ ∣ Γ ⊢v v:A->Σ=[]->Forall(fun t=>plV t=true) Γ->relational_v no_dynamic rv rc permitted Γ v A) /\
 (forall Σ Γ m B,PL ∣ Σ ∣ Γ ⊢c m:B->Σ=[]->Forall(fun t=>plV t=true) Γ->relational_c no_dynamic rv rc permitted Γ m B).
Proof.
 pose proof(fundamental_with_effects no_dynamic PL rv rc permitted is_valid is_projected add_v add_c v_stable c_stable v_along c_along type_v type_c
  (fun _=>True) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)) as [Vh Ch].
 split;intros Σ Γ x A T E Pure;[exact(Vh Σ Γ x A T E Pure (proj1 all_safe x))|exact(Ch Σ Γ x A T E Pure (proj2 all_safe x))].
Qed.
End source_programs.
Definition PL_fundamental := relational_fundamental value_relation comp_relation (@valid)
 (fun _ _ W=>W)(fun _ _ g e=>valid_project g e)(fun _ e r s D=>valid_value e r s D)(fun _ e r s D=>valid_comp e r s D)
 (fun _ _ _ _ S=>S)(fun _ _ _ _ S=>S)(fun _ _ g r s D=>stable_along g r s D)(fun _ _ g r s D=>relative_along g r s D)
 (proj1 logical_types)(proj2 logical_types).
Print Assumptions PL_fundamental.
