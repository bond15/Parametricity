(* Grounding ambient type variables extends finite-row transfer to open
   payload annotations. A computation hole may lie under a value or type
   binder, so grounding specializes its interface along the context path.
   The context substitution follows Codexv2/Research/Boundary/KernelSubstitution. *)
From Stdlib Require Import List.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import PLRules Derived CtxEquiv Erase.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean Require Import ObservationTests Inclusion.
From Revive.FreshParam.codexClean2.Target Require Import Observational.
From Revive.FreshParam.codexClean2.Interaction Require Import Model Protocol.
From Revive.FreshParam.codexClean2.Direct Require Import Dictionary Evaluation.
From Revive.FreshParam.codexClean2.Direct.Schemas Require Import Sites Codecs Compile Operational Rows Transfer.
From Revive.FreshParam.codexClean.Bridge Require WrapperSubst ContextPath.
Import ListNotations.
Import WrapperSubst (Close, tv, tc, val, value, comp).
Import ContextPath (cpath, vpath, term, valtype, comptype, lift_slot).

Definition sty r := subst_vty (tv r) (tc r).
Definition sct r := subst_cty (tv r) (tc r).
Definition lift_env b r := match b with
 | term=>Close (tv r) (tc r) (up_vl_vl (val r))
 | _=>lift_slot b r
 end.
Fixpoint lift_envs bs r := match bs with []=>r|b::bs=>lift_envs bs (lift_env b r) end.
Fixpoint context_c r C := match C with
 | CHole=>CHole | CForce V=>CForce (context_v r V)
 | CLam A C=>CLam (sty r A) (context_c (lift_env term r) C)
 | CAppL C v=>CAppL (context_c r C) (value r v) | CAppR m C=>CAppR (comp r m) (context_v r C)
 | CTLamV C=>CTLamV (context_c (lift_env valtype r) C) | CTAppV C A=>CTAppV (context_c r C) (sty r A)
 | CTLamC C=>CTLamC (context_c (lift_env comptype r) C) | CTAppC C B=>CTAppC (context_c r C) (sct r B)
 | CRecB0 C m n=>CRecB0 (context_v r C) (comp r m) (comp r n)
 | CRecB1 v C n=>CRecB1 (value r v) (context_c r C) (comp r n)
 | CRecB2 v m C=>CRecB2 (value r v) (comp r m) (context_c r C)
 | CRecProd0 C m=>CRecProd0 (context_v r C) (comp (lift_env term (lift_env term r)) m)
 | CRecProd1 v C=>CRecProd1 (value r v) (context_c (lift_env term (lift_env term r)) C)
 | CHalt C=>CHalt (context_v r C) | CFix B C=>CFix (sct r B) (context_c (lift_env term r) C)
 | CNew A C=>CNew (sty r A) (context_c (lift_env term r) C)
 | CRecOSum0 C v m n=>CRecOSum0 (context_v r C) (value r v) (comp (lift_env term r) m) (comp r n)
 | CRecOSum1 v C m n=>CRecOSum1 (value r v) (context_v r C) (comp (lift_env term r) m) (comp r n)
 | CRecOSum2 v w C n=>CRecOSum2 (value r v) (value r w) (context_c (lift_env term r) C) (comp r n)
 | CRecOSum3 v w m C=>CRecOSum3 (value r v) (value r w) (comp (lift_env term r) m) (context_c r C)
 end
with context_v r C := match C with
 | VCPairL C w=>VCPairL (context_v r C) (value r w)
 | VCPairR v C=>VCPairR (value r v) (context_v r C)
 | VCThunk C=>VCThunk (context_c r C)
 | VCInjL C w=>VCInjL (context_v r C) (value r w)
 | VCInjR v C=>VCInjR (value r v) (context_v r C)
 end.
Lemma subst_plug m :
 (forall C r, comp r (cplug C m) = cplug (context_c r C) (comp (lift_envs (cpath C) r) m)) /\
 (forall V r, value r (vplug V m) = vplug (context_v r V) (comp (lift_envs (vpath V) r) m)).
Proof.
 apply ctx_ind;intros;cbn [cplug vplug cpath vpath lift_envs context_c context_v].
 all: try reflexivity; match goal with
 | |- comp _ _ = _ => unfold comp at 1
 | |- value _ _ = _ => unfold value at 1 end;cbn [subst_cm subst_vl];rewrite ?subst_cm_upvl;f_equal;try reflexivity.
 all:match goal with H : forall _, _ |- _ = cplug (context_c ?z _) _ => exact (H z)
 | H : forall _, _ |- _ = vplug (context_v ?z _) _ => exact (H z) end.
Qed.


Definition only_types r := forall i,val r i=var_vl i.
Lemma only_lift b r : only_types r -> only_types (lift_env b r).
Proof. intros H i;destruct b;cbn;unfold up_vl_vl,up_vty_vl,up_cty_vl,funcomp;destruct i;cbn;rewrite ?H;reflexivity. Qed.
Lemma only_path p r : only_types r -> only_types(lift_envs p r).
Proof. revert r;induction p;[auto|intros;apply IHp,only_lift;assumption]. Qed.
Lemma pure_path p r : okS PL (tv r) (tc r) -> okS PL (tv(lift_envs p r)) (tc(lift_envs p r)).
Proof. revert r;induction p;[auto|intros;apply IHp;destruct a;cbn;auto using plS_upV,plS_upC]. Qed.
Lemma subst_vars L r G : only_types r -> subst_ok L (tv r)(tc r)(val r) [] G (map (sty r) G).
Proof. intros H i A entry;rewrite H;constructor;now rewrite nth_error_map,entry. Qed.
Lemma typeval L G x A r : vtyped L [] G x A -> okS L (tv r)(tc r) -> only_types r ->
 vtyped L [] (map(sty r)G) (value r x) (sty r A).
Proof. intros T S I;exact(proj1(typed_subst L) [] _ _ _ T _ _ _ _ S (subst_vars L r G I)). Qed.
Lemma typecomp L G x B r : ctyped L [] G x B -> okS L (tv r)(tc r) -> only_types r ->
 ctyped L [] (map(sty r)G) (comp r x) (sct r B).
Proof. intros T S I;exact(proj2(typed_subst L) [] _ _ _ T _ _ _ _ S (subst_vars L r G I)). Qed.
Lemma sub_apply_v r B A : sct r (vinst B A) = vinst (sct (lift_env valtype r) B) (sty r A).
Proof. apply subst_vinst. Qed.
Lemma sub_apply_c r B A : sct r (cinst B A) = cinst (sct (lift_env comptype r) B) (sct r A).
Proof. apply subst_cinst. Qed.
Lemma ctx_subst Γ B :
 (forall C Δ D, FPL ∣ Γ ⊢ B ⇝c C : Δ ⊢ D -> forall r, only_types r ->
   FPL ∣ map(sty (lift_envs(cpath C)r)) Γ ⊢ sct (lift_envs (cpath C) r) B ⇝c context_c r C : map (sty r) Δ ⊢ sct r D) /\
 (forall C Δ A, FPL ∣ Γ ⊢ B ⇝v C : Δ ⊢ A -> forall r, only_types r ->
   FPL ∣ map(sty (lift_envs(vpath C)r)) Γ ⊢ sct (lift_envs (vpath C) r) B ⇝v context_v r C : map (sty r) Δ ⊢ sty r A).
Proof.
 apply ctx_typed_ind; intros; cbn [context_c context_v cpath vpath lift_envs];rewrite ?sub_apply_v,?sub_apply_c.
 all:try match goal with IH:forall r,only_types r -> _, W:only_types ?r |- context[map (sty (lift_envs _ ?z)) _] =>
 specialize (IH z ltac:(repeat first [exact W|apply only_lift])) end.
 all:repeat match goal with
 | H : vtyped FPL [] ?G ?v ?A |- context[value ?r ?v] => let Ht:=fresh in pose proof (typeval _ _ _ _ r H I ltac:(repeat first[assumption|apply only_lift])) as Ht;clear H
 | H : ctyped FPL [] ?G ?m ?B |- context[comp ?r ?m] => let Ht:=fresh in pose proof (typecomp _ _ _ _ r H I ltac:(repeat first[assumption|apply only_lift])) as Ht;clear H end.
 all:try solve [econstructor;first [eassumption|exact I|reflexivity]].
 all:try solve [constructor;unfold sty in *;cbn [lift_env lift_slot tv tc] in *;rewrite <- ?map_subst_shiftV, <- ?map_subst_shiftC;assumption].
Qed.
(* Ordinary type substitution reindexes the proof of the source equation.
   The underlying erased realizers remain the same. *)
Import PL NativeClients.
Lemma raw_type_substitution Γ a b x y B : rawC Γ x y B ->
 rawC (map (subst_vty a b) Γ) x y (subst_cty a b B).
Proof.
 intros R ρ γ δ W HG. apply (proj2 sem_subst B a b ρ),R.
 - split;intro i;[apply tRV_sat|split;[apply tRC_sat|apply tRC_closed]];assumption.
 - intros i A E. assert (X:nth_error (map (subst_vty a b) Γ) i=Some (subst_vty a b A)) by (rewrite nth_error_map,E;reflexivity).
   destruct (HG _ _ X) as (T & L & K);split;[apply (proj1 sem_subst A a b ρ),T|split;apply (sem_substP_V A a b);assumption].
Qed.
Lemma erase_only r m :only_types r->erc(comp r m)=erc m.
Proof. intro E;unfold comp;rewrite(proj2 erase_subst_gen _ _ _ _ var_uv) by (intro i;rewrite E;reflexivity);apply instId'_uc. Qed.
Lemma raw_instance Γ B left right r : only_types r -> rawC Γ (erc left) (erc right) B ->
 rawC (map(sty r)Γ) (erc(comp r left)) (erc(comp r right)) (sct r B).
Proof. intros H E;rewrite !erase_only by assumption;apply raw_type_substitution,E. Qed.

(* At a constant codec, the direct evaluator erases all type annotations.
   Adequacy on both sides gives preservation and reflection of native outcomes. *)
Lemma inst_observation program r o :only_types r -> ctyped FPL [] [] program TObs ->
 (Replay.reaches [] program o <-> Replay.reaches [] (comp r program) o).
Proof.
 intros O T. pose proof(typecomp FPL [] _ _ r T I O) as T'.
 rewrite (constant_codec_observation identity program o T),(constant_codec_observation identity (comp r program) o T').
 unfold comp. replace(subst_cm (tv r)(tc r)(val r)program)with(subst_cm (tv r)(tc r)var_vl program) by (apply ext_cm;[reflexivity|reflexivity|intro i;symmetry;apply O]).
 unfold C;rewrite (types_erase (fun _=>identity)) ;[reflexivity|apply names_closed|].
 apply Forall_forall;intros A H a b;reflexivity.
Qed.

Lemma sem_transfer Γ B left right : Forall(fun A=>plV A=true)Γ->plC B=true->
 Γ ⊢PLc left : B -> Γ ⊢PLc right : B -> rawC Γ (erc left)(erc right) B ->
 forall K, ctx_typed FPL K Γ B -> Forall Sites.closed (context_sites K) ->
 forall o, Replay.reaches [] (cplug K left)o <-> Replay.reaches [] (cplug K right)o.
Proof.
 intros G T M N R K CT All o.
 set(schemas:=context_sites K) in *;set(Ir:=row_interpretation schemas All).
 assert (sites:Forall (fun A=>In A schemas) schemas) by (apply Forall_forall;auto).
 pose proof (row_adequate schemas All) as adequacy.
 assert(KL:=proj1(plug_typed _ _ _ _ (proj2 embed_typed _ _ _ _ M)) K [] TObs CT).
 assert(KR:=proj1(plug_typed _ _ _ _ (proj2 embed_typed _ _ _ _ N)) K [] TObs CT).
 rewrite(adequacy _ o KL),(adequacy _ o KR);[|now rewrite(source_filling_sites _ _ _ _ N)|now rewrite(source_filling_sites _ _ _ _ M)].
 assert(compatible:NativeClients.output (Observational.allocation Ir) (runtime_names Ir) (carrier _ Ir) Γ B left right).
 { unfold NativeClients.output,NativeClients.emitC;rewrite (hGpure _ _ G),(proj2 hpure _ _ T),
   (proj2(indexed_erases_source _ _) _ _ _ _ M),(proj2(indexed_erases_source _ _) _ _ _ _ N);exact R. }
 pose proof (proj1 (NativeClients.context_compat (Observational.allocation Ir) _ (runtime_names Ir) (carrier _ Ir) (carrier_under_value _ Ir) (carrier_under_computation _ Ir) (supplies _ Ir)
   _ _ _ _ compatible) K [] TObs CT ltac:(now rewrite(source_filling_sites _ _ _ _ M))) as rel.
 exact (ground_observation _ _ rel (Experiment _ Evaluation.service (idle 0) (exist _ _ (code_observable o)))).
Qed.
(* Ground the free variables of the complete client. A locally bound type
   variable stays abstract under its binder. *)
Definition grounding := Close (fun _ => TBool) (fun _ => TObs) var_vl.
Definition ground_context := context_c grounding.
Definition qualifies context := Transfer.accepts_context (ground_context context).
Theorem ground_schema_transfer Γ B left right :
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  Γ ⊢PLc left : B -> Γ ⊢PLc right : B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B left right ->
  forall context, ctx_typed FPL context Γ B -> qualifies context = true ->
    same_outcome (cplug context left) (cplug context right).
Proof.
 intros G T M N P K CT All. apply accepts_context_spec in All.
 set(r:=lift_envs(cpath K)grounding).
 assert(V:only_types grounding) by (intro;reflexivity).
 assert(U:only_types r) by (apply only_path,V).
 assert(S:plS(tv r)(tc r)) by (apply pure_path;split;reflexivity).
 assert(CTX:ctx_typed FPL (ground_context K) (map(sty r)Γ) (sct r B)).
 { exact(proj1(ctx_subst _ _) _ _ _ CT grounding V). }
 assert(G':Forall(fun A=>plV A=true) (map(sty r)Γ)).
 { apply Forall_forall;intros A H;apply in_map_iff in H as(A'& <- & inΓ);
   apply(proj1 pl_subst);[exact S|exact(proj1(Forall_forall _ _) G _ inΓ)]. }
 assert(KL:=proj1(plug_typed _ _ _ _ (proj2 embed_typed _ _ _ _ M)) K [] TObs CT).
 assert(KR:=proj1(plug_typed _ _ _ _ (proj2 embed_typed _ _ _ _ N)) K [] TObs CT).
 apply (observations_determine_outcome _ _ KL KR);intro o.
 rewrite(inst_observation _ grounding o V KL),(inst_observation _ grounding o V KR),!(proj1(subst_plug _) K grounding).
 apply (sem_transfer (map(sty r)Γ) (sct r B));try assumption.
 - apply (proj2 pl_subst);assumption.
 - apply (typecomp PL _ _ _ r M S U).
 - apply (typecomp PL _ _ _ r N S U).
 - apply raw_instance;[exact U|exact(equation_in_model _ _ _ _ N (soundness _ _ _ _ P))].
Qed.

(* This client allocates an open negative payload, stores a thunk, recovers it,
   and then runs the computation in the hole. *)
Definition open_payload:=TU(TArr(var_vty 0)TObs).
Definition ambient_client:=CAppR
 (Lam (TU TObs)
   (New open_payload
     (RecOSum (var_vl 0) (VInj (var_vl 0) (VThunk (Lam (var_vty 0)Err)))
       (Force (var_vl 2)) Err))) (VCThunk CHole).
Example ambient_is_open:Transfer.accepts_context ambient_client=false. Proof. reflexivity. Qed.
Example ambient_grounded:qualifies ambient_client=true. Proof. reflexivity. Qed.
Example ambient_typed:ctx_typed FPL ambient_client [] TObs.
Proof. unfold ambient_client,open_payload,ctx_typed;apply (CT_AppR _ _ _ _ _ _ (TU TObs));[|repeat constructor].
 apply T_Lam;[exact I|apply T_New;[reflexivity|]]. eapply T_RecOSum with (A:=TU(TArr(var_vty 0)TObs));[reflexivity| | | |apply T_Err;exact I].
 - constructor;reflexivity.
 - eapply T_Inj with (A:=TU(TArr(var_vty 0)TObs));[reflexivity|constructor;reflexivity|apply T_Thunk,T_Lam;[exact I|apply T_Err;exact I]].
 - apply T_Force,T_Var;reflexivity.
Qed.
Corollary ambient_transfer left right :
 [] ⊢PLc left:TObs->[] ⊢PLc right:TObs->[] ⨾ [] ⨾ [] ⊩ PEqC TObs left right ->
 same_outcome(cplug ambient_client left)(cplug ambient_client right).
Proof. intros;apply(ground_schema_transfer [] TObs);[constructor|reflexivity|assumption|assumption|assumption|apply ambient_typed|reflexivity]. Qed.
Print Assumptions ground_schema_transfer.
