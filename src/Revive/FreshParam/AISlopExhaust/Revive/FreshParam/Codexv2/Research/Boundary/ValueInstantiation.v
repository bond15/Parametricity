(* Substitution preserves the chosen elaboration of each program occurrence.
   The distinguished allocator and future store names follow the end of the
   native context, so every substitution also transports those private slots. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived Safety.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra NativeAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Reindex Marked FreshFormulas.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import ProgramTemplates.
Import ListNotations.

Record support (e f:env) (s t:nat->vl) := {
 chosen : forall i, lowerV f (s i) (t i);
 allocator_image : subst_vl var_vty var_cty t (allocator e) = allocator f;
 token_image : forall i, subst_vl var_vty var_cty t (token e i) = token f i
}.
Arguments chosen {_ _ _ _} _ _.
Arguments allocator_image {_ _ _ _} _.
Arguments token_image {_ _ _ _} _ _.

Lemma wk_image s v : subst_vl var_vty var_cty (up_vl_vl s) (ren_vl id id shift v) = ren_vl id id shift (subst_vl var_vty var_cty s v).
Proof. rewrite renSubst_vl,substRen_vl;apply ext_vl;reflexivity. Qed.
Lemma typev_image s v : subst_vl var_vty var_cty (up_vty_vl s) (ren_vl shift id id v) = ren_vl shift id id (subst_vl var_vty var_cty s v).
Proof. rewrite renSubst_vl,substRen_vl;apply ext_vl;reflexivity. Qed.
Lemma typec_image s v : subst_vl var_vty var_cty (up_cty_vl s) (ren_vl id shift id v) = ren_vl id shift id (subst_vl var_vty var_cty s v).
Proof. rewrite renSubst_vl,substRen_vl;apply ext_vl;reflexivity. Qed.
Lemma under_var e f s t : support e f s t -> support (wk e) (wk f) (up_vl_vl s) (up_vl_vl t).
Proof.
 intro R;constructor.
 - intros [|i];[constructor|]. unfold up_vl_vl,scons,funcomp;cbn.
   apply (proj1 (lower_ren _) _ _ (chosen R i));split;reflexivity.
 - cbn;rewrite wk_image,(allocator_image R);reflexivity.
 - intro i;cbn;rewrite wk_image,(token_image R i);reflexivity.
Qed.
Lemma under_vtype e f s t : support e f s t -> support (polyV e) (polyV f) (up_vty_vl s) (up_vty_vl t).
Proof.
 intro R;constructor.
 - intro i;unfold up_vty_vl,funcomp;apply (proj1 (lower_ren _) _ _ (chosen R i));split;reflexivity.
 - cbn;rewrite typev_image,(allocator_image R);reflexivity.
 - intro i;cbn;rewrite typev_image,(token_image R i);reflexivity.
Qed.
Lemma under_ctype e f s t : support e f s t -> support (polyC e) (polyC f) (up_cty_vl s) (up_cty_vl t).
Proof.
 intro R;constructor.
 - intro i;unfold up_cty_vl,funcomp;apply (proj1 (lower_ren _) _ _ (chosen R i));split;reflexivity.
 - cbn;rewrite typec_image,(allocator_image R);reflexivity.
 - intro i;cbn;rewrite typec_image,(token_image R i);reflexivity.
Qed.

Theorem program_substitution e :
 (forall v w,lowerV e v w -> forall f s t,support e f s t ->
 lowerV f (subst_vl var_vty var_cty s v) (subst_vl var_vty var_cty t w)) /\
 (forall m n,lowerC e m n -> forall f s t,support e f s t ->
 lowerC f (subst_cm var_vty var_cty s m) (subst_cm var_vty var_cty t n)).
Proof.
 apply (lowering_ind (fun e v w _=>forall f s t,support e f s t ->
  lowerV f (subst_vl var_vty var_cty s v) (subst_vl var_vty var_cty t w))
  (fun e m n _=>forall f s t,support e f s t ->
  lowerC f (subst_cm var_vty var_cty s m) (subst_cm var_vty var_cty t n)));
 intros;rewrite ?NativeAlgebra.pack_sub,?NativeAlgebra.generate_sub,?NativeAlgebra.dispatch_sub;
 cbn [subst_cm subst_vl];rewrite ?subst_id_vty,?subst_id_cty,?cm_vty_identity,?cm_cty_identity;
 try solve [econstructor;eauto using under_var,under_vtype,under_ctype].
 - eapply chosen;eassumption.
 - rewrite (token_image ltac:(eassumption));constructor.
 - rewrite (allocator_image ltac:(eassumption));constructor;eauto using under_var.
Qed.

Record assignment G K s t := {
 tracks : support (compiler_env G) (compiler_env K) s t;
 backend_values : typed_values FPL (backend G) (backend K) t
}.
Arguments tracks {_ _ _ _} _.
Arguments backend_values {_ _ _ _} _.
Lemma typed_cons L X G s A : typed_values L X G s -> typed_values L (A::X) (A::G) (up_vl_vl s).
Proof. intros S [|i] T K;cbn in K;[injection K as <-;constructor;reflexivity|apply typed_wk,S,K]. Qed.
Lemma typed_vty L X G s : typed_values L X G s -> typed_values L (shiftV X) (shiftV G) (up_vty_vl s).
Proof. intros S i T K;unfold shiftV in K;rewrite nth_error_map in K;destruct (nth_error X i) as [A|] eqn:E;try discriminate;
 injection K as <-;apply (typed_shiftV L [] _ _ _ (S _ _ E)). Qed.
Lemma typed_cty L X G s : typed_values L X G s -> typed_values L (shiftC X) (shiftC G) (up_cty_vl s).
Proof. intros S i T K;unfold shiftC in K;rewrite nth_error_map in K;destruct (nth_error X i) as [A|] eqn:E;try discriminate;
 injection K as <-;apply (typed_shiftC L [] _ _ _ (S _ _ E)). Qed.
Lemma assign_cons G K s t A : assignment G K s t -> assignment (A::G) (A::K) (up_vl_vl s) (up_vl_vl t).
Proof. intros [H T];constructor;[rewrite <-!scope_env_wk;apply under_var,H|apply typed_cons,T]. Qed.
Lemma assign_v G K s t : assignment G K s t -> assignment (shiftV G) (shiftV K) (up_vty_vl s) (up_vty_vl t).
Proof. intros [H T];constructor;[rewrite <-!scope_env_V;apply under_vtype,H|rewrite <-!backend_V;apply typed_vty,T]. Qed.
Lemma assign_c G K s t : assignment G K s t -> assignment (shiftC G) (shiftC K) (up_cty_vl s) (up_cty_vl t).
Proof. intros [H T];constructor;[rewrite <-!scope_env_C;apply under_ctype,H|rewrite <-!backend_C;apply typed_cty,T]. Qed.
Lemma item_substitution G K A v w s t : assignment G K s t -> vi G A v w ->
 vi K A (subst_vl var_vty var_cty s v) (subst_vl var_vty var_cty t w).
Proof. intros [S T] [L U];split;[exact (proj1 (program_substitution _) _ _ L _ _ _ S)|eapply plug_values_typed;eassumption]. Qed.

Definition act s := subst_ltm var_vty var_cty s var_ltm.
Lemma act_var s p : subst_ltm (up_vl_vty var_vty) (up_vl_cty var_cty) (up_vl_vl s) (up_vl_ltm var_ltm) p=act (up_vl_vl s) p.
Proof. apply ext_ltm;intro;reflexivity. Qed.
Lemma act_log s p : subst_ltm (up_ltm_vty var_vty) (up_ltm_cty var_cty) (up_ltm_vl s) (up_ltm_ltm var_ltm) p=act s p.
Proof. apply ext_ltm;intros [|i];unfold up_ltm_vl,funcomp;cbn;asimpl;reflexivity. Qed.
Lemma act_vtype s p : subst_ltm (up_vty_vty var_vty) (up_vty_cty var_cty) (up_vty_vl s) (up_vty_ltm var_ltm) p=act (up_vty_vl s) p.
Proof. apply ext_ltm;intros [|i];reflexivity. Qed.
Lemma act_ctype s p : subst_ltm (up_cty_vty var_vty) (up_cty_cty var_cty) (up_cty_vl s) (up_cty_ltm var_ltm) p=act (up_cty_vl s) p.
Proof. apply ext_ltm;intros [|i];reflexivity. Qed.
Ltac normalize_action := rewrite ?act_var,?act_log,?act_vtype,?act_ctype,?instId'_vty,?instId'_cty,?instId'_lty.
Theorem formula_substitution e G p q : formula e G p q -> forall K s t u,assignment G K s t -> self_terms e t u ->
 formula e K (act s p) (act u q).
Proof.
 induction 1;intros K ss tt uu R U;cbn [act subst_ltm];normalize_action;
 repeat match goal with |- context [subst_vl var_vty var_cty uu (value ?e ?a)] =>
   rewrite <-(proj1 abstract_program_substitution a e tt uu U) end;
 try solve [econstructor;eauto using item_substitution,assign_cons,assign_v,assign_c,terms_var,terms_vty,terms_cty].
Qed.

Lemma head_assignment G A x w : vi G A x w -> assignment (A::G) G (scons x var_vl) (scons w var_vl).
Proof.
 intros [L T];constructor.
 - constructor;[intros [|i];[exact L|constructor]|reflexivity|intro;reflexivity].
 - intros [|i] U K;[cbn in K;now injection K as <-|apply T_Var,K].
Qed.
Theorem instantiate_value e G A p q x w : formula e (A::G) p q -> vi G A x w ->
 formula e G (instP_vl p x) (instP_vl q (value e w)).
Proof.
 intros P X;eapply (formula_substitution _ _ _ _ P _ _ _ _ (head_assignment _ _ _ _ X)).
 intros [|i];reflexivity.
Qed.
Print Assumptions program_substitution.
Print Assumptions instantiate_value.

Lemma native_action G D p t : G ⨾ D ⊢ₗF p:t -> forall K s,typed_values FPL G K s -> K ⨾ D ⊢ₗF act s p:t.
Proof. induction 1;intros;cbn [act subst_ltm];normalize_action;
 econstructor;eauto using typed_cons,typed_vty,typed_cty,plug_values_typed. Qed.
Lemma code_action G D p t : G ⨾ D ⊢ₗ p:t -> forall K s,typed_values PL G K s -> K ⨾ D ⊢ₗ act s p:t.
Proof. induction 1;intros;cbn [act subst_ltm];normalize_action;
 econstructor;eauto using typed_cons,typed_vty,typed_cty,plug_values_typed. Qed.
Lemma head_values L G A x : L ∣ [] ∣ G ⊢v x:A -> typed_values L (A::G) G (scons x var_vl).
Proof. intros V [|i] B T;[now injection T as <-|apply T_Var,T]. Qed.

Record substitution_laws (N:vl->vl) := {
 name_law : forall i,N (var_vl i)=var_vl i;
 rename_law : natural_values N;
 substitute_law : forall s v,N (subst_vl var_vty var_cty s v)=subst_vl var_vty var_cty (fun i=>N (s i)) (N v)
}.
Arguments name_law {_} _ _.
Arguments rename_law {_} _ _ _ _ _.
Arguments substitute_law {_} _ _ _.
Lemma mapped_var N (F:substitution_laws N) s t : (forall i,N (s i)=t i) ->
 forall i,N (up_vl_vl s i)=up_vl_vl t i.
Proof. intros S [|i];[apply name_law,F|unfold up_vl_vl,scons,funcomp;rewrite (rename_law F),S;reflexivity]. Qed.
Lemma mapped_vty N (F:substitution_laws N) s t : (forall i,N (s i)=t i) ->
 forall i,N (up_vty_vl s i)=up_vty_vl t i.
Proof. intros S i;unfold up_vty_vl,funcomp;rewrite (rename_law F),S;reflexivity. Qed.
Lemma mapped_cty N (F:substitution_laws N) s t : (forall i,N (s i)=t i) ->
 forall i,N (up_cty_vl s i)=up_cty_vl t i.
Proof. intros S i;unfold up_cty_vl,funcomp;rewrite (rename_law F),S;reflexivity. Qed.
Lemma mapped_value N (F:substitution_laws N) s t v : (forall i,N (s i)=t i) ->
 N (subst_vl var_vty var_cty s v)=subst_vl var_vty var_cty t (N v).
Proof. intro E;rewrite (substitute_law F);apply ext_vl;try reflexivity;exact E. Qed.
Lemma mapped_formula N (F:substitution_laws N) p : forall s t,(forall i,N (s i)=t i) ->
 map_values N (act s p)=act t (map_values N p).
Proof.
 induction p;intros s t E;cbn [act subst_ltm map_values];normalize_action;
 try solve [reflexivity|f_equal;eauto using mapped_var,mapped_vty,mapped_cty,mapped_value].
Qed.
Lemma mapped_instance N (F:substitution_laws N) p x :
 map_values N (instP_vl p x)=instP_vl (map_values N p) (N x).
Proof. apply (mapped_formula _ F);intros [|i];[reflexivity|apply name_law,F]. Qed.

Definition value_expression {N e G D A t} (F:substitution_laws N) (p:Marked.expression N e (A::G) D t) (x:operand N e G A) :
 Marked.expression N e G D t.
Proof.
 refine {|surface:=instP_vl (surface p) (native_value x); code:=instP_vl (code p) (value e (marked_value x))|}.
 - apply (native_action _ _ _ _ (native_formation p)),head_values,value_formation.
 - rewrite (mapped_instance _ F);eapply instantiate_value;[exact (elaborates p)|exact (value_elaboration x)].
 - apply (code_action _ _ _ _ (code_formation p)),head_values,value_typing.
Defined.
Theorem value_elimination {N e G D A} (F:substitution_laws N) E H (p:Marked.assertion N e (A::G) D) (x:operand N e G A) :
 Marked.sequent H (Marked.allV A E p) -> Marked.sequent H (value_expression F p x).
Proof. eapply Marked.value_elim;split;reflexivity. Qed.
Definition identity_laws : substitution_laws id.
Proof. constructor;[intro;reflexivity|unfold natural_values;intros;reflexivity|intros;reflexivity]. Defined.
Print Assumptions value_expression.
Print Assumptions value_elimination.
