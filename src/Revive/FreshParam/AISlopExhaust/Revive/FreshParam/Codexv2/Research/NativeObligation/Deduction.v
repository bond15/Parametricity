(* Transport of intuitionistic higher-order deduction. The ordinary
   source constructors retain their conclusions; where the translation
   eliminates J, its operand must be a well-formed stable reading. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions Require Import CoreTranslation.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Literal.
From Revive.FreshParam.Codexv2.Research.NativeObligation Require Import Rule Modality Structural Quantifiers Translation Conversion Formation Good.
Import ListNotations.

Definition program_value := proj1 use_source.
Lemma source_formation G D e t : G ⨾ D ⊢ₗ e:t -> G ⨾ D ⊢ₗF e:t.
Proof. induction 1;try solve [econstructor;eauto using program_value]. Qed.
Lemma at_guard p A : instP_vty (under_case (var_vty 0) p) A=under_case A (instP_vty p A).
Proof. apply case_sub. Qed.
Lemma at_stable_argument t p q :
 instP_ltm (PImp (good t (var_ltm 0)) p) q=PImp (good t q) (instP_ltm p q).
Proof. unfold instP_ltm;cbn [subst_ltm];rewrite good_sub,instId'_lty;reflexivity. Qed.
Lemma type_elimination G D H p A :
 stable G D H (translate (instP_vty p A)) ->
 proves G D H (translate (PAllTV p)) -> proves G D H (translate (instP_vty p A)).
Proof.
 intros S U;apply (stable_fresh _ _ _ A _ S). rewrite at_type,<-at_guard. apply F_AllTVE,U.
Qed.
Lemma predicate_elimination G D H t p e :
 G ⨾ D ⊢ₗF e:t -> proves G D H (good t (translate e)) ->
 proves G D H (translate (PAllL t p)) -> proves G D H (translate (instP_ltm p e)).
Proof.
 intros T S U. rewrite at_predicate. eapply F_ImpE;[|exact S].
 rewrite <-at_stable_argument. eapply F_AllLE;[exact U|apply formation,T].
Qed.
Lemma leibniz G D H A p x y :
 A::G ⨾ D ⊢ₗF p:LProp -> stable G D H (translate (instP_vl p y)) ->
 proves G D H (translate (PEq A x y)) -> proves G D H (translate (instP_vl p x)) ->
 proves G D H (translate (instP_vl p y)).
Proof.
 intros P S E Q. eapply F_ImpE;[exact S|]. eapply F_ImpE;[apply map_J|exact E].
 apply F_ImpI. rewrite at_value. eapply F_Subst;[apply formation,P|apply F_Hyp;left;reflexivity|].
 apply front. now rewrite <-at_value.
Qed.

(* This fragment embeds constructor-for-constructor into PL. The extra
   formation hypotheses specify exactly the three uses of stability. *)
Inductive deduction G D H : ltm -> Prop :=
| hyp p : In p H -> deduction G D H p
| conversion p q : deduction G D H p -> lconv p q -> deduction G D H q
| implies_i p q : deduction G D (p::H) q -> deduction G D H (PImp p q)
| implies_e p q : deduction G D H (PImp p q) -> deduction G D H p -> deduction G D H q
| value_i A p : deduction (A::G) D (map lift_vl H) p -> deduction G D H (PAllV A p)
| value_e A p x : deduction G D H (PAllV A p) -> G ⊢PLv x:A -> deduction G D H (instP_vl p x)
| predicate_i t p : deduction G (t::D) (map lift_ltm H) p -> deduction G D H (PAllL t p)
| predicate_e t p e : deduction G D H (PAllL t p) -> G ⨾ D ⊢ₗ e:t -> relational_term e=true ->
 deduction G D H (instP_ltm p e)
| type_i p : deduction (shiftV G) (shiftLV D) (map lift_vty H) p -> deduction G D H (PAllTV p)
| type_e p A : deduction G D H (PAllTV p) -> plV A=true ->
 G ⨾ D ⊢ₗ instP_vty p A:LProp -> relational_term (instP_vty p A)=true -> deduction G D H (instP_vty p A)
| ctype_i p : deduction (shiftC G) (shiftLC D) (map lift_cty H) p -> deduction G D H (PAllTC p)
| ctype_e p B : deduction G D H (PAllTC p) -> plC B=true -> deduction G D H (instP_cty p B)
| refl_value A v : G ⊢PLv v:A -> deduction G D H (PEq A v v)
| subst_value A p x y : A::G ⨾ D ⊢ₗ p:LProp ->
 G ⨾ D ⊢ₗ instP_vl p y:LProp -> relational_term (instP_vl p y)=true ->
 deduction G D H (PEq A x y) -> deduction G D H (instP_vl p x) -> deduction G D H (instP_vl p y).

Lemma genuine G D H p : deduction G D H p -> logical_deduction G D H p.
Proof. induction 1;eauto using logical_deduction. Qed.

Definition includes F H := forall p,In p F -> In (translate p) H.
Lemma includes_extra F H p : includes F H -> includes F (p::H).
Proof. intros K q Q;right;apply K,Q. Qed.
Lemma includes_cons F H p : includes F H -> includes (p::F) (translate p::H).
Proof. intros K q [<-|Q];[left;reflexivity|right;apply K,Q]. Qed.
Lemma includes_shift F H a b g l : includes F H ->
 includes (map (ren_ltm a b g l) F) (map (ren_ltm a b g l) H).
Proof. intros K q Q;apply in_map_iff in Q as [p [<- P]];rewrite translate_ren;apply in_map,K,P. Qed.

Theorem preserve G D F p : deduction G D F p -> forall H,assumptions D H -> includes F H ->
 proves G D H (translate p).
Proof.
 induction 1;intros K S I;cbn [translate].
 - apply F_Hyp,I;assumption.
 - eapply F_Conv;[eapply IHdeduction;eassumption|apply translated_conversion;assumption].
 - apply F_ImpI,IHdeduction;[apply assumptions_more,S|apply includes_cons,I].
 - eapply F_ImpE;[eapply IHdeduction1|eapply IHdeduction2];assumption.
 - apply F_AllVI,IHdeduction;[apply assume_value,S|apply includes_shift,I].
 - rewrite at_value;eapply F_AllVE;[apply IHdeduction;assumption|apply (proj1 use_source);assumption].
 - apply F_AllLI,F_ImpI,IHdeduction;[apply assume_predicate,S|apply includes_extra,includes_shift,I].
 - eapply predicate_elimination;[apply source_formation;eassumption| |apply IHdeduction;assumption].
   eapply stable_terms;[apply source_formation;eassumption|eassumption|exact S].
 - apply F_AllTVI;eapply F_ImpE;[apply abstract_case|apply IHdeduction;[apply assume_type,S|apply includes_shift,I]].
 - eapply type_elimination;[|apply IHdeduction;assumption]. eapply (stable_terms _ _ _ LProp);
   [apply source_formation;eassumption|eassumption|exact S].
 - apply F_AllTCI,IHdeduction;[apply assume_ctype,S|apply includes_shift,I].
 - rewrite at_ctype;apply F_AllTCE,IHdeduction;assumption.
 - apply unit_rule,F_Refl,(proj1 use_source);assumption.
 - eapply leibniz;[apply source_formation;eassumption| |apply IHdeduction1|apply IHdeduction2];try assumption.
   eapply (stable_terms _ _ _ LProp);[apply source_formation;eassumption|eassumption|exact S].
Qed.
Definition canonical D F := map (fun it=>good (snd it) (var_ltm (fst it)))
 (combine (seq 0 (length D)) D) ++ map translate F.
Lemma counted_entries D : forall i (t:lty) base, nth_error D i=Some t ->
 In (base+i,t) (combine (seq base (length D)) D).
Proof.
 induction D as [|a D IH];intros [|i] t base T;cbn in T;try discriminate.
 - injection T as <-;cbn;left;f_equal;lia.
 - cbn;right;replace (base+S i) with (S base+i) by lia;apply IH,T.
Qed.
Theorem closed_preservation G D F p : deduction G D F p -> proves G D (canonical D F) (translate p).
Proof.
 intros P;apply (preserve _ _ _ _ P).
 - intros i t T;apply in_or_app;left. apply in_map_iff;exists (i,t);split;[reflexivity|exact (counted_entries _ _ _ 0 T)].
 - intros q Q;apply in_or_app;right;apply in_map,Q.
Qed.
Print Assumptions closed_preservation.
Print Assumptions leibniz.
