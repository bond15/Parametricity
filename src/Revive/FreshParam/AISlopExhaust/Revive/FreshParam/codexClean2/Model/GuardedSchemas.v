(* The heap stores payload relations one dynamic inspection later. Reading
   either a packet or an allocated key therefore queries only smaller
   indices, including when its payload itself contains keys and packets. *)
From Stdlib Require Import List Lia.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import Syntax Typing FPLSubst.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Endpoint Dynamic Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality Substitution Programs Adequacy EndpointLaws PredicateSpans AdmissiblePredicates RelativePredicates RelativeArrows RelativeUniversals RelativeEffects DynamicPredicates SchemaEffects LogicalTypes LogicalSubstitution LogicalPrograms IdentityExtension.
Import ListNotations.

Definition over {I:Set}(s:registry unit):registry I:=registry_along (constant tt) s.
Definition registered_predicates (s:registry unit):dynamic_predicates.
Proof.
 apply(DynamicPredicates (fun I=>shared_key (@over I s))(fun I=>packet(@over I s))).
 - intros I J g P Q D P' Q' D' L R T;apply(key_transport (@over I s) g P Q D P' Q' D' L R T).
 - intros I J g;apply(packet_transport (@over I s) g).
 - intros;apply shared_key_stable.
 - intros;apply packet_stable.
Defined.
Definition value_admissible (I:Set)(P Q:@family vl I)(d:predicate vl I)(H:value_relation I P Q d):stable P Q d:=H.
Definition computation_admissible (I:Set)(P Q:@family cm I)(d:predicate cm I)(H:comp_relation I P Q d):relative_relation P Q d:=H.
Definition all_types d := general_types d value_relation comp_relation value_admissible computation_admissible
 (fun _ _ f p q r=>stable_along f p q r)(fun _ _ f p q r=>relative_along f p q r).
Definition canonical:env unit:=Env (fun _=>V TBool (ground_env unit))(fun _=>C TObs (ground_env unit)).
Lemma canonical_valid:well_formed canonical.
Proof. split;intro i;[apply(proj1 type_spans),ground_env_wf|apply typed_comp,ground_env_wf]. Qed.

Record vocabulary := Vocabulary {
 payload:vty->predicate vl unit;
 valid_payload:forall A,stable (V A canonical)(V A canonical)(payload A) }.
Definition table (codes:vocabulary) :=
 Registry unit (fun A=>V A canonical) (payload codes)
 (fun A=>proj1 type_spans A _ _ canonical_valid) (valid_payload codes).
Definition operators codes:=registered_predicates(table codes).
Definition IV codes:=generalV (operators codes) value_relation comp_relation.
Definition IC codes:=generalC (operators codes) value_relation comp_relation.
Arguments IV _ _ {I} e.
Arguments IC _ _ {I} e.
Definition same_at {X I} (D E:predicate X I) k :=
 forall J f w x y,D k J f w x y <->E k J f w x y.
Definition agree_below (codes codes':vocabulary) n :=
 forall A k,k<n->same_at(payload codes A)(payload codes' A)k.

Lemma keys_guarded t t' I (P Q : @family vl I) (D D':predicate vl I) n :
 agree_below t t' n -> (forall k,k<n->same_at D D' k) ->
 same_at (key_predicate(operators t) I P Q D)(key_predicate(operators t') I P Q D') n.
Proof.
 intros table_agrees inputs J f w x y;split;intros (code & name & cell & live & fields & relation);
 exists code,name,cell;split;[exact live| |exact live|];split;[exact fields| |exact fields|].
 all:intros K g k u Future smaller a b;specialize(relation K g k u Future smaller a b);
 unfold values_at,payloads in *.
 - change (P k K (compose f g) u a /\ Q k K (compose f g) u b /\ D' k K (compose f g)u a b <-> V code canonical k K (constant tt) u a /\ V code canonical k K (constant tt) u b /\ payload t' code k K (constant tt) u a b).
   rewrite <-(inputs k smaller K (compose f g) u a b),<-(table_agrees code k smaller K (constant tt) u a b);exact relation.
 - change (P k K (compose f g) u a /\ Q k K (compose f g) u b /\ D k K (compose f g)u a b <-> V code canonical k K (constant tt) u a /\ V code canonical k K (constant tt) u b /\ payload t code k K (constant tt) u a b).
   rewrite (inputs k smaller K (compose f g) u a b),(table_agrees code k smaller K (constant tt) u a b);exact relation.
Qed.
Lemma packets_guarded t t' I n:agree_below t t' n ->
 same_at(packet_predicate(operators t) I)(packet_predicate(operators t') I) n.
Proof.
 intros agree J f w p q;split;intros (code & name & cell & x & y & live & fields & saved);
 exists code,name,cell,x,y;split;[exact live| |exact live|];split;[exact fields| |exact fields|];
 destruct n as [|k];[exact Logic.I| |exact Logic.I|].
 all:destruct saved as [L [R D]];split;[exact L|split;[exact R|]];apply(agree code k ltac:(lia) J (constant tt));exact D.
Qed.
Lemma agree_down t t' n k:agree_below t t' n->k<=n->agree_below t t' k.
Proof. intros Agree le A l lt;apply Agree;lia. Qed.
Theorem interpreted_guarded t t' :
 (forall A I(e:assignment I)n,agree_below t t' n->same_at(IV t A e)(IV t' A e)n) /\
 (forall B I(e:assignment I)n,agree_below t t' n->same_at(IC t B e)(IC t' B e)n).
Proof.
 apply vty_cty_ind.
 - intros i I e n H J f w x y;reflexivity.
 - intros I e n H J f w x y;reflexivity.
 - intros A HA B HB I e n H J f w x y;split;intros [L R];split;[apply(HA I e n H J f w),L|apply(HB I e n H J f w),R|apply(HA I e n H J f w),L|apply(HB I e n H J f w),R].
 - intros B IH I e n H J f w x y;apply(IH I e n H J f w).
 - intros A IH I e n H;apply keys_guarded;[exact H|intros k small;apply IH;apply(agree_down _ _ _ _ H);lia].
 - intros I e n H;apply packets_guarded,H.
 - intros i I e n H J f w x y;reflexivity.
 - intros I e n H J f w x y;reflexivity.
 - intros A HA B HB I e n H J f w x y;split;intros F K g k u Future a b L R D;
   pose proof(agree_down _ _ _ _ H (accessible_budget _ _ _ _ Future)) as E;
   apply(HB I e k E);apply(F K g k u Future a b L R);apply(HA I e k E),D.
 - intros B IH I e n H J f w x y;split;intros F K g k u Future A B' P Q D L R T;
   apply(IH K (add_value P Q D (project_assignment (compose f g) e)) k (agree_down _ _ _ _ H (accessible_budget _ _ _ _ Future)));
   apply(F K g k u Future A B' P Q D L R T).
 - intros B IH I e n H J f w x y;split;intros F K g k u Future A B' P Q D L R T;
   apply(IH K (add_comp P Q D (project_assignment (compose f g) e)) k (agree_down _ _ _ _ H (accessible_budget _ _ _ _ Future)));
   apply(F K g k u Future A B' P Q D L R T).
Qed.

(* The zero approximation contains no payload evidence. Interpreting a type
   adds one inspection. Once a depth is covered, further approximations
   agree there, even for types with negative occurrences of the open sum. *)
Definition initial : vocabulary.
Proof. refine (Vocabulary (fun _ _ _ _ _ _ _=>False) _);intro A;constructor;tauto. Defined.
Definition refine_codes (codes:vocabulary) : vocabulary :=
 Vocabulary (fun A=>IV codes A (diagonal canonical))
 (fun A=>proj1(all_types (operators codes)) A unit _ (diagonal_well_formed _ canonical_valid)).
Fixpoint approximation (depth:nat) : vocabulary :=
 match depth with 0=>initial | S n=>refine_codes(approximation n) end.
Lemma approximations_agree n l r:n<=l->n<=r->agree_below (approximation l)(approximation r)n.
Proof.
 revert l r;induction n as [|n IH];intros l r L R A k Small.
 - lia.
 - destruct l as [|l],r as [|r];try lia.
   apply(proj1(interpreted_guarded (approximation l)(approximation r)) A unit (diagonal canonical) k).
   apply(agree_down _ _ n k);[apply IH;lia|lia].
Qed.

Definition limit_payload A:predicate vl unit :=
 fun n J f w x y=>payload(approximation(S n)) A n J f w x y.
Lemma limit_stable A:stable (V A canonical)(V A canonical)(limit_payload A).
Proof.
 constructor.
 - intros n J f w x y H K g;exact(pred_pull (valid_payload(approximation(S n)) A) n J f w x y H K g).
 - intros n J f w x y H k u Future.
   pose proof(pred_access (valid_payload(approximation(S n)) A) n J f w x y H k u Future)as E.
   exact(proj1(approximations_agree (S k)(S n)(S k) ltac:(pose proof(accessible_budget _ _ _ _ Future);lia) ltac:(lia) A k ltac:(lia) J f u x y) E).
 - intros n J f w x y x' y' L R X Y H;exact(pred_respects(valid_payload(approximation(S n)) A) n J f w x y x' y' L R X Y H).
Qed.
(* Each semantic index reads just the finite approximation it needs.
   Unfolding the resulting registry is an equivalence of predicates. *)
Definition fixed_codes : vocabulary := Vocabulary limit_payload limit_stable.
Theorem fixed_codes_unfold A :
 pred_equivalent (payload fixed_codes A)(IV fixed_codes A (diagonal canonical)).
Proof.
 intros n J f w x y;change(IV(approximation n) A (diagonal canonical) n J f w x y <-> IV fixed_codes A (diagonal canonical) n J f w x y).
 apply(proj1(interpreted_guarded (approximation n) fixed_codes) A unit (diagonal canonical) n).
 intros B k Small;exact(approximations_agree (S k) n (S k) ltac:(lia) ltac:(lia) B k ltac:(lia)).
Qed.
Print Assumptions fixed_codes_unfold.
