(* The PL interpretation can be extended by giving relations for keys and
   open sums which commute with restriction and respect native equality. *)
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Endpoint Dynamic Spans.
From Revive.FreshParam.codexClean2.Model Require Import PredicateSpans RelativePredicates RelativeUniversals.
Record dynamic_predicates := DynamicPredicates {
 key_predicate:forall I:Set,@family vl I->@family vl I->predicate vl I->predicate vl I;
 packet_predicate:forall I:Set,predicate vl I;
 key_reindex:forall (I J:Set)(g:J->I) P Q D P' Q' D',equivalent P' (along g P)->equivalent Q' (along g Q)->
  pred_equivalent D' (pred_along g D)->pred_equivalent(key_predicate J P' Q' D')(pred_along g (key_predicate I P Q D));
 packet_reindex:forall (I J:Set)(g:J->I),pred_equivalent(packet_predicate J)(pred_along g (packet_predicate I));
 keys_stable:forall I P Q D,stable(key P)(key Q)(key_predicate I P Q D);
 packets_stable:forall I,stable(dynamic I)(dynamic I)(packet_predicate I)
}.
Definition no_dynamic:dynamic_predicates.
Proof.
 refine(DynamicPredicates (fun I P Q D n J f w x y=>False)(fun I n J f w x y=>False) _ _ _ _);
 [intros I J g P Q D P' Q' D' L R E n K h w x y;reflexivity|intros I J g n K h w x y;reflexivity|intros;constructor;tauto|intros;constructor;tauto].
Defined.
