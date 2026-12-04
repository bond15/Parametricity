(* No finite level of the saved-relation construction validates immediate
   unbounded observations for a native case analysis. At level n, nest n+1
   tags around two different Booleans. The sums are related at that level
   but an ordinary finite native observer retrieves the Booleans. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Dynamic Spans Physical.
Import ListNotations.

Definition bit (b:bool) := if b then VTru else VFls.
Definition bits (I:Set):@family vl I:=fun n J f w xs=>exists b,forall j,xs j=bit b.
Lemma bits_span I :span(bits I).
Proof.
 split;[split;[intros n J f w xs [b B] K g;exists b;intro j;apply B|split;[intros n J f w u xs F H|intros n J f w xs H];exact H]|].
 split;[intros n J f w xs ys E [b B];exists b;intro i;rewrite <-E;apply B|].
 intros n J f w xs ys [b B] H;exists b;intro i;destruct (H i) as [c C].
 pose proof (C false) as L;pose proof (C true) as R;cbn [pair] in L,R;rewrite R,<-L;apply B.
Qed.
Definition base n:=allocate n bool [] (constant TBool) (bits bool).
Definition physical n:=allocate n bool (base n) (constant TOSum) (dynamic bool).
Lemma physical_heap n i:heap (physical n) i=[TBool;TOSum].
Proof. reflexivity. Qed.
Lemma physical_lower n:lower n (physical(S n))=physical n.
Proof. reflexivity. Qed.
Lemma kbool n :key (bits bool) n bool identifier (physical n) (constant(VName 0)).
Proof.
 eapply key_persistent;[exists [(fun _:bool=>Some TOSum,save n (dynamic bool))];reflexivity|exact (allocated_keys n bool [] (constant TBool) (bits bool))].
Qed.
Lemma ksum n :key (dynamic bool) n bool identifier (physical n) (constant(VName 1)).
Proof. exact (allocated_keys n bool (base n) (constant TOSum) (dynamic bool)). Qed.

Fixpoint packet n b:=match n with
 |0=>VInj(VName 0)(bit b)|S k=>VInj(VName 1)(packet k b) end.
Lemma indistinguishable_at_level n :
 dynamic bool n bool identifier (physical n) (packet n).
Proof.
 induction n as [|n IH].
 - exists (bits bool),(constant(VName 0)),bit;split;[apply bits_span|];split;[apply kbool|];split;[reflexivity|exact Logic.I].
 - exists (dynamic bool),(constant(VName 1)),(packet n);split;[apply dynamic_span|];split;[apply ksum|];split;[reflexivity|exact IH].
Qed.

Fixpoint inspect n (x:vl):=match n with
 |0=> RecOSum (VName 0) x (Halt (var_vl 0)) Err
 |S k=>RecOSum(VName 1) x (inspect k (var_vl 0)) Err end.
Lemma inspect_subst n x a b γ :subst_cm a b γ (inspect n x)=inspect n (subst_vl a b γ x).
Proof. revert x a b γ;induction n;intros;cbn [inspect subst_cm subst_vl];[reflexivity|now rewrite IHn]. Qed.
Lemma inspect_packet n :forall b s,steps s (inspect n (packet n b)) s (Halt (bit b)).
Proof.
 induction n as [|n IH];intros b s;cbn [inspect packet].
 - eapply St_step;[apply S_Match|constructor].
 - eapply St_step;[apply S_Match|];unfold vsubst1;rewrite inspect_subst;apply IH.
Qed.
Lemma packet_typed n b G :FPL ∣ [TBool;TOSum] ∣ G ⊢v packet n b:TOSum.
Proof.
 induction n as [|n IH];cbn [packet].
 - eapply T_Inj with (A:=TBool);[reflexivity|apply T_Name;reflexivity|destruct b;constructor].
 - eapply T_Inj with (A:=TOSum);[reflexivity|apply T_Name;reflexivity|exact IH].
Qed.
Lemma inspect_typed n G x :FPL ∣ [TBool;TOSum] ∣ G ⊢v x:TOSum ->
 FPL ∣ [TBool;TOSum] ∣ G ⊢c inspect n x:TObs.
Proof.
 revert G x;induction n as [|n IH];intros G x X;cbn [inspect].
 - eapply T_RecOSum with (A:=TBool);[reflexivity|apply T_Name;reflexivity|exact X|apply T_Halt,T_Var;reflexivity|constructor;exact Logic.I].
 - eapply T_RecOSum with (A:=TOSum);[reflexivity|apply T_Name;reflexivity|exact X|apply IH,T_Var;reflexivity|constructor;exact Logic.I].
Qed.
Theorem finite_level_not_unbounded n :
 dynamic bool n bool identifier (physical n) (packet n) /\
 ~ observe outcomes bool n bool identifier (physical n) (fun j=>inspect n (packet n j)).
Proof.
 split;[apply indistinguishable_at_level|]. intros O;apply now in O;specialize (O false true).
 specialize (O yes). destruct (proj2 O (ex_intro _ _ (inspect_packet n true [TBool;TOSum]))) as [h T].
 pose proof (steps_halt_det _ _ _ _ (inspect_packet n false [TBool;TOSum]) _ _ T) as E;discriminate.
Qed.
Print Assumptions finite_level_not_unbounded.
