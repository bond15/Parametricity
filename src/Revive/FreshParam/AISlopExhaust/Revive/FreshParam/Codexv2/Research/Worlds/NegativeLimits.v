(* A full function space over complete saved relations need not be describable
   by any intersection of levelwise predicates. The witness has the native
   type Case Bool -> Obs. Both programs are typed over the same singleton
   physical heap. All stored relations below are admissible spans. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import Staging.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Dynamic Spans Physical FiniteDepth Towers.
Import ListNotations.

Definition cutoff (d:nat) (I:Set) :@family vl I:=fun n=>
 if Nat.ltb n d then bits I n else fun _ _ _ _=>False.
Lemma cutoff_span d I:span(cutoff d I).
Proof.
 pose proof (bits_span I) as [[N [P D]] [E Sat]].
 split;[split;[|split]|split].
 - intros n J f w xs H K g;unfold cutoff in *;destruct (n <? d);[apply N,H|contradiction].
 - intros n J f w u xs W H;unfold cutoff in *;destruct (n <? d);[eapply P;eassumption|contradiction].
 - intros n J f w xs H;unfold cutoff in *;destruct (S n <? d) eqn:F;[|contradiction].
   apply Nat.ltb_lt in F;rewrite (proj2 (Nat.ltb_lt n d) ltac:(lia));apply D,H.
 - intros n J f w xs ys F H;unfold cutoff in *;destruct (n <? d);[eapply E;eassumption|contradiction].
 - intros n J f w xs ys H F;unfold at_index,cutoff in *;destruct (n <? d);[eapply Sat;eassumption|contradiction].
Qed.
Definition one {I:Set} (r:@family vl I):tower I:=extend_tower (empty I) (constant TBool) r.
Lemma initial_levels d n I : n<=d->save n (cutoff d I)=save n (bits I).
Proof. induction n;intro N;[reflexivity|];cbn [save];rewrite IHn by lia;
 unfold cutoff at 1;rewrite (proj2 (Nat.ltb_lt n d) ltac:(lia));reflexivity. Qed.
Lemma level_coincides d n I :n<=d->level(one (cutoff d I)) n=level (one (bits I)) n.
Proof. intro D;cbn [one extend_tower empty level];unfold allocate;rewrite initial_levels by assumption;reflexivity. Qed.
Definition extends {I:Set} (w u:tower I):Prop :=forall n, future (level w n) (level u n).

Definition distinguish (i:bool):= if i then Lam(TCase TBool)
 (RecOSum (var_vl 0) (VInj(VName 0)VTru) (Halt VFls) (Halt VTru))
 else Lam(TCase TBool)(Halt VTru).
Lemma distinguish_typed i:FPL ∣ [TBool] ∣ [] ⊢c distinguish i:TArr(TCase TBool) TObs.
Proof. destruct i;cbn [distinguish];apply T_Lam;try reflexivity.
 - eapply T_RecOSum with (A:=TBool);[reflexivity|apply T_Var;reflexivity|
   exact (T_Inj FPL _ _ _ _ TBool eq_refl (T_Name FPL [TBool] _ 0 TBool eq_refl eq_refl) (T_True FPL _ _))|
   apply T_Halt,T_False|apply T_Halt,T_True].
 - apply T_Halt,T_True.
Qed.
Lemma miss i h a:a<>0->steps h (App(distinguish i)(VName a)) h (Halt VTru).
Proof. intros D;destruct i;eapply St_step;try apply S_Beta;[eapply St_step;[apply S_NoMatch,D|constructor]|constructor]. Qed.
Lemma hit i h:steps h (App(distinguish i)(VName 0)) h (Halt(bit(negb i))).
Proof. destruct i;eapply St_step;try apply S_Beta;[eapply St_step;[apply S_Match|constructor]|constructor]. Qed.

(* The extensional Kripke arrow at complete heaps. An argument must belong to
   Case Bool at every level. It may come from any future world and the
   observer may select or duplicate executions. *)
Definition complete_arrow (w:tower bool):=
 forall (J:Set) (f:J->bool) (u:tower J),extends (project f w) u->forall ds,
 limit (key(bits J)) J identifier u ds->forall i j,
 Testing.observe (heap(level u 0)i)(heap(level u 0)j)
    (App(distinguish(f i))(ds i))(App(distinguish(f j))(ds j)).

Lemma belongs_old d (J:Set)(f:J->bool) (u:tower J) :extends(project f (one(cutoff d bool))) u ->
 member (level u (S d)) (constant 0) (save (S d) (along f (cutoff d bool))).
Proof.
 intro F;eapply member_future;[apply (F (S d))|].
 change (member (pull (S d) f (allocate (S d) bool [] (constant TBool) (cutoff d bool))) (constant 0) (save (S d) (along f (cutoff d bool)))).
 rewrite allocate_natural;apply latest;[intros i;eexists;reflexivity|reflexivity].
Qed.

Lemma cutoff_names_differ d (J:Set) (f:J->bool) u ds :extends(project f (one(cutoff d bool))) u->
 limit (key(bits J)) J identifier u ds->forall i, exists a,ds i=VName a /\ a<>0.
Proof.
 intros F K i;destruct (K (S d)) as (a & l & M & E & D);exists (a i);split;[apply E|].
 pose proof (belongs_old d J f u F) as L.
 destruct (member_apart _ _ _ _ _ _ _ M L) as [[-> Eq]|Apart];[|apply Apart].
 destruct D as [_ Test];exfalso. specialize (Test unit (constant i) [] (constant VTru)).
 cbn [save snd] in Test;unfold along,cutoff in Test;rewrite Nat.ltb_irrefl in Test.
 apply (proj2 Test);exists true;reflexivity.
Qed.

Lemma terminal_yes h k : Testing.observe h k (Halt VTru)(Halt VTru).
Proof. intro o;destruct o;split;intros [m S];try (eexists;constructor);
 inversion S;subst;match goal with H:step _ (Halt _) _ _|-_=>inversion H end. Qed.
Lemma arrow_cutoff d:complete_arrow (one(cutoff d bool)).
Proof.
 intros J f u F ds X i j;destruct (cutoff_names_differ d J f u ds F X i) as [a [E A]].
 destruct (cutoff_names_differ d J f u ds F X j) as [b [Z B]].
 rewrite E,Z;eapply Testing.obs_trans;[apply observe_prefix,miss,A|].
 eapply Testing.obs_trans;[apply terminal_yes|apply Testing.obs_sym,observe_prefix,miss,B].
Qed.
Lemma arrow_exact :~complete_arrow (one(bits bool)).
Proof.
 intro H;set (w:=one(bits bool)).
 assert (E:extends(project identifier w) w) by (intro n;change (future(pull n identifier (level w n))(level w n));rewrite pull_identity;apply future_id).
 assert (K:limit(key(bits bool)) bool identifier w (constant(VName 0))) by (intro n;apply allocated_keys).
 specialize (H bool identifier w E _ K false true yes).
 destruct (proj1 H (ex_intro _ _ (hit false [TBool]))) as [s Y].
 pose proof (steps_halt_det _ _ _ _ (hit true [TBool]) _ _ Y) as Z;discriminate.
Qed.

Theorem complete_arrow_not_levelwise :
 ~exists P:forall n,world n bool->Prop,
 forall w,complete_arrow w <-> forall n,P n (level w n).
Proof.
 intros (P & Rep);apply arrow_exact,(Rep _);intro n.
 rewrite <-(level_coincides n n bool (le_n n));apply (Rep _),arrow_cutoff.
Qed.
Print Assumptions complete_arrow_not_levelwise.
