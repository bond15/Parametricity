(* A native class of admissible binary relations on computations.
   Finite observations are those of typed FPL closing contexts. The
   import and export operations preserve their countable limits. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLRules Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Adapters Stacks OpenAdapters Reentry OpenCharacterization TTBoundary.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import
 PublicPredicates KeylessHOL ProgramPredicates Retraction Projection Kernel.
Import ListNotations.

Definition limit G B (xs:nat->programs G B) (x:programs G B) :=
 forall C,ctx_typed FPL C G B -> forall o,
 reached [] (cplug C (proj1_sig x)) o <-> exists n,reached [] (cplug C (proj1_sig (xs n))) o.
Definition bottom G B : programs G B.
Proof. refine (exist _ (loop B) _);apply T_Fix;[exact I|apply T_Force,T_Var;reflexivity]. Defined.
Definition closure {G B D T} (R:programs G B -> programs D T -> Prop) :=
 forall xs ys x y,limit G B xs x -> limit D T ys y -> (forall n,R (xs n) (ys n)) -> R x y.
Definition adm {G B D T} (R:programs G B -> programs D T -> Prop) :=
 R (bottom G B) (bottom D T) /\ closure R.
Lemma observation o m n : same_outcome m n -> (reached [] m o <-> reached [] n o).
Proof. intros [P E];destruct o as [[|]|];[apply P|apply P|exact E]. Qed.

Definition cross s d G B PG PB (p:programs (List.map (viewV s) G) (viewC s B)) :
 programs (List.map (viewV d) G) (viewC d B) :=
 exist _ (cross_program s d G B (proj1_sig p)) (cross_typed s d G B _ PG PB (proj2_sig p)).
Lemma cross_limit s d G B PG PB xs x :
 limit _ _ xs x -> limit _ _ (fun i=>cross s d G B PG PB (xs i)) (cross s d G B PG PB x).
Proof.
 intros L C Ct o;pose (D:=hoisted C s d G B).
 pose proof (L D (hoisted_typed _ _ _ _ _ PG PB Ct) o) as E.
 pose proof (fun p:programs (List.map (viewV s) G) (viewC s B)=>
    observation o _ _ (reopened_client C s d G B _ PG PB (proj2_sig p) Ct)) as F.
 split.
 - intro H;apply (proj2 (F x)) in H;apply E in H as [n H];exists n;apply (F (xs n)),H.
 - intros [n H];apply (F x),E;exists n;apply (F (xs n)),H.
Qed.
Lemma enter_limit G B PG PB xs x : limit G B xs x ->
 limit _ _ (fun i=>enter G B PG PB (xs i)) (enter G B PG PB x).
Proof.
 intros L C Ct o;pose (D:=hoisted C false true G B).
 pose proof (hoisted_typed C false true G B PG PB Ct) as D0;rewrite plain_map in D0.
 pose proof (L D D0 o) as E.
 assert (F:forall p:programs G B,reached [] (cplug D (proj1_sig p)) o <->
   reached [] (cplug C (proj1_sig (enter G B PG PB p))) o).
 { intro p;apply observation,reopened_client;[exact PG|exact PB|rewrite plain_map;exact (proj2_sig p)|exact Ct]. }
 split;[intros H;apply (proj2 (F x)) in H;apply E in H as [n H];exists n;apply (F (xs n)),H|
 intros [n H];apply (F x),E;exists n;apply (F (xs n)),H].
Qed.
Lemma leave_limit G B PG PB xs x : limit (List.map trV G) (trC B) xs x ->
 limit _ _ (fun i=>leave G B PG PB (xs i)) (leave G B PG PB x).
Proof.
 intros L C Ct o;pose (D:=hoisted C true false G B).
 assert (U:ctx_typed FPL C (List.map (viewV false) G) (viewC false B)) by now rewrite plain_map.
 pose proof (L D (hoisted_typed C true false G B PG PB U) o) as E.
 assert (F:forall p:programs (List.map trV G) (trC B),reached [] (cplug D (proj1_sig p)) o <->
   reached [] (cplug C (proj1_sig (leave G B PG PB p))) o).
 { intro p;apply observation,reopened_client;[exact PG|exact PB|exact (proj2_sig p)|exact U]. }
 split;[intros H;apply (proj2 (F x)) in H;apply E in H as [n H];exists n;apply (F (xs n)),H|
 intros [n H];apply (F x),E;exists n;apply (F (xs n)),H].
Qed.
Lemma bottom_agrees G B PG PB :
 agrees (interface G B PG PB) (bottom (List.map trV G) (trC B)) (bottom G B).
Proof.
 apply agreement_by_recovery;change (ctx_equiv FPL G (Projection.hide G B (trc (loop B))) (loop B) B).
 apply hide_translation;[exact PG|exact PB|apply T_Fix;[exact PB|apply T_Force,T_Var;reflexivity]].
Qed.
Section transfer.
Context (G D:list vty) (B T:cty) (PG:Forall (fun A=>plV A=true) G) (PD:Forall (fun A=>plV A=true) D)
 (PB:plC B=true) (PT:plC T=true).
Local Notation L := (interface G B PG PB).
Local Notation R := (interface D T PD PT).
Variables (N:programs (List.map trV G) (trC B) -> programs (List.map trV D) (trC T) -> Prop)
 (O:programs G B -> programs D T -> Prop).
Hypothesis relation : forall z w x y,agrees L z x -> agrees R w y -> (N z w <-> O x y).
Theorem transfer : adm N <-> adm O.
Proof.
 split;intros [Base Lim];split.
 - apply (relation _ _ _ _ (bottom_agrees G B PG PB) (bottom_agrees D T PD PT)),Base.
 - intros xs ys x y X Y E;apply (relation _ _ _ _ (exposed L x) (exposed R y)).
   eapply Lim;[apply enter_limit,X|apply enter_limit,Y|].
   intro i;apply (relation _ _ _ _ (exposed L (xs i)) (exposed R (ys i))),E.
 - apply (relation _ _ _ _ (bottom_agrees G B PG PB) (bottom_agrees D T PD PT)),Base.
 - intros zs ws z w Z W E;apply (relation _ _ _ _ (recovered L z) (recovered R w)).
   eapply Lim;[apply leave_limit,Z|apply leave_limit,W|].
   intro i;apply (relation _ _ _ _ (recovered L (zs i)) (recovered R (ws i))),E.
Qed.
End transfer.

Definition term_fix {G B} (f:programs (TU B::G) B) : programs G B :=
 exist _ (Fix B (proj1_sig f)) (T_Fix FPL [] G B _ I (proj2_sig f)).
Definition unfold_at {G B} (f:programs (TU B::G) B) (x:programs G B) : programs G B :=
 exist _ (vsubst1 (proj1_sig f) (VThunk (proj1_sig x)))
   (typed_vsubst1 _ _ _ (TU B) _ _ _ (proj2_sig f) (T_Thunk _ _ _ _ _ (proj2_sig x))).
Definition stage {G B} (f:programs (TU B::G) B) n : programs G B :=
 exist _ (approximate n B (proj1_sig f)) (approximate_typed n FPL [] G B _ I (proj2_sig f)).
Lemma stage_limit G B (f:programs (TU B::G) B) : limit G B (stage f) (term_fix f).
Proof. intros C _ o;exact (finite_fix [] B (proj1_sig f) _ (proj1 contexts_compatible C) o). Qed.
Lemma next G B (f:programs (TU B::G) B) n :
 @same (observations G B) (stage f (S n)) (unfold_at f (stage f n)).
Proof.
 apply Kernel.sound,equation_rule;[exact (proj2_sig (stage f (S n)))|exact (proj2_sig (unfold_at f (stage f n)))|].
 apply internal;econstructor;[intros;apply S_Force|constructor].
Qed.
Definition proper {G B D T} (R:programs G B->programs D T->Prop) :=
 forall x x' y y',@same (observations G B) x x' -> @same (observations D T) y y' -> (R x y <-> R x' y').
Theorem fix_induction {G B D T} (R:programs G B->programs D T->Prop)
 (f:programs (TU B::G) B) (g:programs (TU T::D) T) :
 proper R -> adm R -> (forall x y,R x y -> R (unfold_at f x) (unfold_at g y)) -> R (term_fix f) (term_fix g).
Proof.
 intros Resp [Base Closed] Step;eapply Closed;[apply stage_limit|apply stage_limit|].
 intro n;induction n.
 -
   apply (Resp (stage f 0) (bottom G B) (stage g 0) (bottom D T));[apply ctx_equiv_refl;exact (proj2_sig (bottom G B))|
       apply ctx_equiv_refl;exact (proj2_sig (bottom D T))|exact Base].
 - apply (Resp _ _ _ _ (next _ _ f n) (next _ _ g n)),Step,IHn.
Qed.
Lemma equality_admissible G B : adm (@same (observations G B)).
Proof.
 split;[apply reflex|]. intros xs ys x y X Y E.
 apply (proj1 (contextual_observations_exact G B _ _ (proj2_sig x) (proj2_sig y))).
 intros C Ct o;rewrite (X C Ct o) (Y C Ct o);split;intros [n N];exists n;
 apply (proj2 (contextual_observations_exact G B _ _ (proj2_sig (xs n)) (proj2_sig (ys n))) (E n) C Ct o),N.
Qed.
Lemma public_equality_admissible G B PG PB : adm (@same (public (interface G B PG PB))).
Proof.
 apply (proj2 (transfer G G B B PG PG PB PB _ (@same (observations G B))
  (KeylessHOL.equality_square (interface G B PG PB)))),equality_admissible.
Qed.

Print Assumptions transfer.
Print Assumptions fix_induction.
Print Assumptions public_equality_admissible.
