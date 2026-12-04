(* Operations needed for the computation-relation formation rule.
   Intersections may quantify over arbitrary index sets. Precomposition
   uses typed native evaluation frames and preserves both exceptional and
   divergent behaviour. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLRules Translate CtxEquiv.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codex.Bridge Require Import Stacks WrapperSubst.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import PublicPredicates ProgramPredicates Kernel.
From Revive.FreshParam.Codexv2.Research.Fibres Require Import Admissibility Strictness.
Import ListNotations.
Definition err G B : programs G B := exist _ Err (T_Err FPL [] G B I).
Definition on_programs {G D:list vty} {B T:cty} (R:cm->cm->Prop) (x:programs G B) (y:programs D T) :=
 R (proj1_sig x) (proj1_sig y).
Record computation_relation G B D T (R:cm->cm->Prop) : Prop := {
 extent : proper (@on_programs G D B T R);
 error : R Err Err;
 admissible : adm (@on_programs G D B T R)
}.
Lemma same_result G B : computation_relation G B G B (fun m n=>ctx_equiv FPL G m n B).
Proof.
 constructor.
 - intros x u y v E F;change (same x y <-> same u v);split;intros I;[exact (trans (sym E) (trans I F))|exact (trans E (trans I (sym F)))].
 - apply ctx_equiv_refl,T_Err;exact I.
 - apply equality_admissible.
Qed.
Lemma intersections G B D T {I:Type} (Rs:I->cm->cm->Prop) :
 (forall i,computation_relation G B D T (Rs i)) -> computation_relation G B D T (fun m n=>forall i,Rs i m n).
Proof.
 intro F;constructor.
 - intros x x' y y' X Y;split;intros H i;apply (extent _ _ _ _ _ (F i) _ _ _ _ X Y),H.
 - intro i;apply (error _ _ _ _ _ (F i)).
 - split.
   + intro i;apply (proj1 (admissible _ _ _ _ _ (F i))).
   + intros xs ys x y X Y E i;eapply (proj2 (admissible _ _ _ _ _ (F i)));[exact X|exact Y|intro n;apply (E n)].
Qed.
Lemma guard G B D T (P:Prop) R : (P->computation_relation G B D T R) ->
 computation_relation G B D T (fun m n=>P -> R m n).
Proof. intro E;exact (intersections _ _ _ _ (fun _:P=>R) E). Qed.

Record frame G B D T := Frame {
 body:cctx; accepted:FPL ∣ G ⊢ B ⇝c body:D ⊢ T;
 diverges:forall m,open_cycle m -> open_cycle (cplug body m);
 raises:pure_steps (cplug body Err) Err
}.
Arguments body {_ _ _ _} _.
Arguments accepted {_ _ _ _} _.
Arguments diverges {_ _ _ _} _ {_} _.
Arguments raises {_ _ _ _} _.
Definition run {G B D T} (k:frame G B D T) (m:programs G B) : programs D T :=
 exist _ (cplug (body k) (proj1_sig m)) (proj1 (plug_typed _ _ _ _ (proj2_sig m)) _ _ _ (accepted k)).
Lemma runs_limit {G B D T} (k:frame G B D T) xs x : limit G B xs x ->
 limit D T (fun i=>run k (xs i)) (run k x).
Proof.
 intros X C Ct o;pose proof (X (ccomp C (body k)) (proj1 (comp_typed _ _ _ _ _ _ (accepted k)) _ _ _ Ct) o) as E.
 change (reached [] (cplug C (cplug (body k) (proj1_sig x))) o <-> exists i,reached [] (cplug C (cplug (body k) (proj1_sig (xs i)))) o).
 rewrite -(proj1 (plug_comp (body k) (proj1_sig x)) C).
 split;intros H;[apply E in H as [i H];exists i;now rewrite <-(proj1 (plug_comp (body k) (proj1_sig (xs i))) C)|
 destruct H as [i H];apply E;exists i;now rewrite (proj1 (plug_comp (body k) (proj1_sig (xs i))) C)].
Qed.
Lemma run_bottom {G B D T} (k:frame G B D T) :
 @same (observations D T) (run k (bottom G B)) (bottom D T).
Proof. apply same_loop;[exact (proj2_sig (run k (bottom G B)))|exact (proj2_sig (bottom D T))|apply diverges,loop_cycle|apply loop_cycle]. Qed.
Lemma run_error {G B D T} (k:frame G B D T) :
 @same (observations D T) (run k (err G B)) (err D T).
Proof. apply Kernel.sound,equation_rule;[exact (proj2_sig (run k (err G B)))|exact (proj2_sig (err D T))|apply internal,raises]. Qed.
Lemma run_equal {G B D T} (k:frame G B D T) x y :
 @same (observations G B) x y -> @same (observations D T) (run k x) (run k y).
Proof. intro E;eapply ctx_equiv_cong;[exact E|apply accepted]. Qed.
Lemma pull {G B D T H C K A} (k:frame G B D T) (l:frame H C K A) R :
 computation_relation D T K A R -> computation_relation G B H C (fun m n=>R (cplug (body k) m) (cplug (body l) n)).
Proof.
 intros [P E [Bot Closed]];constructor.
 - intros x x' y y' X Y;exact (P _ _ _ _ (run_equal k _ _ X) (run_equal l _ _ Y)).
 - exact (proj2 (P _ _ _ _ (run_error k) (run_error l)) E).
 - split;[exact (proj2 (P _ _ _ _ (run_bottom k) (run_bottom l)) Bot)|].
   intros xs ys x y X Y S;exact (Closed _ _ _ _ (runs_limit k _ _ X) (runs_limit l _ _ Y) S).
Qed.
Definition argument G A B v (V:FPL ∣ [] ∣ G ⊢v v:A) : frame G (TArr A B) G B.
Proof.
 refine (Frame _ _ _ _ (CAppL CHole v) _ (fun m=>argument_cycle m v) _).
 - eapply CT_AppL;[constructor|exact V].
 - econstructor;[intros;apply S_ErrApp|constructor].
Defined.
Definition vtype G B A : frame G (TAllV B) G (vinst B A).
Proof.
 refine (Frame _ _ _ _ (CTAppV CHole A) _ (fun m=>vtype_cycle m A) _).
 - eapply CT_TAppV;[exact I|constructor].
 - econstructor;[intros;apply S_ErrAppV|constructor].
Defined.
Definition ctype G B C : frame G (TAllC B) G (cinst B C).
Proof.
 refine (Frame _ _ _ _ (CTAppC CHole C) _ (fun m=>ctype_cycle m C) _).
 - eapply CT_TAppC;[exact I|constructor].
 - econstructor;[intros;apply S_ErrAppC|constructor].
Defined.
Print Assumptions intersections.
Print Assumptions pull.
