(* Public values are identified exactly when their native imports have the
   same observable return. Ordinary functions on this setoid are the
   predicates invariant under a change of public representative. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLRules Derived Translate CtxEquiv.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import PositiveGraph LogicalGraph GraphModel.
Import ListNotations.

Record space := Space {
 carrier : Type;
 same : carrier -> carrier -> Prop;
 reflex : forall a,same a a;
 sym : forall a b,same a b -> same b a;
 trans : forall a b c,same a b -> same b c -> same a c
}.
Arguments same {_} _ _.
Arguments reflex {_} _.
Arguments sym {_ _ _} _.
Arguments trans {_ _ _ _} _ _.
Record map (A B:space) := Map {
 run : carrier A -> carrier B;
 respects : forall x y,same x y -> same (run x) (run y)
}.
Arguments run {_ _} _ _.
Arguments respects {_ _} _ {_ _} _.
Definition function_space (A B:space) : space.
Proof.
 refine (Space (map A B) (fun f g=>forall x,same (run f x) (run g x)) _ _ _).
 - intros;apply reflex.
 - intros f g E x;exact (sym (E x)).
 - intros f g h E F x;exact (trans (E x) (F x)).
Defined.
Definition truth : space.
Proof. exact (Space Prop iff (fun _=>iff_refl _) iff_sym iff_trans). Defined.
Definition identity A : map A A := Map A A (fun x=>x) (fun _ _ E=>E).
Definition compose {A B C} (g:map B C) (f:map A B) : map A C :=
 Map A C (fun x=>run g (run f x)) (fun x y E=>respects g (respects f E)).

Record presentation := Presentation {
 ordinary : space;
 public : space;
 expose : map ordinary public;
 recover : map public ordinary;
 recover_expose : forall x,same (run recover (run expose x)) x;
 expose_recover : forall z,same (run expose (run recover z)) z
}.
Definition identical A := Presentation A A (identity A) (identity A) (fun x=>reflex x) (fun x=>reflex x).
Definition agrees S (z:carrier (public S)) (x:carrier (ordinary S)) := same z (run (expose S) x).
Theorem agreement_by_recovery S z x : agrees S z x <-> same (run (recover S) z) x.
Proof.
 split;intros E.
 - exact (trans (respects (recover S) E) (recover_expose S x)).
 - exact (trans (sym (expose_recover S z)) (respects (expose S) E)).
Qed.
Lemma exposed S x : agrees S (run (expose S) x) x.
Proof. apply reflex. Qed.
Lemma recovered S z : agrees S z (run (recover S) z).
Proof. exact (sym (expose_recover S z)). Qed.

Definition private_values (A:vty) : space.
Proof.
 refine (Space (GraphModel.carrier A) (private_equiv A) _ _ _).
 - intros [x X];apply ctx_equiv_refl,T_Ret;[exact I|exact X].
 - intros;now apply ctx_equiv_sym.
 - intros x y z E F;eapply ctx_equiv_trans;eassumption.
Defined.
Definition public_values (A:vty) (P:plV A=true) : space.
Proof.
 refine (Space (GraphModel.carrier (trV A))
   (fun z w=>@same (private_values A) (project A P z) (project A P w)) _ _ _).
 - intros;apply reflex.
 - intros z w E;exact (sym E).
 - intros x y z E F;exact (trans E F).
Defined.
Definition value_interface (A:vty) (P:plV A=true) : presentation.
Proof.
 pose (R:=Map (public_values A P) (private_values A) (project A P) (fun x y E=>E)).
 assert (J:forall x y,@same (private_values A) x y ->
             @same (public_values A P) (inject A P x) (inject A P y)).
 { intros x y E;exact (@trans (private_values A) _ _ _ (section A P x)
      (trans E (@sym (private_values A) _ _ (section A P y)))). }
 refine (Presentation (private_values A) (public_values A P)
     (Map (private_values A) (public_values A P) (inject A P) J) R (section A P) _).
 intro z;exact (section A P (project A P z)).
Defined.
Theorem agrees_at_values A P z x : agrees (value_interface A P) z x <-> value_graph A z x.
Proof. rewrite agreement_by_recovery;apply iff_sym,graph_is_projection. Qed.

Definition vary A B A' B' (pre:map A' A) (post:map B B') :
 map (function_space A B) (function_space A' B').
Proof.
 refine (Map (function_space A B) (function_space A' B') (fun f=>compose post (compose f pre)) _).
 intros f g E x;exact (respects post (E (run pre x))).
Defined.
Definition arrows (S T:presentation) : presentation.
Proof.
 refine (Presentation (function_space (ordinary S) (ordinary T)) (function_space (public S) (public T))
  (vary _ _ _ _ (recover S) (expose T))
  (vary _ _ _ _ (expose S) (recover T)) _ _).
 - intros f x;exact (trans (recover_expose T _) (respects f (recover_expose S x))).
 - intros f z;exact (trans (expose_recover T _) (respects f (expose_recover S z))).
Defined.

(* In particular, neither higher-order argument contains an ordinary key. *)
Theorem agrees_at_functions S T (F:carrier (public (arrows S T))) (f:carrier (ordinary (arrows S T))) :
 agrees (arrows S T) F f <-> forall z x,agrees S z x -> agrees T (run F z) (run f x).
Proof.
 split.
 - intros E z x Z;apply agreement_by_recovery in Z.
   exact (trans (E z) (respects (expose T) (respects f Z))).
 - intros E z;apply E,recovered.
Qed.
Fixpoint sort (t:lty) : source_sort t -> presentation :=
 match t as u return source_sort u -> presentation with
 | LProp => fun _=>identical truth
 | LArrV A t => fun P=>arrows (value_interface A (proj1 P)) (sort t (proj2 P))
 | LArrL s t => fun P=>arrows (sort s (proj1 P)) (sort t (proj2 P))
 end.

Theorem at_value_binder A P T (F:carrier (public (arrows (value_interface A P) T)))
 (f:carrier (ordinary (arrows (value_interface A P) T))) :
 agrees (arrows (value_interface A P) T) F f <->
 forall z x,value_graph A z x -> agrees T (run F z) (run f x).
Proof. rewrite agrees_at_functions;split;intros H z x E;apply H,agrees_at_values,E. Qed.
Theorem universal S (Q:carrier (public S)->Prop) (p:carrier (ordinary S)->Prop) :
 (forall z x,agrees S z x -> (Q z <-> p x)) ->
 ((forall z,Q z) <-> (forall x,p x)).
Proof.
 intros R;split;intros H a;[apply (R _ a (exposed S a))|apply (R a _ (recovered S a))];apply H.
Qed.
Theorem existential S (Q:carrier (public S)->Prop) (p:carrier (ordinary S)->Prop) :
 (forall z x,agrees S z x -> (Q z <-> p x)) ->
 ((exists z,Q z) <-> (exists x,p x)).
Proof.
 intros R;split;intros [a H].
 - exists (run (recover S) a);apply (R a _ (recovered S a)),H.
 - exists (run (expose S) a);apply (R _ a (exposed S a)),H.
Qed.
Definition invariant A (P:plV A=true) (F:GraphModel.carrier (trV A)->Prop) :=
 forall z w,private_equiv A (project A P z) (project A P w) -> (F z <-> F w).
Theorem invariant_iff_ordinary A P F :
 invariant A P F <-> exists p:map (private_values A) truth,
 forall z x,value_graph A z x -> (F z <-> run p x).
Proof.
 split.
 - intro I;pose (f:=Map (public_values A P) truth F I).
   exists (compose f (expose (value_interface A P))).
   intros z x G;exact (respects f (proj2 (agrees_at_values A P z x) G)).
 - intros [p H] z w E;pose proof (H z _ (projection_graph A P z)) as Z.
   pose proof (H w _ (projection_graph A P w)) as W.
   pose proof (respects p E) as V;change (run p (project A P z)<->run p (project A P w)) in V;tauto.
Qed.
Print Assumptions agrees_at_values.
Print Assumptions agrees_at_functions.
Print Assumptions invariant_iff_ordinary.
Print Assumptions universal.
