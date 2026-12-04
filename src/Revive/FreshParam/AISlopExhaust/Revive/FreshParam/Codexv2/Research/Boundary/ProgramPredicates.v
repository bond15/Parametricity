(* At an open computation sort, equality of public representatives is
   exactly contextual equivalence after applying the prelim's wrapper. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLRules Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import OpenCharacterization AlgebraAdequacy.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import PublicPredicates Kernel Retraction Projection RawFixed.
Import ListNotations.

Definition programs G B := {m:cm | FPL ∣ [] ∣ G ⊢c m:B}.
Definition observations (G:list vty) (B:cty) : space.
Proof.
 refine (Space (programs G B) (fun m n=>ctx_equiv FPL G (proj1_sig m) (proj1_sig n) B) _ _ _).
 - intros [m M];apply ctx_equiv_refl,M.
 - intros m n E;apply ctx_equiv_sym,E.
 - intros m n r E F;eapply ctx_equiv_trans;eassumption.
Defined.
Section program.
Context (G:list vty) (B:cty) (PG:Forall (fun A=>plV A=true) G) (PB:plC B=true).
Local Notation old := (programs G B).
Local Notation key := (programs (List.map trV G) (trC B)).
Definition enter (m:old) : key := exist _ (Projection.expose G B (proj1_sig m))
 (expose_typed G B PG PB _ (proj2_sig m)).
Definition leave (p:key) : old := exist _ (Projection.hide G B (proj1_sig p))
 (hide_typed G B PG PB _ (proj2_sig p)).
Definition wrap (p:key) : key := exist _ (WG G B (proj1_sig p)) (WG_typed _ _ _ _ (proj2_sig p)).
Lemma section (m:old) : @same (observations G B) (leave (enter m)) m.
Proof. apply Kernel.sound,split_section;[exact PG|exact PB|exact (proj2_sig m)]. Qed.
Lemma projection (p:key) : @same (observations (List.map trV G) (trC B)) (enter (leave p)) (wrap p).
Proof. apply Kernel.sound,split_projection;[exact PG|exact PB|exact (proj2_sig p)]. Qed.
Definition public_observations : space.
Proof.
 refine (Space key (fun p q=>@same (observations G B) (leave p) (leave q)) _ _ _).
 - intros;apply reflex.
 - intros p q E;exact (sym E).
 - intros p q r E F;exact (trans E F).
Defined.
Definition interface : presentation.
Proof.
 pose (R:=Map public_observations (observations G B) leave (fun x y E=>E)).
 assert (J:forall x y,@same (observations G B) x y -> @same public_observations (enter x) (enter y)).
 { intros x y E;exact (trans (section x) (trans E (sym (section y)))). }
 refine (Presentation (observations G B) public_observations
   (Map (observations G B) public_observations enter J) R section _).
 intro p;exact (section (leave p)).
Defined.

Theorem public_equality p q : @same (public interface) p q <->
 ctx_equiv FPL (List.map trV G) (WG G B (proj1_sig p)) (WG G B (proj1_sig q)) (trC B).
Proof.
 change (@same (observations G B) (leave p) (leave q) <->
  @same (observations (List.map trV G) (trC B)) (wrap p) (wrap q)).
 pose proof (expose_fully_faithful G B PG PB _ _ (proj2_sig (leave p)) (proj2_sig (leave q))) as E.
 change (@same (observations (List.map trV G) (trC B)) (enter (leave p)) (enter (leave q)) <->
  @same (observations G B) (leave p) (leave q)) in E.
 split;intro H.
 - exact (trans (sym (projection p)) (trans (proj2 E H) (projection q))).
 - apply (proj1 E);exact (trans (projection p) (trans H (sym (projection q)))).
Qed.
Definition source (m:cm) (M:G ⊢PLc m:B) : old := exist _ m (proj2 AlgebraAdequacy.embed_typed _ _ _ _ M).
Definition translated m (M:G ⊢PLc m:B) : key := exist _ (trc m) (proj2 tr_typed _ _ _ _ M).
Theorem hat_represents m M : agrees interface (translated m M) (source m M).
Proof. apply agreement_by_recovery,hide_translation;assumption. Qed.
End program.

Definition oblivious G B PG PB (F:programs (List.map trV G) (trC B)->Prop) :=
 forall p q,@same (public (interface G B PG PB)) p q -> (F p <-> F q).
Theorem exactly_wrapper_invariant G B PG PB F :
 oblivious G B PG PB F <-> forall p q,
 ctx_equiv FPL (List.map trV G) (WG G B (proj1_sig p)) (WG G B (proj1_sig q)) (trC B) -> (F p <-> F q).
Proof. split;intros H p q E;apply H,(public_equality G B PG PB p q),E. Qed.
Theorem all_public_predicates G B PG PB p q :
 (forall F,oblivious G B PG PB F -> (F p <-> F q)) <->
 ctx_equiv FPL (List.map trV G) (WG G B (proj1_sig p)) (WG G B (proj1_sig q)) (trC B).
Proof.
 rewrite <-(public_equality G B PG PB). split.
 - intro H;pose (P:=fun z=>@same (public (interface G B PG PB)) p z).
   assert (A:oblivious G B PG PB P).
   { intros z w E;split;intro Z;[exact (trans Z E)|exact (trans Z (sym E))]. }
   exact (proj1 (H P A) (@reflex (public (interface G B PG PB)) p)).
 - intros E F R;apply R,E.
Qed.
Print Assumptions public_equality.
Print Assumptions hat_represents.
Print Assumptions all_public_predicates.
