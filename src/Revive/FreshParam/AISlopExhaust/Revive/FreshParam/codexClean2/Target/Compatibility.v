(* A native context acts on the model by an operation preserving related
   inputs. All ordinary formers use the open compatibility lemmas of PL.
   The only additional parameter is the polymorphic generator. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived CtxEquiv Erase.
From Revive.FreshParam.codexClean2.Source Require Import Soundness.
From Revive.FreshParam.codexClean2.Target Require Export Language Encoding.
From Revive.FreshParam.codexClean2.Target Require Import Wire.
Import ListNotations.

Module Clients (O : OBSERVATIONS).
Module Rules := WireRules O.
Module PL := Rules.PL.
Import PL.

Section interpretation.
Variable allocator : vty -> uv.
Variable allowed : vty -> Prop.
Variable name : nat -> uv.
Variable W : vty.
Hypothesis under_value_binder : upV W = W.
Hypothesis under_computation_binder : upC W = W.
Hypothesis allocate : forall G A, allowed A ->
  rawC G (UForce (allocator A)) (UForce (allocator A)) (FTy (dictionary W (hV W A))).

Definition emitV := indexed_value allocator name.
Definition emitC := indexed_computation allocator name.

Lemma emit_new G A B p q : allowed A -> rawC (dictionary W (hV W A)::G) p q B ->
  rawC G (fresh (allocator A) p) (fresh (allocator A) q) B.
Proof. intros at_site K; unfold fresh, Encoding.call; eapply Rules.run_producer; [apply allocate,at_site|exact K]. Qed.
Local Ltac split_sites :=
  cbn [sitesV sitesC] in *; repeat rewrite Forall_app in *;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : Forall _ (_ :: _) |- _ => inversion H; subst; clear H
  end.
Definition input G A x y := rawV (hG W G) (emitV x) (emitV y) (hV W A).
Definition output G B m n := rawC (hG W G) (emitC m) (emitC n) (hC W B).
Lemma input_var G i A : nth_error G i=Some A -> input G A (var_vl i) (var_vl i).
Proof. intro E;apply raw_var;unfold hG;now rewrite nth_error_map,E. Qed.
Local Lemma envV G : hG W (shiftV G) = shiftV (hG W G).
Proof. rewrite <-hgV,under_value_binder;reflexivity. Qed.
Local Lemma envC G : hG W (shiftC G) = shiftC (hG W G).
Proof. rewrite <-hgC,under_computation_binder;reflexivity. Qed.
Lemma self :
 (forall S G x A, FPL ∣ S ∣ G ⊢v x:A -> S = [] -> Forall allowed (sitesV x) -> input G A x x) /\
 (forall S G m B, FPL ∣ S ∣ G ⊢c m:B -> S = [] -> Forall allowed (sitesC m) -> output G B m m).
Proof.
 apply typed_ind;intros;subst;split_sites;
 unfold input,output in *;cbn [emitV emitC indexed_value indexed_computation hV hC hG] in *;
 rewrite ?envV,?envC,?hvi,?hci,?under_value_binder,?under_computation_binder in *;
 repeat match goal with H : ?S = [] -> Forall allowed ?ls -> _, Hs : Forall allowed ?ls |- _ =>
   specialize (H eq_refl Hs) end.
 all: try solve [apply input_var;assumption|apply raw_true|apply raw_false|apply raw_err|eapply v_pair;eassumption|
  apply v_thunk;assumption|eapply Rules.emit_inj;eassumption|apply c_force;assumption|apply c_lam;assumption|
  eapply c_app;eassumption|apply c_tlamV;assumption|apply c_tappV;assumption|apply c_tlamC;assumption|
  apply c_tappC;assumption|apply c_recB;assumption|eapply c_recProd;eassumption|apply c_halt;assumption|
  apply c_fix;assumption|apply emit_new;assumption|eapply Rules.emit_match;eassumption].
 all: try solve [destruct n;discriminate].
Qed.

(* The same induction applies with distinct terms in the computation hole.
   In particular, the hole can occur under value or type binders. *)
Theorem context_compat Γ B m n : output Γ B m n ->
  (forall C Δ D, FPL ∣ Γ ⊢ B ⇝c C : Δ ⊢ D -> Forall allowed (sitesC (cplug C m)) ->
     output Δ D (cplug C m) (cplug C n)) /\
  (forall C Δ A, FPL ∣ Γ ⊢ B ⇝v C : Δ ⊢ A -> Forall allowed (sitesV (vplug C m)) ->
     input Δ A (vplug C m) (vplug C n)).
Proof.
  intro hole. apply ctx_typed_ind; intros; cbn [cplug vplug] in *; split_sites;
  repeat match goal with
  | T : FPL ∣ [] ∣ _ ⊢c ?t : _, S : Forall allowed (sitesC ?t) |- _ =>
    pose proof (proj2 self _ _ _ _ T eq_refl S); clear T
  | T : FPL ∣ [] ∣ _ ⊢v ?t : _, S : Forall allowed (sitesV ?t) |- _ =>
    pose proof (proj1 self _ _ _ _ T eq_refl S); clear T
  | IH : Forall allowed ?ls -> _, S : Forall allowed ?ls |- _ => specialize (IH S)
  end;
  unfold input, output in *;
  cbn [cplug vplug emitV emitC indexed_computation indexed_value hG hV hC] in *;
  rewrite ?envV, ?envC, ?hvi, ?hci, ?under_value_binder, ?under_computation_binder in *.
  all: first [assumption|apply c_force;assumption|apply c_lam;assumption|eapply c_app;eassumption
             |apply c_tlamV;assumption|apply c_tappV;assumption|apply c_tlamC;assumption
             |apply c_tappC;assumption|apply c_recB;assumption|eapply c_recProd;eassumption
             |apply c_halt;assumption|apply c_fix;assumption|eapply emit_new;eassumption
             |eapply Rules.emit_match;eassumption|eapply Rules.emit_inj;eassumption
             |apply v_pair;assumption|apply v_thunk;assumption].
Qed.

(* The implementation of the allocator is needed only by native contexts.
   At a PL interface the dictionary translation erases to the source terms. *)
Theorem clients_respect_equations Γ B m n :
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  Γ ⊢PLc m : B -> Γ ⊢PLc n : B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B m n ->
  forall K, ctx_typed FPL K Γ B -> Forall allowed (context_sites K) -> rawC [] (emitC (cplug K m)) (emitC (cplug K n)) TObs.
Proof.
  intros G T M N D K typed sites.
  assert (R : output Γ B m n).
  { unfold output, emitC. rewrite (hGpure W _ G), (proj2 hpure _ W T).
    rewrite (proj2 (indexed_erases_source _ _) _ _ _ _ M), (proj2 (indexed_erases_source _ _) _ _ _ _ N).
    exact (equation_in_model _ _ _ _ N (soundness _ _ _ _ D)). }
  apply (proj1 (context_compat _ _ _ _ R) K [] TObs typed).
  now rewrite (source_filling_sites _ _ _ _ M).
Qed.
End interpretation.
End Clients.
