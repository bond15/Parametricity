(* The wire may change at an interface whose representations on both sides
   agree. Under a type binder it tracks the binding of its free variables.
   This lets one region allocate keys at an abstract payload type. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived CtxEquiv Erase.
From Revive.FreshParam.codexClean2.Interaction Require Import Model.
From Revive.FreshParam.codexClean2.Target Require Import Encoding.
From Revive.FreshParam.codexClean2.Direct Require Import Dictionary Evaluation.
From Revive.FreshParam.codexClean Require Import Inclusion ObservationTests.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean2.Target Require Import Observational.
Import ListNotations PL.

(* This interpreter represents a packet by a label and its payload. The
   general dictionary interpretation supplies all remaining type clauses. *)
Definition hV P := Language.hV (Wire P).
Definition hC P := Language.hC (Wire P).
Definition hG P := Language.hG (Wire P).

Section placement.
Variables (Γ:list vty) (B:cty) (left right:cm).
Inductive value_at : vty -> list vty -> vl -> vl -> vty -> Prop :=
| place_var P G i A : nth_error G i=Some A -> value_at P G (var_vl i) (var_vl i) A
| place_true P G : value_at P G VTru VTru TBool
| place_false P G : value_at P G VFls VFls TBool
| place_pair P G v v' x x' A D : value_at P G v v' A -> value_at P G x x' D ->
    value_at P G (VPair v x) (VPair v' x') (TProd A D)
| place_thunk P G m n D : term_at P G m n D -> value_at P G (VThunk m) (VThunk n) (TU D)
| place_inj P G s t v w A : value_at P G s t (TCase A) -> value_at P G v w A ->
    value_at P G (VInj s v) (VInj t w) TOSum
| change_value P Q G v w A : hG P G=hG Q G -> hV P A=hV Q A ->
    value_at Q G v w A -> value_at P G v w A
| weaken_value P G v w A D : value_at P G v w A ->
    value_at P (D::G) (ren_vl id id shift v) (ren_vl id id shift w) A
with term_at : vty -> list vty -> cm -> cm -> cty -> Prop :=
| place_hole P : term_at P Γ left right B
| place_force P G p q D : value_at P G p q (TU D) -> term_at P G (Force p) (Force q) D
| place_lam P G A m n D : term_at P (A::G) m n D -> term_at P G (Lam A m) (Lam A n) (TArr A D)
| place_app P G A D m n x y : term_at P G m n (TArr A D) -> value_at P G x y A ->
    term_at P G (App m x) (App n y) D
| place_allv P G m n D : term_at (upV P) (shiftV G) m n D ->
    term_at P G (TLamV m) (TLamV n) (TAllV D)
| place_instv P G m n D A : term_at P G m n (TAllV D) ->
    term_at P G (TAppV m A) (TAppV n A) (vinst D A)
| place_allc P G m n D : term_at (upC P) (shiftC G) m n D ->
    term_at P G (TLamC m) (TLamC n) (TAllC D)
| place_instc P G m n D A : term_at P G m n (TAllC D) ->
    term_at P G (TAppC m A) (TAppC n A) (cinst D A)
| place_bool P G x y m n c d D : value_at P G x y TBool ->
    term_at P G m n D -> term_at P G c d D -> term_at P G (RecB x m c) (RecB y n d) D
| place_product P G v w m n A A' D : value_at P G v w (TProd A A') ->
    term_at P (A'::A::G) m n D -> term_at P G (RecProd v m) (RecProd w n) D
| place_halt P G x y : value_at P G x y TBool -> term_at P G (Halt x) (Halt y) TObs
| place_err P G D : term_at P G Err Err D
| place_fix P G D m n : term_at P (TU D::G) m n D -> term_at P G (Fix D m) (Fix D n) D
| place_new P G A D m n : hV P A=P -> term_at P (TCase A::G) m n D ->
    term_at P G (New A m) (New A n) D
| place_match P G A D s t v w m n c d : value_at P G s t (TCase A) -> value_at P G v w TOSum ->
    term_at P (A::G) m n D -> term_at P G c d D -> term_at P G (RecOSum s v m c) (RecOSum t w n d) D
| change_term P Q G m n D : hG P G=hG Q G -> hC P D=hC Q D ->
    term_at Q G m n D -> term_at P G m n D
| weaken_term P G m n D A : term_at P G m n D ->
    term_at P (A::G) (ren_cm id id shift m) (ren_cm id id shift n) D.
Scheme placed_val := Induction for value_at Sort Prop
   with placed_term := Induction for term_at Sort Prop.
Combined Scheme placed from placed_val,placed_term.

Local Notation V := (Encoding.value Dictionary.actual Dictionary.key).
Local Notation C := (Encoding.computation Dictionary.actual Dictionary.key).
Definition representsV P G v w A := rawV (hG P G) (V v) (V w) (hV P A).
Definition representsC P G m n D := rawC (hG P G) (C m) (C n) (hC P D).

Lemma carry_value G P A x y : nth_error G x=Some A -> x=y -> representsV P G (var_vl x) (var_vl y) A.
Proof. intros E <-;apply raw_var;unfold hG,Language.hG;rewrite nth_error_map,E;reflexivity. Qed.

Lemma issue G P A D m n : A=P -> rawC (Key P A::G) m n D ->
 rawC G (Encoding.fresh actual m) (Encoding.fresh actual n) D.
Proof. intros -> M;unfold Encoding.fresh,Encoding.call;eapply NativeClients.Rules.run_producer;[apply allocate_at|exact M]. Qed.

Lemma weaken_computation G A p q D : rawC G p q D -> rawC (A::G) (ren_uc shift p) (ren_uc shift q) D.
Proof. intros H ρ γ δ W env;rewrite !renSubst_uc;apply H;[exact W|].
  intros i X E;exact (env (S i) X E). Qed.

Local Lemma wire_envV P G : Language.hG (Wire (upV P)) (shiftV G) = shiftV (Language.hG (Wire P) G).
Proof. exact (hgV (Wire P) G). Qed.
Local Lemma wire_envC P G : Language.hG (Wire (upC P)) (shiftC G) = shiftC (Language.hG (Wire P) G).
Proof. exact (hgC (Wire P) G). Qed.

Lemma valid_placement : (forall P,representsC P Γ left right B) ->
 (forall P G v w A, value_at P G v w A -> representsV P G v w A) /\
 (forall P G m n D, term_at P G m n D -> representsC P G m n D).
Proof.
  intro Hhole;apply placed;unfold representsC,representsV,hG,hV,hC in *;intros;
  cbn [Encoding.value Encoding.computation Encoding.indexed_value Encoding.indexed_computation Language.hV Language.hC Language.hG] in *;
  rewrite ?hvi,?hci,?wire_envV,?wire_envC in *.
  all: try solve [apply carry_value;auto|apply raw_true|apply raw_false|eapply v_pair;eassumption
    |apply v_thunk;assumption|eapply NativeClients.Rules.emit_inj;eassumption|congruence|eapply Hhole
    |apply c_force;assumption|apply c_lam;assumption|eapply c_app;eassumption
    |apply c_tlamV;assumption|apply c_tappV;assumption|apply c_tlamC;assumption|apply c_tappC;assumption
    |apply c_recB;assumption|eapply c_recProd;eassumption|apply c_halt;assumption|apply raw_err|apply c_fix;assumption
    |eapply issue;eassumption|eapply NativeClients.Rules.emit_match;eassumption].
  all: try solve [rewrite e,e0;assumption].
  all: rewrite ?(proj1 (Encoding.rename _ _ closed_actual closed_keys)),
               ?(proj2 (Encoding.rename _ _ closed_actual closed_keys));first [eapply raw_weaken;[reflexivity|eassumption]|apply weaken_computation;assumption].
Qed.
End placement.

Local Notation C := (Encoding.computation Dictionary.actual Dictionary.key).

(* The witness depends only on the context. The computation hole can occur
   under binders; the same placement works for any two fillings. *)
Definition placed_context Γ B K := exists P, forall m n,
  term_at Γ B m n P [] (cplug K m) (cplug K n) TObs.

Lemma agreement p q : ctyped FPL [] [] p TObs -> ctyped FPL [] [] q TObs ->
  rawC [] (C p) (C q) TObs -> same_outcome p q.
Proof.
  intros Tm Tn R;apply (observations_determine_outcome _ _ Tm Tn);intro o.
  rewrite (direct_observation _ _ Tm),(direct_observation _ _ Tn).
  replace (C (observation o)) with (answer_code o) by (destruct o;reflexivity).
  exact (ground_observation _ _ R (Experiment _ service (idle 0) (exist _ _ (code_observable o)))).
Qed.
Theorem placement_transfer Γ B m n : Forall (fun A => plV A=true) Γ -> plC B=true ->
  Γ ⊢PLc m : B -> Γ ⊢PLc n : B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B m n ->
  forall K, ctx_typed FPL K Γ B -> placed_context Γ B K ->
    same_outcome (cplug K m) (cplug K n).
Proof.
  intros G T M N E K ctx [P matches]. apply agreement.
  - eapply (proj1 (plug_typed _ _ _ _ (proj2 embed_typed _ _ _ _ M)));exact ctx.
  - eapply (proj1 (plug_typed _ _ _ _ (proj2 embed_typed _ _ _ _ N)));exact ctx.
  - assert (H:forall Q,representsC Q Γ m n B).
    { intro Q;unfold representsC,hG,hC;rewrite (hGpure (Wire Q) _ G),(proj2 hpure _ (Wire Q) T).
      rewrite (proj2 (erases_source _ _) _ _ _ _ M),(proj2 (erases_source _ _) _ _ _ _ N).
      exact (equation_in_model _ _ _ _ N (soundness _ _ _ _ E)). }
    exact (proj2 (valid_placement _ _ _ _ H) _ _ _ _ _ (matches m n)).
Qed.
Print Assumptions placement_transfer.
