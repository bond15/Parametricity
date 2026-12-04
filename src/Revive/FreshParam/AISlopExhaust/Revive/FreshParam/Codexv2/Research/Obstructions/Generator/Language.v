(* Internal assertion language of the generic dictionary allocator. Both
   ordinary program passes are existing, independently typed translations.
   Extrinsic typing determines the annotations of new and match. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
Import ListNotations.

Definition hV e A := typeV e (convertV A).
Definition hC e B := typeC e (convertC B).
Definition hG e G := map (typeV e) (backend G).
Fixpoint hL e t := match t with
 | LProp => LProp | LArrV A t => LArrV (hV e A) (hL e t) | LArrL t u => LArrL (hL e t) (hL e u) end.
Definition vi G A v p := lowerV (compiler_env G) v p /\ [] ∣ backend G ⊢FPLv p:convertV A.

Inductive formula (e:tyenv) (G:list vty) : ltm -> ltm -> Prop :=
| I_logvar i : formula e G (var_ltm i) (var_ltm i)
| I_loglam A p q : formula e (A::G) p q -> formula e G (LLamV A p) (LLamV (hV e A) q)
| I_logapp A p q v w : formula e G p q -> vi G A v w -> formula e G (LAppV p v) (LAppV q (value e w))
| I_predlam t p q : formula e G p q -> formula e G (LLamL t p) (LLamL (hL e t) q)
| I_predapp p q r s : formula e G p q -> formula e G r s -> formula e G (LAppL p r) (LAppL q s)
| I_eq A x a y b : vi G A x a -> vi G A y b -> formula e G (PEq A x y) (PEq (hV e A) (value e a) (value e b))
| I_imp p q r s : formula e G p q -> formula e G r s -> formula e G (PImp p r) (PImp q s)
| I_allv A p q : formula e (A::G) p q -> formula e G (PAllV A p) (PAllV (hV e A) q)
| I_allL t p q : formula e G p q -> formula e G (PAllL t p) (PAllL (hL e t) q)
| I_alltv p q : formula (liftV e) (shiftV G) p q -> formula e G (PAllTV p) (PAllTV q)
| I_alltc p q : formula (liftC e) (shiftC G) p q -> formula e G (PAllTC p) (PAllTC q)
| I_adm B C p q : formula e G p q -> formula e G (PAdm B C p) (PAdm (hC e B) (hC e C) q).

Definition proves G D H p :=
 exists K q, Forall2 (formula schematic G) H K /\ formula schematic G p q /\
             hG schematic G ⨾ map (hL schematic) D ⨾ K ⊩ q.

Lemma vtyped_image e G A v w : vi G A v w -> plenv e -> hG e G ⊢PLv value e w : hV e A.
Proof. intros [L T] E;exact (proj1 abstract_typed _ _ _ _ T
 (proj1 (lowered_ordinary _) _ _ L (basic_ordinary G)) _ E). Qed.

Lemma hV_liftV e A : hV (liftV e) (ren_vty shift id A)=ren_vty shift id (hV e A).
Proof. unfold hV;rewrite (proj1 convert_ren);apply weakenVv. Qed.
Lemma hV_liftC e A : hV (liftC e) (ren_vty id shift A)=ren_vty id shift (hV e A).
Proof. unfold hV;rewrite (proj1 convert_ren);apply weakenCv. Qed.
Lemma hL_liftV e A : hL (liftV e) (ren_lty shift id A)=ren_lty shift id (hL e A).
Proof. induction A;cbn;rewrite ?hV_liftV,?IHA,?IHA1,?IHA2;reflexivity. Qed.
Lemma hL_liftC e A : hL (liftC e) (ren_lty id shift A)=ren_lty id shift (hL e A).
Proof. induction A;cbn;rewrite ?hV_liftC,?IHA,?IHA1,?IHA2;reflexivity. Qed.

Lemma vi_total G A v : G ⊢Fv v : A -> exists w, vi G A v w.
Proof. exact (basic_value _ _ _). Qed.
Lemma pl_hL e t : plenv e -> plL (hL e t)=true.
Proof. intro H;induction t;cbn;rewrite ?Bool.andb_true_iff;try tauto;split;[apply goodV,H|exact IHt]. Qed.

Theorem formula_total G D x t : G ⨾ D ⊢ₗF x:t -> forall e, plenv e ->
  exists y, formula e G x y /\ hG e G ⨾ map (hL e) D ⊢ₗ y:hL e t.
Proof.
 induction 1;intros env E;
 repeat match goal with H:forall e:tyenv,plenv e -> exists _, _ |- _ =>
    first [lazymatch goal with |- context[PAllTV _] => specialize (H (liftV env) (plenvV _ E))
                  | |- context[PAllTC _] => specialize (H (liftC env) (plenvC _ E)) end
          | specialize (H env E)];destruct H as (? & ? & ?) end;
 repeat match goal with T : _ ⊢Fv _ : _ |- _ =>
     let p:=fresh "p" in let Hp:=fresh "Hp" in
     destruct (vi_total _ _ _ T) as (p & Hp);clear T end;
 cbn [hL hG] in *;try solve [eexists;split;[econstructor;eassumption|econstructor;eauto using vtyped_image,goodV,goodC,pl_hL]].
 - eexists;split;[constructor|constructor]. now rewrite nth_error_map,H.

 - eexists;split;[econstructor;eassumption|apply L_AllTV].
   unfold hG,shiftLV in *;rewrite <-backend_V,map_wkV in *.
   rewrite !map_map in *;erewrite map_ext with (g:=fun x=>hL (liftV env) (ren_lty shift id x))
    by (intro;symmetry;apply hL_liftV);assumption.
 - eexists;split;[econstructor;eassumption|apply L_AllTC].
   unfold hG,shiftLC in *;rewrite <-backend_C,map_wkC in *.
   rewrite !map_map in *;erewrite map_ext with (g:=fun x=>hL (liftC env) (ren_lty id shift x))
    by (intro;symmetry;apply hL_liftC);assumption.
Qed.

Lemma certificate G B m n : proves G [] [] (PEqC B m n) ->
 exists p q, component G B m p /\ component G B n q /\
   map compiled_type G ++ [abstract_generator] ⨾ [] ⨾ [] ⊩
     PEqC (compiled_result B) (comp schematic p) (comp schematic q).
Proof.
 intros (K & f & Ks & F & D);inversion Ks;subst.
 inversion F as [| | | | |? ? a ? b [L A] [R B']| | | | | | ];subst.
 inversion L;subst;inversion R;subst.
 inversion A;subst;inversion B';subst. do 2 eexists;split;[split;eassumption|].
 split;[split;eassumption|]. unfold hG,backend in D;rewrite map_app,map_map in D;exact D.
Qed.
Print Assumptions formula_total.
Print Assumptions certificate.
