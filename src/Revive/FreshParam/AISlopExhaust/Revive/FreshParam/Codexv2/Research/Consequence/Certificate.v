(* Specialize the freely chosen dynamic carrier in a PL certificate. The
   emitted programs contain only ordinary operations, and type substitution
   leaves the two raw realizers intact. *)
From Stdlib Require Import List Bool.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra NativeAlgebra AlgebraContexts.
From Revive.FreshParam.Codex.ScriptReplay Require Import
  Soundness CaseTypes Emission RawTerms TypedInterface LiteralTransfer.
Import ListNotations.

Fixpoint ordinary_type A := match A with
 | TCase _ => False | TProd A B => ordinary_type A /\ ordinary_type B
 | TU B => ordinary_result B | _=>True end
with ordinary_result B := match B with
 | TArr A B => ordinary_type A /\ ordinary_result B
 | TAllV B | TAllC B => ordinary_result B | _=>True end.

Lemma converted :
 (forall A,ordinary_type (convertV A)) /\ (forall B,ordinary_result (convertC B)).
Proof.
 assert (R:forall A a b, ordinary_type A -> ordinary_type (ren_vty a b A)).
 { assert (Q:(forall A a b,ordinary_type A->ordinary_type (ren_vty a b A)) /\
             (forall B a b,ordinary_result B->ordinary_result (ren_cty a b B))).
   { apply vty_cty_ind;cbn;intros;intuition. } exact (proj1 Q). }
 apply vty_cty_ind;cbn;intros;try tauto. unfold methods,optional;cbn. intuition.
Qed.

Definition models_types e := dyn e=dynV /\ (forall i,varsV e i=var_vty i) /\
 (forall i,varsC e i=var_cty i).
Lemma binder_v e : models_types e -> models_types (liftV e).
Proof. intros (E & V & C);repeat split;cbn;[rewrite E;reflexivity|intros [|i]|intro i];
 unfold up_vty_vty,up_vty_cty,funcomp;cbn;rewrite ?V,?C;reflexivity. Qed.
Lemma binder_c e : models_types e -> models_types (liftC e).
Proof. intros (E & V & C);repeat split;cbn;[rewrite E;reflexivity|intro i|intros [|i]];
 unfold up_cty_vty,up_cty_cty,funcomp;cbn;rewrite ?V,?C;reflexivity. Qed.

Lemma realize_types :
 (forall A e, ordinary_type A -> models_types e -> typeV e A=handleV A) /\
 (forall B e, ordinary_result B -> models_types e -> typeC e B=handleC B).
Proof.
 apply vty_cty_ind;cbn;intros;try contradiction;try reflexivity;
 try solve [f_equal;intuition eauto using binder_v,binder_c];
 unfold models_types in *;intuition.
Qed.

Definition specializeD := scons dynV var_vty.
Lemma recover_types :
 (forall A,ordinary_type A -> subst_vty specializeD var_cty (typeV schematic A)=handleV A) /\
 (forall B,ordinary_result B -> subst_cty specializeD var_cty (typeC schematic B)=handleC B).
Proof.
 set (e:=TyEnv dynV var_vty var_cty).
 assert (O:out schematic e specializeD var_cty) by (repeat split;reflexivity).
 assert (Me:models_types e) by (repeat split; reflexivity).
 split;intros T H;[rewrite (proj1 output_sub _ _ _ _ _ O);exact (proj1 realize_types T e H Me)|rewrite (proj2 output_sub _ _ _ _ _ O);exact (proj2 realize_types T e H Me)].
Qed.

Lemma raw_type_substitution Γ a b x y B : rawC Γ x y B ->
 rawC (map (subst_vty a b) Γ) x y (subst_cty a b B).
Proof.
 intros R ρ γ δ W HG. apply (proj2 sem_subst B a b ρ),R.
 - split;intro i;[apply tRV_sat|split;[apply tRC_sat|apply tRC_closed]];assumption.
 - intros i A E. assert (X:nth_error (map (subst_vty a b) Γ) i=Some (subst_vty a b A)) by (rewrite nth_error_map,E;reflexivity).
   destruct (HG _ _ X) as (T & L & K);split;[apply (proj1 sem_subst A a b ρ),T|split;apply (sem_substP_V A a b);assumption].
Qed.

Lemma ordinary_emit :
 (forall x, ordinaryV x -> forall e,emitV (value e x)=emitV x) /\
 (forall m, ordinaryC m -> forall e,emitC (comp e m)=emitC m).
Proof. apply ord_ind;cbn;intros;try contradiction;intuition congruence. Qed.


Lemma valid_source_pair G B m n : Forall (fun A=>plV A=true) G -> plC B=true ->
 G ⊢PLc m:B -> G ⊢PLc n:B -> valid G [] [] (PEqC B m n) -> output G B m n.
Proof.
 intros HG HB M N D;unfold output;rewrite (source_env _ HG),(proj2 source_types _ HB),
 (proj2 source_emission _ _ _ _ M),(proj2 source_emission _ _ _ _ N).
 intros ρ γ δ W R;set (d:=fun _:nat=>existT lsem KProp False : {τ:lsk & lsem τ}).
 assert (F:GrelP (eL ρ) G γ γ) by (intros i A T;exact (proj1 (proj2 (R _ _ T)))).
 pose proof (D (eL ρ) γ d ltac:(intros i;cbn;tauto) F
 ltac:(intros [|i] τ Ht;discriminate) ltac:(intros φ [])) as H.
 apply holds_PEqC in H. destruct (tRC_sat (semC B) ρ W) as [L _].
 eapply L;[exact H|exact (proj2 fundamental _ _ _ _ N ρ γ δ W R)].
Qed.
Theorem component_valid Γ B m n p q : component Γ B m p -> component Γ B n q ->
 valid (map compiled_type Γ ++ [abstract_generator]) [] []
 (PEqC (compiled_result B) (comp schematic p) (comp schematic q)) ->
 output (backend Γ) (convertC B) p q.
Proof.
 intros [Lp Tp] [Lq Tq] D.
 assert (Op:=proj2 (lowered_ordinary _) _ _ Lp (basic_ordinary Γ)).
 assert (Oq:=proj2 (lowered_ordinary _) _ _ Lq (basic_ordinary Γ)).
 assert (P:=proj2 abstract_typed _ _ _ _ Tp Op schematic basic_pl).
 assert (Q:=proj2 abstract_typed _ _ _ _ Tq Oq schematic basic_pl).
 set (G:=map (typeV schematic) (backend Γ)).
 assert (GG:G=map compiled_type Γ ++ [abstract_generator]) by
   (unfold G,backend;rewrite map_app,map_map;reflexivity).
 assert (Gpl:Forall (fun A=>plV A=true) G).
 { apply Forall_forall. intros A H;apply in_map_iff in H as [U [<- _]]. apply (proj1 pure_type),basic_pl. }
 pose proof (valid_source_pair G (compiled_result B) _ _ Gpl (proj2 pure_type _ _ basic_pl)
                        P Q ltac:(rewrite GG;exact D)) as H.
 unfold output in *. rewrite (source_env _ Gpl),(proj2 source_types (compiled_result B) (proj2 pure_type _ _ basic_pl)),
  (proj2 ordinary_emit _ Op),(proj2 ordinary_emit _ Oq) in H.
 pose proof (raw_type_substitution _ specializeD var_cty _ _ _ H) as HR.
 unfold compiled_result in HR. rewrite (proj2 recover_types _ (proj2 converted B)) in HR.
 replace (handleG (backend Γ)) with (map (subst_vty specializeD var_cty) G);[exact HR|].
 unfold G,handleG. rewrite map_map. apply map_ext_in. intros A E. apply (proj1 recover_types).
 unfold backend in E. apply in_app_iff in E as [E|E].
 - apply in_map_iff in E as [X [<- _]];apply (proj1 converted).
 - destruct E as [<-|[]];repeat split.
Qed.

Theorem component_pair Γ B m n p q : component Γ B m p -> component Γ B n q ->
 map compiled_type Γ ++ [abstract_generator] ⨾ [] ⨾ [] ⊩
 PEqC (compiled_result B) (comp schematic p) (comp schematic q) ->
 output (backend Γ) (convertC B) p q.
Proof. intros P Q D;apply (component_valid Γ B m n p q P Q),soundness,D. Qed.
Print Assumptions component_valid.
Print Assumptions component_pair.
