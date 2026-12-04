(* The generic allocator is conservative on pure syntax, up to weakening by
   the fresh carrier and the allocator variable. *)
From Stdlib Require Import List Bool.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Weakening RelationRenaming ProofRenaming.
Import ListNotations.

Definition pureG G := forall i A,nth_error G i=Some A -> plV A=true.
Lemma pure_cons G A : plV A=true -> pureG G -> pureG (A::G).
Proof. intros T H [|i] B E;[injection E as <-;exact T|eapply H,E]. Qed.
Lemma pure_map G a b : pureG G -> pureG (map (ren_vty a b) G).
Proof. intros H i A;rewrite nth_error_map;destruct (nth_error G i) eqn:E;[|discriminate].
 intros [= <-];rewrite (proj1 pl_ren);eapply H,E. Qed.
Lemma pure_vi B A : plC B=true -> plV A=true -> plC (vinst B A)=true.
Proof. intros HB HA;apply (proj2 pl_subst);[split;intros [|i];trivial|exact HB]. Qed.
Lemma pure_ci B A : plC B=true -> plC A=true -> plC (cinst B A)=true.
Proof. intros HB HA;apply (proj2 pl_subst);[split;intros [|i];trivial|exact HB]. Qed.
Lemma type_of_source :
 (forall S G v A,PL ∣ S ∣ G ⊢v v:A -> pureG G -> plV A=true) /\
 (forall S G m B,PL ∣ S ∣ G ⊢c m:B -> pureG G -> plC B=true).
Proof.
 apply typed_ind;cbn [okV okC plV plC];intros;try discriminate;try reflexivity;
 rewrite ?andb_true_iff in *;unfold shiftV,shiftC in *;
 try solve [auto 5 using pure_cons,pure_map,pure_vi,pure_ci];try tauto.
 - eauto.
 - destruct (H H1) as [L R];apply H0,pure_cons;[exact R|now apply pure_cons].
Qed.

Lemma convert_literal :
 (forall A,plV A=true -> convertV A=A) /\ (forall B,plC B=true -> convertC B=B).
Proof. apply vty_cty_ind;cbn;intros;try discriminate;rewrite ?andb_true_iff in *;f_equal;tauto. Qed.
Definition represents e a b := (forall i,varsV e i=var_vty (a i)) /\ (forall i,varsC e i=var_cty (b i)).
Lemma rep_V e a b : represents e a b -> represents (liftV e) (up_ren a) b.
Proof. intros [V C];split;[intros [|i]|intro i];unfold liftV;cbn [varsV varsC up_ren];
 unfold up_vty_vty,up_vty_cty,funcomp,scons;cbn;rewrite ?V,?C;reflexivity. Qed.
Lemma rep_C e a b : represents e a b -> represents (liftC e) a (up_ren b).
Proof. intros [V C];split;[intro i|intros [|i]];unfold liftC;cbn [varsV varsC up_ren];
 unfold up_cty_vty,up_cty_cty,funcomp,scons;cbn;rewrite ?V,?C;reflexivity. Qed.
Lemma ordinary_types :
 (forall A,plV A=true -> forall e a b, represents e a b -> typeV e A=ren_vty a b A) /\
 (forall B,plC B=true -> forall e a b, represents e a b -> typeC e B=ren_cty a b B).
Proof.
 apply vty_cty_ind;cbn [plV plC typeV typeC ren_cty ren_vty];intros;try discriminate;
 rewrite ?andb_true_iff in *;try reflexivity;try solve [apply H0|apply H|destruct H;auto].
 all: try match goal with H:_ /\ _ |- _ => destruct H end;try solve [f_equal;eauto 5 using rep_V,rep_C].
Qed.
Lemma ordinary_hV e a b A : represents e a b -> plV A=true -> hV e A=ren_vty a b A.
Proof. intros E T;unfold hV;rewrite (proj1 convert_literal _ T);now apply (proj1 ordinary_types). Qed.
Lemma ordinary_hC e a b B : represents e a b -> plC B=true -> hC e B=ren_cty a b B.
Proof. intros E T;unfold hC;rewrite (proj2 convert_literal _ T);now apply (proj2 ordinary_types). Qed.
Lemma ordinary_hL e a b t : represents e a b -> plL t=true -> hL e t=ren_lty a b t.
Proof. intro E;induction t;cbn;rewrite ?andb_true_iff;intros;try match goal with H:_ /\ _ |- _ => destruct H end;f_equal;eauto using ordinary_hV. Qed.

Lemma lower_literal :
 (forall S G v A,PL ∣ S ∣ G ⊢v v:A -> forall k,lowerV k v v) /\
 (forall S G m B,PL ∣ S ∣ G ⊢c m:B -> forall k,lowerC k m m).
Proof.
 apply typed_ind;intros;try discriminate;cbn [okV okC] in *;
 try solve [constructor;auto];
 try match goal with T:plV ?A=true |- _ => replace A with (convertV A) at 2 by (apply (proj1 convert_literal);exact T) end;
 try match goal with T:plC ?A=true |- _ => replace A with (convertC A) at 2 by (apply (proj2 convert_literal);exact T) end;
 constructor;auto.
Qed.
Definition ord_val := proj1 ordinary_types.
Definition ord_comp := proj2 ordinary_types.
Lemma abstract_literal :
 (forall S G v A,PL ∣ S ∣ G ⊢v v:A -> forall e a b,represents e a b -> value e v=ren_vl a b id v) /\
 (forall S G m B,PL ∣ S ∣ G ⊢c m:B -> forall e a b,represents e a b -> comp e m=ren_cm a b id m).
Proof.
 apply typed_ind;intros;try discriminate;cbn [okV okC] in *;rewrite ?re_lam,?re_fix,?re_prod;
 cbn [value comp ren_vl ren_cm];try reflexivity;f_equal;eauto using ord_val,ord_comp,rep_V,rep_C.
Qed.
Lemma use_source :
 (forall S G v A,PL ∣ S ∣ G ⊢v v:A -> FPL ∣ S ∣ G ⊢v v:A) /\
 (forall S G m B,PL ∣ S ∣ G ⊢c m:B -> FPL ∣ S ∣ G ⊢c m:B).
Proof. apply (typed_ind PL);intros;try discriminate;econstructor;eauto;exact I. Qed.
Lemma extends_backend G K : pureG G -> extends G K -> extends G (backend K).
Proof.
 intros P E i A T;pose proof (backend_scope K _ _ (E _ _ T)) as H;rewrite (proj1 convert_literal _ (P _ _ T)) in H;exact H.
Qed.
Lemma literal_operand G K x A : G ⊢PLv x:A -> pureG G -> extends G K -> vi K A x x.
Proof.
 intros T P E;split;[apply (proj1 lower_literal _ _ _ _ T)|].
 rewrite (proj1 convert_literal _ (proj1 type_of_source _ _ _ _ T P)).
 apply (proj1 use_source), (extends_val _ _ _ _ T), extends_backend;assumption.
Qed.
Definition same {T} (G:list T) : extends G G := fun i A P=>P.

Theorem literal_formula G D p t : G ⨾ D ⊢ₗ p:t -> pureG G -> forall e a b K,
 represents e a b -> extends G K -> formula e K p (tyren a b p).
Proof.
 induction 1;intros P e0 a b K E J;
 rewrite ?tyren_lam,?tyren_llam,?tyren_allv,?tyren_allL,?tyren_alltv,?tyren_alltc,?tyren_imp,?tyren_Eq,?tyren_lapp;
 try solve [constructor;eauto using pure_cons,pure_map,extends_cons,extends_map,rep_V,rep_C];
 try match goal with H:plV ?A=true |- _ => rewrite <-(ordinary_hV e0 a b A E H) end;
 try match goal with H:plL ?A=true |- _ => rewrite <-(ordinary_hL e0 a b A E H) end;
 try solve [constructor;eauto using pure_cons,pure_map,extends_cons,extends_map,rep_V,rep_C].
 - match goal with H : _ ⊢PLv ?v:?A |- _ => rewrite <-(proj1 abstract_literal _ _ _ _ H _ _ _ E) end.
   econstructor;eauto using literal_operand.
 - match goal with H : _ ⊢PLv ?v:?A |- _ => rewrite <-(ordinary_hV _ _ _ A E (proj1 type_of_source _ _ _ _ H P)) end.
   repeat match goal with T : _ ⊢PLv ?v:?A |- context[ren_vl a b id ?v] =>
     rewrite <-(proj1 abstract_literal _ _ _ _ T _ _ _ E) end.
   constructor;eauto using literal_operand.
 - change (formula e0 K (PAdm B B' R) (PAdm (ren_cty a b B) (ren_cty a b B') (tyren a b R))).
   rewrite <-(ordinary_hC _ _ _ _ E H),<-(ordinary_hC _ _ _ _ E H0).
   constructor;eauto.
Qed.

Lemma schematic_represents : represents schematic shift id.
Proof. split;reflexivity. Qed.
Lemma pure_members G : pureG G -> Forall (fun A=>plV A=true) G.
Proof.
 intros H;apply Forall_forall;intros x P;apply In_nth_error in P as [i E];exact (H _ _ E).
Qed.
Lemma source_context G : pureG G -> hG schematic G=map (ren_vty shift id) G ++ [abstract_generator].
Proof.
 intros P;unfold hG,backend;rewrite map_app,map_map;f_equal.
 apply map_ext_in;intros A HA;apply (ordinary_hV schematic shift id _ schematic_represents);
 exact ((proj1 (Forall_forall _ _) (pure_members _ P)) _ HA).
Qed.
Lemma source_logical_context D : Forall (fun t=>plL t=true) D ->
 map (hL schematic) D=map (ren_lty shift id) D.
Proof. intros H;apply map_ext_in;intros t I;apply (ordinary_hL schematic shift id _ schematic_represents);
 exact ((proj1 (Forall_forall _ _) H) _ I). Qed.
Theorem embed G D H p : pureG G -> Forall (fun t=>plL t=true) D ->
 Forall (fun h=> G ⨾ D ⊢ₗ h:LProp) H -> G ⨾ D ⊢ₗ p:LProp ->
 G ⨾ D ⨾ H ⊩ p -> proves G D H p.
Proof.
 intros PG PD PH TP DP;exists (map (tyren shift id) H),(tyren shift id p);split.
 - clear DP;induction PH;cbn;constructor;auto.
   apply (literal_formula _ _ _ _ H PG _ _ _ _ schematic_represents (same _)).
 - split;[exact (literal_formula _ _ _ _ TP PG _ _ _ _ schematic_represents (same _))|].
   rewrite (source_context G PG),(source_logical_context _ PD).
   apply (extends_proof _ _ _ _ (rename_derivation _ _ _ _ DP shift id)),extends_tail.
Qed.
Print Assumptions embed.
