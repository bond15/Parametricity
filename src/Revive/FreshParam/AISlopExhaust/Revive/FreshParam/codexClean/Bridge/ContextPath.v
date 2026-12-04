(* The closure environment seen at a captured hole is the initial
   substitution lifted through exactly the binders on the context path. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate PLRules.
From Revive.FreshParam.codexClean.Bridge Require Import Hoist WrapperSubst.
Import ListNotations.
Inductive binder := term | valtype | comptype.
Fixpoint cpath C : list binder := match C with
 | CHole => [] | CForce V | CHalt V | CAppR _ V | CRecB0 V _ _ | CRecProd0 V _
   | CRecOSum0 V _ _ _ | CRecOSum1 _ V _ _ => vpath V
 | CLam _ K | CFix _ K | CNew _ K | CRecOSum2 _ _ K _ => term :: cpath K
 | CAppL K _ | CTAppV K _ | CTAppC K _ | CRecB1 _ K _ | CRecB2 _ _ K | CRecOSum3 _ _ _ K => cpath K
 | CTLamV K => valtype :: cpath K | CTLamC K => comptype :: cpath K
 | CRecProd1 _ K => term :: term :: cpath K
 | CUnpack0 _ _ V _ => vpath V | CUnpack1 _ _ _ K => valtype :: term :: cpath K
 end
with vpath V : list binder := match V with
 | VCPairL V _ |VCPairR _ V |VCInjL V _ |VCInjR _ V => vpath V
 | VCThunk K => cpath K | VCPack _ _ V => vpath V end.

Definition lift_slot b ζ := match b with
 | term => Close (up_vl_vty (tv ζ)) (up_vl_cty (tc ζ)) (up_vl_vl (val ζ))
 | valtype => Close (up_vty_vty (tv ζ)) (up_vty_cty (tc ζ)) (up_vty_vl (val ζ))
 | comptype => Close (up_cty_vty (tv ζ)) (up_cty_cty (tc ζ)) (up_cty_vl (val ζ))
 end.
Fixpoint lift_path bs ζ := match bs with []=>ζ|b::bs=>lift_path bs (lift_slot b ζ) end.
Definition under_type b X := match b with
 | term=>X|valtype=>ren_vty unscoped.shift id X|comptype=>ren_vty id unscoped.shift X end.
Fixpoint frame_type bs X := match bs with []=>X|b::bs=>frame_type bs (under_type b X) end.
Definition slot_scope b n := match b with term=>S n|_=>n end.

Lemma framed L Γ B :
 (forall C Δ D, L ∣ Γ ⊢ B ⇝c C : Δ ⊢ D -> forall X,
   L ∣ Γ++[frame_type (cpath C) X] ⊢ B ⇝c C : Δ++[X] ⊢ D) /\
 (forall V Δ A, L ∣ Γ ⊢ B ⇝v V : Δ ⊢ A -> forall X,
   L ∣ Γ++[frame_type (vpath V) X] ⊢ B ⇝v V : Δ++[X] ⊢ A).
Proof.
 apply ctx_typed_ind;intros;cbn [vpath cpath frame_type under_type].
 all: try (match goal with |- _ ∣ _ ⊢ _ ⇝c CUnpack0 _ _ _ _ : _ ⊢ _ => idtac end;
           eapply CT_Unpack0; [assumption | eauto | unfold shiftV; rewrite map_app; cbn [map];
                               rewrite app_comm_cons; apply frame_comp; assumption]).
 all: repeat match goal with
 | H : _ ∣ _ ∣ _ ⊢c _ : _ |- _ => let T := fresh in pose proof (frame_comp _ _ _ [X] _ _ H) as T;clear H; revert T
 | H : _ ∣ _ ∣ _ ⊢v _ : _ |- _ => let T := fresh in pose proof (frame_value _ _ _ [X] _ _ H) as T;clear H; revert T
 end;intros;try solve [constructor|econstructor; first [eassumption|eauto]].
 - apply CT_TLamV. unfold shiftV;rewrite map_app;apply H.
 - apply CT_TLamC. unfold shiftC;rewrite map_app;apply H.
 - eapply CT_Unpack1; [assumption|eassumption|]. unfold shiftV;rewrite map_app;apply H.
Qed.

Definition fixes_types ζ := (forall i,tv ζ i=var_vty i) /\ (forall i,tc ζ i=var_cty i).
Definition neutral n ζ := fixes_types ζ /\ (forall i,i<n -> val ζ i=var_vl i).
Lemma neutral_lift n b ζ : neutral n ζ -> neutral (slot_scope b n) (lift_slot b ζ).
Proof.
 intros ([HT HC] & HV). destruct b;unfold neutral,fixes_types,lift_slot,slot_scope;cbn;repeat split.
 all: intros [|i];intros;unfold up_vl_vty,up_vl_cty,up_vl_vl,up_vty_vty,up_vty_cty,up_vty_vl,up_cty_vty,up_cty_cty,up_cty_vl,funcomp,scons;cbn;
   first [reflexivity|rewrite HT;reflexivity|rewrite HC;reflexivity|match goal with |- context[val ?z ?x] => rewrite (HV x ltac:(lia));reflexivity end].
Qed.
Lemma fixed_vty ζ A : fixes_types ζ -> subst_vty (tv ζ) (tc ζ) A = A.
Proof. intros [H K];apply idSubst_vty;assumption. Qed.
Lemma fixed_cty ζ B : fixes_types ζ -> subst_cty (tv ζ) (tc ζ) B = B.
Proof. intros [H K];apply idSubst_cty;assumption. Qed.
Fixpoint boundedV n x := match x with
 | var_vl i => i < n | VPair v w | VInj v w => boundedV n v /\ boundedV n w | VThunk m => boundedC n m
 | VPack _ _ v => boundedV n v | _ => True
 end
with boundedC n m := match m with
 | Force v | Halt v => boundedV n v | Lam _ m | Fix _ m | New _ m => boundedC (S n) m
 | TLamV m | TLamC m | TAppV m _ | TAppC m _ => boundedC n m
 | App m v => boundedC n m /\ boundedV n v | RecB v m k => boundedV n v /\ boundedC n m /\ boundedC n k
 | RecProd v m => boundedV n v /\ boundedC (S (S n)) m
 | RecOSum s v k a => boundedV n s /\ boundedV n v /\ boundedC (S n) k /\ boundedC n a
 | Err => True | Unpack _ _ v m => boundedV n v /\ boundedC (S n) m end.
Lemma bounded_typing L :
 (forall S Γ x A, L ∣ S ∣ Γ ⊢v x : A -> boundedV (length Γ) x) /\
 (forall S Γ m B, L ∣ S ∣ Γ ⊢c m : B -> boundedC (length Γ) m).
Proof.
 apply typed_ind; cbn; intros; unfold shiftV, shiftC in *;
 repeat match goal with H : context[length (List.map _ _)] |- _ => rewrite length_map in H end;
 try tauto.
 apply nth_error_Some. congruence.
Qed.

Lemma fixed_term :
 (forall v n ζ, boundedV n v -> neutral n ζ -> value ζ v = v) /\
 (forall m n ζ, boundedC n m -> neutral n ζ -> comp ζ m = m).
Proof.
 apply vl_cm_ind;intros;cbn [boundedV boundedC] in *;
 repeat match goal with H : _ /\ _ |- _ => destruct H as [? ?] end.
 all: try solve [match goal with H : neutral _ _ |- _ => apply (proj2 H);assumption end].
 all: unfold value,comp in *;cbn [subst_cm subst_vl];f_equal;
    first [eapply fixed_vty; eassumption|eapply fixed_cty;eassumption|reflexivity|
    eauto 6 using neutral_lift].
 all: match goal with G : neutral ?k ?z |- _ => 
   first [apply fixed_vty;exact (proj1 G)|apply fixed_cty;exact (proj1 G)|
    exact (fixed_vty (lift_slot valtype z) _ (proj1 (neutral_lift _ valtype _ G)))|
    match goal with IH : forall n ζ, _ -> _ -> _ = _ |- _ =>
     first [ eapply (IH k z);[eassumption|exact G]
           | eapply (IH (S k) (lift_slot term z));[eassumption|exact (neutral_lift _ term _ G)]
           | eapply (IH (S k) (lift_slot term (lift_slot valtype z)));[eassumption|exact (neutral_lift _ term _ (neutral_lift _ valtype _ G))]
           | eapply (IH k (lift_slot valtype z));[eassumption|exact (neutral_lift _ valtype _ G)]
           | eapply (IH k (lift_slot comptype z));[eassumption|exact (neutral_lift _ comptype _ G)]
           | eapply (IH (S (S k)) (lift_slot term (lift_slot term z)));[eassumption|exact (neutral_lift _ term _ (neutral_lift _ term _ G))] ] end] end.
Qed.
Lemma typed_neutral L S Γ ζ :
 neutral (length Γ) ζ ->
 (forall v A, L ∣ S ∣ Γ ⊢v v : A -> value ζ v=v) /\
 (forall m B, L ∣ S ∣ Γ ⊢c m : B -> comp ζ m=m).
Proof.
 intros H. split;intros;[eapply (proj1 fixed_term);[eapply (proj1 (bounded_typing L));eassumption|exact H]|
 eapply (proj2 fixed_term);[eapply (proj2 (bounded_typing L));eassumption|exact H]].
Qed.

(* the body of unpack, under its type and term binders *)
Lemma typed_neutral_ex L S Γ A m B z : L ∣ S ∣ A :: shiftV Γ ⊢c m : B -> neutral (length Γ) z ->
  comp (lift_slot term (lift_slot valtype z)) m = m.
Proof.
  intros HT G.
  assert (G' : neutral (length (A :: shiftV Γ)) (lift_slot term (lift_slot valtype z))).
  { cbn [length]. unfold shiftV. rewrite length_map. exact (neutral_lift _ term _ (neutral_lift _ valtype _ G)). }
  exact (proj2 (typed_neutral L S (A :: shiftV Γ) _ G') m B HT).
Qed.

Lemma plugging L Γ B M :
 (forall C Δ D, L ∣ Γ ⊢ B ⇝c C : Δ ⊢ D -> forall ζ, neutral (length Δ) ζ ->
   comp ζ (cplug C M) = cplug C (comp (lift_path (cpath C) ζ) M)) /\
 (forall V Δ A, L ∣ Γ ⊢ B ⇝v V : Δ ⊢ A -> forall ζ, neutral (length Δ) ζ ->
   value ζ (vplug V M) = vplug V (comp (lift_path (vpath V) ζ) M)).
Proof.
 apply ctx_typed_ind;intros; cbn [cplug vplug cpath vpath lift_path].
 all: unfold comp,value in *;cbn [subst_cm subst_vl];f_equal;try solve [reflexivity].
 all: unfold shiftV,shiftC in *; repeat match goal with H : context[length (List.map _ _)] |- _ => rewrite length_map in H end.
 all: match goal with G : neutral ?n ?z |- _ =>
   first [apply fixed_vty;exact (proj1 G) | apply fixed_cty;exact (proj1 G) |
    exact (fixed_vty (lift_slot valtype z) _ (proj1 (neutral_lift _ valtype _ G))) |
    match goal with IH : forall z, neutral _ z -> _ = _ |- _ =>
      first [exact (IH z G)|exact (IH (lift_slot term z) (neutral_lift _ term _ G))|
       exact (IH (lift_slot term (lift_slot valtype z)) (neutral_lift _ term _ (neutral_lift _ valtype _ G)))|
       exact (IH (lift_slot term (lift_slot valtype z))
                ltac:(cbn [length]; rewrite length_map; exact (neutral_lift _ term _ (neutral_lift _ valtype _ G))))|
       exact (IH (lift_slot valtype z) (neutral_lift _ valtype _ G))|
       exact (IH (lift_slot comptype z) (neutral_lift _ comptype _ G))|
       exact (IH (lift_slot term (lift_slot term z)) (neutral_lift _ term _ (neutral_lift _ term _ G)))] end |
    match goal with HT : ?L ∣ ?S ∣ ?Δ ⊢v ?v : ?A |- _ => exact (proj1 (typed_neutral L S Δ z G) v A HT) end |
    match goal with HT : ?L ∣ ?S ∣ ?A :: List.map (ren_vty unscoped.shift id) ?Δ ⊢c ?m : ?B |- _ =>
      exact (typed_neutral_ex L S Δ A m B z HT G) end |
    match goal with HT : ?L ∣ ?S ∣ ?Δ ⊢c ?m : ?B |- _ =>
      first [exact (proj2 (typed_neutral L S Δ z G) m B HT)|
             exact (proj2 (typed_neutral L S Δ _ (neutral_lift _ term _ G)) m B HT)|
             exact (proj2 (typed_neutral L S Δ _ (neutral_lift _ term _ (neutral_lift _ valtype _ G))) m B HT)|
             exact (proj2 (typed_neutral L S Δ _ (neutral_lift _ term _ (neutral_lift _ term _ G))) m B HT)] end] end.
Qed.
Print Assumptions plugging.
