From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Typing FPLSubst.
From Revive.FreshParam.Codexv2.Research.Worlds Require Import Runs Names Families Reindex Edges Endpoint Dynamic Spans Physical.
From Revive.FreshParam.codexClean2.Model Require Import Orthogonality NativeEffects Recursion Substitution.
Import ListNotations.

Definition bindings {I J:Set} (e:env I) n (f:J->I) w Γ (γ:J->nat->vl) :=
 forall x A, nth_error Γ x=Some A -> V A e n J f w (fun j=>γ j x).

Lemma bindings_cons {I J:Set} (e:env I) n (f:J->I) w Γ γ A xs :
 V A e n J f w xs -> bindings e n f w Γ γ ->
 bindings e n f w (A::Γ) (fun j=>scons (xs j) (γ j)).
Proof. intros X G [|x] B H;cbn in H;[injection H as <-;exact X|apply G,H]. Qed.

Lemma bindings_future {I J K:Set} (e:env I) n (f:J->I) w Γ γ (g:K->J) k u :
 well_formed e -> bindings e n f w Γ γ -> access n (pull n g w) k u ->
 bindings e k (compose f g) u Γ (compose γ g).
Proof. intros W G F x A H;exact (related_future _ _ _ _ (V A e) _ _ _ _ _ _ _
 (proj1 (proj1 type_spans A I e W)) (G _ _ H) F). Qed.

Lemma bindings_project {I J:Set} (e:env I) n (f:J->I) w Γ γ :
 bindings e n f w Γ γ -> bindings (project f e) n identifier w Γ γ.
Proof. intros G x A H;apply (proj1 type_project A _ _ f _ e (tracks_reflexive _ _ _ _) n J identifier w _),G,H. Qed.

Lemma bindings_shiftV {I J:Set} (e:env I) n (f:J->I) w Γ γ r :
 bindings e n f w Γ γ -> bindings (addV r e) n f w (shiftV Γ) γ.
Proof.
 intros G x A H;unfold shiftV in H;rewrite nth_error_map in H.
 destruct (nth_error Γ x) as [A'|] eqn:E;[|discriminate];injection H as <-.
 apply (proj1 ren_types _ _ _ _ _ _ (drop_v I e r) n J f w _),G,E.
Qed.
Lemma bindings_shiftC {I J:Set} (e:env I) n (f:J->I) w Γ γ r :
 bindings e n f w Γ γ -> bindings (addC r e) n f w (shiftC Γ) γ.
Proof.
 intros G x A H;unfold shiftC in H;rewrite nth_error_map in H.
 destruct (nth_error Γ x) as [A'|] eqn:E;[|discriminate];injection H as <-.
 apply (proj1 ren_types _ _ _ _ _ _ (drop_c I e r) n J f w _),G,E.
Qed.

(* The first index selects the program to run. The second supplies
   type relations. Keeping them independent permits heterogeneous type
   arguments at every universal, including under the binders of a context. *)
Definition open_v {Z:Set} Γ (vs:Z->vl) A :=
 forall (I J:Set) (d:J->Z) (e:env I) n (f:J->I) w α β γ,
 well_formed e -> bindings e n f w Γ γ ->
 V A e n J f w (fun j=>subst_vl (α j) (β j) (γ j) (vs(d j))).
Definition open_c {Z:Set} Γ (ms:Z->cm) B :=
 forall (I J:Set) (d:J->Z) (e:env I) n (f:J->I) w α β γ,
 well_formed e -> bindings e n f w Γ γ ->
 C B e n J f w (fun j=>subst_cm (α j) (β j) (γ j) (ms(d j))).

Section compatibility.
Context {Z:Set}.
Implicit Types v a b : Z->vl.
Implicit Types m p q : Z->cm.
Lemma variable Γ i A : nth_error Γ i=Some A -> @open_v Z Γ (fun _=>var_vl i) A.
Proof. intros H I J d e n f w α β γ W G;apply G,H. Qed.
Lemma true_value Γ : @open_v Z Γ (fun _=>VTru) TBool.
Proof. intros I J d e n f w α β γ W G;exists true;reflexivity. Qed.
Lemma false_value Γ : @open_v Z Γ (fun _=>VFls) TBool.
Proof. intros I J d e n f w α β γ W G;exists false;reflexivity. Qed.
Lemma pair_value Γ a b A B :
 open_v Γ a A -> open_v Γ b B -> open_v Γ (fun z=>VPair (a z)(b z)) (TProd A B).
Proof.
 intros Ha Hb I J d e n f w α β γ W G.
 exists (fun j=>subst_vl (α j) (β j) (γ j) (a(d j))),
   (fun j=>subst_vl (α j) (β j) (γ j) (b(d j))).
 split;[reflexivity|split;[apply Ha|apply Hb];assumption].
Qed.
Lemma thunk_value Γ m B : open_c Γ m B -> open_v Γ (fun z=>VThunk(m z)) (TU B).
Proof.
 intros M I J d e n f w α β γ W G. exists (fun j=>subst_cm (α j)(β j)(γ j)(m(d j))).
 split;[reflexivity|apply M;assumption].
Qed.
Lemma inject_value Γ a b A : open_v Γ a (TCase A) -> open_v Γ b A ->
 open_v Γ (fun z=>VInj(a z)(b z)) TOSum.
Proof.
 intros K X I J d e n f w α β γ W G. exact (dynamic_intro I (V A e) (proj1 type_spans A I e W)
 n J f w _ _ (K I J d e n f w α β γ W G) (X I J d e n f w α β γ W G)).
Qed.

Lemma force_comp Γ v B : open_v Γ v (TU B) -> open_c Γ (fun z=>Force(v z)) B.
Proof.
 intros T I J d e n f w α β γ W G. destruct (T I J d e n f w α β γ W G) as (ms & Vals & H).
 eapply (pure_expansion (C B e) n f w _ ms (proj1 (proj2 type_spans B I e W)) (type_closed B I e W)).
 - intros h j;cbn [subst_cm];rewrite Vals;constructor.
 - reflexivity.
 - exact H.
Qed.

Lemma lam_comp Γ m A B : open_c (A::Γ) m B -> open_c Γ (fun z=>Lam A (m z)) (TArr A B).
Proof.
 intros Body I J d e n f w α β γ W G K g k u F xs X.
 set (ys:=fun i=>subst_cm (α(g i)) (β(g i)) (scons (xs i)(γ(g i))) (m(d(g i)))).
 eapply (pure_expansion (C B e) k (compose f g) u _ ys (proj1 (proj2 type_spans B I e W)) (type_closed B I e W)).
 - intros h i;unfold ys,compose;cbn [subst_cm];rewrite <-sub_vl1;constructor.
 - reflexivity.
 - apply Body;[exact W|]. apply bindings_cons;[exact X|exact (bindings_future _ _ _ _ _ _ _ _ _ W G F)].
Qed.

Lemma app_comp Γ m v A B : open_c Γ m (TArr A B) -> open_v Γ v A ->
 open_c Γ (fun z=>App(m z)(v z)) B.
Proof.
 intros Fun Arg I J d e n f w α β γ W G.
 pose proof (Fun I J d e n f w α β γ W G) as H;apply now in H.
 exact (H _ (Arg I J d e n f w α β γ W G)).
Qed.

Lemma allV_comp Γ m B : open_c (shiftV Γ) m B -> open_c Γ (fun z=>TLamV(m z)) (TAllV B).
Proof.
 intros Body I J d e n f w α β γ W G K g k u F As r AR SR.
 set (e':=addV r (project (compose f g) e)).
 assert (W':well_formed e') by (apply addV_wf;[exact SR|apply project_wf,W]).
 set (ys:=fun i=>subst_cm (scons (As i)(α(g i))) (β(g i)) (γ(g i)) (m(d(g i)))).
 eapply (pure_expansion (C B e') k identifier u _ ys (proj1 (proj2 type_spans B K e' W')) (type_closed B K e' W')).
 - intros h i;unfold ys,compose;cbn [subst_cm];rewrite <-sub_tyV;constructor.
 - reflexivity.
 - apply Body;[exact W'|apply bindings_shiftV,bindings_project;exact (bindings_future _ _ _ _ _ _ _ _ _ W G F)].
Qed.
Lemma allC_comp Γ m B : open_c (shiftC Γ) m B -> open_c Γ (fun z=>TLamC(m z)) (TAllC B).
Proof.
 intros Body I J d e n f w α β γ W G K g k u F As r AR [SR CR].
 set (e':=addC r (project (compose f g) e)).
 assert (W':well_formed e') by (apply addC_wf;[exact SR|exact CR|apply project_wf,W]).
 set (ys:=fun i=>subst_cm (α(g i)) (scons (As i)(β(g i))) (γ(g i)) (m(d(g i)))).
 eapply (pure_expansion (C B e') k identifier u _ ys (proj1 (proj2 type_spans B K e' W')) (type_closed B K e' W')).
 - intros h i;unfold ys,compose;cbn [subst_cm];rewrite <-sub_tyC;constructor.
 - reflexivity.
 - apply Body;[exact W'|apply bindings_shiftC,bindings_project;exact (bindings_future _ _ _ _ _ _ _ _ _ W G F)].
Qed.

Lemma projects_V (I J:Set) (e:env I) (f:J->I) r :
 tracks f (addV (along f r) (project f e)) (addV r e).
Proof. split;[intros [|x]|intros x];red;reflexivity. Qed.
Lemma projects_C (I J:Set) (e:env I) (f:J->I) r :
 tracks f (addC (along f r) (project f e)) (addC r e).
Proof. split;[intros x|intros [|x]];red;reflexivity. Qed.
Lemma instV_comp Γ m B A : open_c Γ m (TAllV B) -> open_c Γ (fun z=>TAppV(m z) A) (vinst B A).
Proof.
 intros Fun I J d e n f w α β γ W G. pose proof (Fun I J d e n f w α β γ W G) as H;apply now in H.
 set (r:=V A e). pose proof (span_along I J f _ r (proj1 type_spans A I e W)) as SP.
 specialize (H (fun i=>subst_vty (α i)(β i) A) (along f r) (proj1 SP) SP).
 apply (value_inst B A I e n J f w _).
 exact (proj1 (proj2 type_project B I J f _ _ (projects_V I J e f r) n J identifier w _) H).
Qed.
Lemma instC_comp Γ m B A : open_c Γ m (TAllC B) -> open_c Γ (fun z=>TAppC(m z) A) (cinst B A).
Proof.
 intros Fun I J d e n f w α β γ W G. pose proof (Fun I J d e n f w α β γ W G) as H;apply now in H.
 set (r:=C A e). pose proof (span_along I J f _ r (proj2 type_spans A I e W)) as SP.
 specialize (H (fun i=>subst_cty (α i)(β i) A) (along f r) (proj1 SP)
   (conj SP (closed_along f r (type_closed A I e W)))).
 apply (comp_inst B A I e n J f w _).
 exact (proj1 (proj2 type_project B I J f _ _ (projects_C I J e f r) n J identifier w _) H).
Qed.

Lemma recB_comp Γ v p q B : open_v Γ v TBool -> open_c Γ p B -> open_c Γ q B ->
 open_c Γ (fun z=>RecB(v z)(p z)(q z)) B.
Proof.
 intros Val P Q I J d e n f w α β γ W G;destruct (Val I J d e n f w α β γ W G) as [[] H].
 all:eapply (pure_expansion (C B e) n f w _ _ (proj1 (proj2 type_spans B I e W)) (type_closed B I e W));
   [intros h i;cbn [subst_cm];rewrite H;constructor|reflexivity|].
 - apply P;assumption.
 - apply Q;assumption.
Qed.

Lemma recProd_comp Γ v m A B D : open_v Γ v (TProd A B) ->
 open_c (B::A::Γ) m D -> open_c Γ (fun z=>RecProd(v z)(m z)) D.
Proof.
 intros Val Body I J d e n f w α β γ W G;destruct (Val I J d e n f w α β γ W G) as (xs & ys & P & X & Y).
 set (rs:=fun i=>subst_cm (α i)(β i)(scons (ys i)(scons (xs i)(γ i)))(m(d i))).
 eapply (pure_expansion (C D e) n f w _ rs (proj1 (proj2 type_spans D I e W)) (type_closed D I e W)).
 - intros h i;unfold rs;cbn [subst_cm];rewrite P,<-sub_vl2;constructor.
 - reflexivity.
 - apply Body;[exact W|apply bindings_cons;[exact Y|apply bindings_cons;assumption]].
Qed.

Lemma halt_comp Γ v : open_v Γ v TBool -> open_c Γ (fun z=>Halt (v z)) TObs.
Proof.
 intros Val I J d e n f w α β γ W G K g k u F i j.
 destruct (Val I J d e n f w α β γ W G) as [b X]. unfold compose;cbn [subst_cm];rewrite !X;apply halt_agrees.
Qed.
Lemma err_comp Γ B : @open_c Z Γ (fun _=>Err) B.
Proof. intros I J d e n f w α β γ W G;exact (errors_related (C B e) n f w (type_closed _ _ _ W)). Qed.

Lemma fix_comp Γ B m : open_c (TU B::Γ) m B -> open_c Γ (fun z=>Fix B (m z)) B.
Proof.
 intros Body I J d e n f w α β γ W G. cbn [subst_cm]. eapply fix_related.
 - apply (proj1 (proj2 type_spans B I e W)).
 - apply type_closed,W.
 - intros xs X. eapply (proj1 (proj2 (proj2 type_spans B I e W)) n J f w (fun j=>
    subst_cm (α j)(β j) (scons (VThunk (xs j))(γ j))(m(d j)))).
   + intro i;symmetry;apply sub_vl1.
   + apply Body;[exact W|]. apply bindings_cons;[exists xs;auto|exact G].
Qed.
Lemma new_comp Γ A m B : open_c (TCase A::Γ) m B -> open_c Γ (fun z=>New A (m z)) B.
Proof.
 intros Body I J d e n f w α β γ W G. cbn [subst_cm]. eapply (new_related (V A e)).
 - apply type_closed,W.
 - intros K g k u F ks Keys. eapply (proj1 (proj2 (proj2 type_spans B I e W)) k K (compose f g) u (fun i=>
    subst_cm (α(g i))(β(g i)) (scons (ks i)(γ(g i)))(m(d(g i))))).
   + intro i;symmetry;apply sub_vl1.
   + apply Body;[exact W|]. apply bindings_cons;[exact Keys|exact (bindings_future _ _ _ _ _ _ _ _ _ W G F)].
Qed.
Lemma match_comp Γ a v p q A B : open_v Γ a (TCase A) -> open_v Γ v TOSum ->
 open_c (A::Γ) p B -> open_c Γ q B -> open_c Γ (fun z=>RecOSum(a z)(v z)(p z)(q z)) B.
Proof.
 intros Key Packet Yes No I J d e n f w α β γ W G. cbn [subst_cm]. eapply (match_related (V A e)).
 - apply type_closed,W.
 - exact (Key I J d e n f w α β γ W G).
 - exact (Packet I J d e n f w α β γ W G).
 - intros K g k u F xs X. eapply (proj1 (proj2 (proj2 type_spans B I e W)) k K (compose f g) u (fun i=>
    subst_cm (α(g i))(β(g i)) (scons (xs i)(γ(g i)))(p(d(g i))))).
   + intro i;symmetry;apply sub_vl1.
   + apply Yes;[exact W|]. apply bindings_cons;[exact X|exact (bindings_future _ _ _ _ _ _ _ _ _ W G F)].
 - apply (proj1 (proj2 type_spans B I e W)).
 - apply No;assumption.
Qed.
End compatibility.

Theorem fundamental (Z:Set) :
 (forall S Γ v A, FPL ∣ S ∣ Γ ⊢v v:A -> S=[] -> @open_v Z Γ (fun _=>v) A) /\
 (forall S Γ m B, FPL ∣ S ∣ Γ ⊢c m:B -> S=[] -> @open_c Z Γ (fun _=>m) B).
Proof.
 apply typed_ind;intros;subst;try solve [eapply variable;eassumption|apply true_value|apply false_value|
   apply pair_value;auto|apply thunk_value;auto|eapply inject_value;eauto|destruct n;discriminate|
   apply force_comp;auto|apply lam_comp;auto|eapply app_comp;eauto|apply allV_comp;auto|
   eapply instV_comp;eauto|apply allC_comp;auto|eapply instC_comp;eauto|apply recB_comp;auto|
   eapply recProd_comp;eauto|apply halt_comp;auto|apply err_comp|apply fix_comp;auto|apply new_comp;auto|
   eapply match_comp;eauto].
Qed.
Print Assumptions fundamental.
