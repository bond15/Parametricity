(* Two complete FPL programs with identical instructions and different type
   annotations take corresponding steps. Allocation records the annotation
   in the heap but instructions inspect only the positions of allocated names. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate OblTests PLRules.
Import ListNotations.
Inductive alikeV : vl -> vl -> Prop :=
| v_var i:alikeV (var_vl i)(var_vl i) | v_true:alikeV VTru VTru | v_false:alikeV VFls VFls
| v_pair a b x y : alikeV a x -> alikeV b y -> alikeV (VPair a b)(VPair x y)
| v_thunk m n : alikeC m n -> alikeV (VThunk m)(VThunk n)
| v_name i : alikeV(VName i)(VName i)
| v_inj a b x y : alikeV a x -> alikeV b y -> alikeV(VInj a b)(VInj x y)
with alikeC : cm -> cm -> Prop :=
| c_force v w : alikeV v w -> alikeC(Force v)(Force w)
| c_lam A A' m n : alikeC m n -> alikeC(Lam A m)(Lam A' n)
| c_app f g x y : alikeC f g -> alikeV x y -> alikeC(App f x)(App g y)
| c_tv m n : alikeC m n -> alikeC(TLamV m)(TLamV n)
| c_av m n A A' : alikeC m n -> alikeC(TAppV m A)(TAppV n A')
| c_tc m n : alikeC m n -> alikeC(TLamC m)(TLamC n)
| c_ac m n B B' : alikeC m n -> alikeC(TAppC m B)(TAppC n B')
| c_rec v w m n p q : alikeV v w -> alikeC m p -> alikeC n q -> alikeC(RecB v m n)(RecB w p q)
| c_prod v w m n : alikeV v w -> alikeC m n -> alikeC(RecProd v m)(RecProd w n)
| c_halt v w : alikeV v w -> alikeC(Halt v)(Halt w)
| c_err : alikeC Err Err | c_fix B C m n : alikeC m n -> alikeC(Fix B m)(Fix C n)
| c_new A A' m n : alikeC m n -> alikeC(New A m)(New A' n)
| c_match s t v w m n p q : alikeV s t -> alikeV v w -> alikeC m p -> alikeC n q -> alikeC(RecOSum s v m n)(RecOSum t w p q).
Scheme alike_value_ind := Induction for alikeV Sort Prop with alike_comp_ind := Induction for alikeC Sort Prop.
Combined Scheme alike_ind from alike_value_ind,alike_comp_ind.
Lemma alike_refl : (forall v, alikeV v v) /\ (forall m,alikeC m m).
Proof. apply vl_cm_ind;constructor;assumption. Qed.
Lemma alike_sym : (forall x y,alikeV x y -> alikeV y x) /\ (forall m n,alikeC m n -> alikeC n m).
Proof. apply alike_ind;constructor;assumption. Qed.
Lemma alike_ren : (forall x y, alikeV x y -> forall a b a' b' f,alikeV (ren_vl a b f x)(ren_vl a' b' f y)) /\
 (forall m n, alikeC m n -> forall a b a' b' f,alikeC(ren_cm a b f m)(ren_cm a' b' f n)).
Proof. apply alike_ind;intros;constructor;auto. Qed.
Definition point (g h:nat->vl) := forall i,alikeV (g i)(h i).
Lemma point_v g h : point g h -> point(up_vl_vl g)(up_vl_vl h).
Proof. intros H [|i];[constructor|apply (proj1 alike_ren),H]. Qed.
Lemma point_V g h : point g h -> point(up_vty_vl g)(up_vty_vl h).
Proof. intros H i;apply (proj1 alike_ren),H. Qed.
Lemma point_C g h : point g h -> point(up_cty_vl g)(up_cty_vl h).
Proof. intros H i;apply (proj1 alike_ren),H. Qed.
Lemma alike_sub : (forall x y,alikeV x y -> forall a b a' b' g h, point g h -> alikeV(subst_vl a b g x)(subst_vl a' b' h y)) /\
 (forall m n,alikeC m n -> forall a b a' b' g h,point g h -> alikeC(subst_cm a b g m)(subst_cm a' b' h n)).
Proof. apply alike_ind;intros;cbn;try constructor;eauto 4 using point_v,point_V,point_C. Qed.
Lemma sub1 m n v w : alikeC m n -> alikeV v w -> alikeC (vsubst1 m v)(vsubst1 n w).
Proof. intros;apply (proj2 alike_sub);[assumption|intros [|i];[assumption|constructor]]. Qed.
Lemma sub2 m n x y v w : alikeC m n -> alikeV x y -> alikeV v w -> alikeC (vsubst2 m x v)(vsubst2 n y w).
Proof. intros;apply (proj2 alike_sub);[assumption|intros [|[|i]];try assumption;constructor]. Qed.
Lemma subV m n A A' : alikeC m n -> alikeC(tsubstV m A)(tsubstV n A').
Proof. intro;apply (proj2 alike_sub);[assumption|constructor]. Qed.
Lemma subC m n B B' : alikeC m n -> alikeC(tsubstC m B)(tsubstC n B').
Proof. intro;apply (proj2 alike_sub);[assumption|constructor]. Qed.
Ltac invert_shape := repeat match goal with
 | H:alikeC (?k _) _ |- _ => inversion H;clear H;subst
 | H:alikeC (?k _ _) _ |- _ => inversion H;clear H;subst
 | H:alikeC (?k _ _ _) _ |- _ => inversion H;clear H;subst
 | H:alikeC (?k _ _ _ _) _ |- _ => inversion H;clear H;subst
 | H:alikeC Err _ |- _ => inversion H;clear H;subst
 | H:alikeV (?k _) _ |- _=>inversion H;clear H;subst
 | H:alikeV (?k _ _) _ |- _=>inversion H;clear H;subst
 | H:alikeV VTru _ |- _=>inversion H;clear H;subst
 | H:alikeV VFls _ |- _=>inversion H;clear H;subst end.
Lemma corresponding_step S m S' n : step S m S' n -> forall T p, length S=length T -> alikeC m p ->
 exists T' q, step T p T' q /\ length S'=length T' /\ alikeC n q.
Proof.
 induction 1;intros T p E A1;invert_shape;
 try solve [do 2 eexists;split;[econstructor;eauto|split;[exact E|eauto using sub1,sub2,subC,subV,alikeC,alikeV]]].
 { do 2 eexists;split;[apply S_New|]. rewrite !length_app,E;split;[reflexivity|apply sub1;[assumption|constructor]]. }
 all:match goal with IH:forall T p, length _=length T -> alikeC ?m p -> _, A:alikeC ?m ?p |- _ =>
 destruct (IH _ _ E A) as (T'&q&S1&Le&Rel);do 2 eexists;split;[econstructor;exact S1|split;[exact Le|constructor;assumption]] end.
Qed.
Lemma corresponding_steps S m S' n : steps S m S' n -> forall T p,length S=length T -> alikeC m p ->
 exists T' q,steps T p T' q /\ alikeC n q.
Proof.
 induction 1;intros T p E A.
 - exists T,p;split;[constructor|assumption].
 - destruct (corresponding_step _ _ _ _ H _ _ E A) as (T1&q&St&Sz&Sf).
   destruct (IHsteps _ _ Sz Sf) as (T2&r&Sts&Sh);exists T2,r;split;[econstructor;eassumption|assumption].
Qed.
Lemma context_respects m n (A:alikeC m n) :
 (forall C,alikeC(cplug C m)(cplug C n)) /\ (forall V,alikeV(vplug V m)(vplug V n)).
Proof. apply ctx_ind;cbn;intros;try assumption;constructor;try assumption;apply alike_refl. Qed.
Lemma halve L m n b : L ∣ [] ∣ [] ⊢c m:TObs -> alikeC m n -> halts m b -> halts n b.
Proof.
 intros T A [s H]. destruct (corresponding_steps _ _ _ _ H [] n eq_refl A) as (u&q&S&F).
 pose proof (steps_typed _ _ _ _ _ H _ T) as Ty. inversion Ty;subst.
 match goal with H: vtyped _ _ [] b TBool |- _=>inversion H;subst end;
 try match goal with H:nth_error [] _=Some _ |- _ => destruct n0;discriminate end;
 invert_shape;eexists;eassumption.
Qed.
Lemma err_half m n : alikeC m n -> errs m -> errs n.
Proof. intros A [s H];destruct (corresponding_steps _ _ _ _ H [] n eq_refl A) as (u&q&S&F);invert_shape;eexists;eassumption. Qed.
Theorem irrelevance L Γ B m n : L ∣ [] ∣ Γ ⊢c m:B -> L ∣ [] ∣ Γ ⊢c n:B -> alikeC m n -> ctx_equiv L Γ m n B.
Proof.
 intros TM TN A;split;[exact TM|split;[exact TN|]]. intros C K.
 pose proof (proj1 (context_respects _ _ A) C) as P;pose proof (proj2 alike_sym _ _ P) as P'.
 split;[intro b;split;apply halve with (L:=L);[exact (proj1 (plug_typed _ _ _ _ TM) _ _ _ K)|exact P|exact (proj1 (plug_typed _ _ _ _ TN) _ _ _ K)|exact P']|split;[apply err_half,P|apply err_half,P']].
Qed.
Definition interface := TAllC TObs.
Theorem native_generic Γ f B C : FPL ∣ [] ∣ Γ ⊢v f : TU interface ->
 ctx_equiv FPL Γ (TAppC (Wc interface (Force f)) B) (TAppC (Wc interface (Force f)) C) TObs.
Proof.
 intro T. assert (W:FPL ∣ [] ∣ Γ ⊢c Wc interface (Force f):interface) by (apply (proj2 W_typed);constructor;exact T).
 eapply irrelevance;[exact (T_TAppC FPL [] Γ _ TObs B I W)|exact (T_TAppC FPL [] Γ _ TObs C I W)|constructor;apply alike_refl].
Qed.
Print Assumptions native_generic.
