(* Native exchange of adjacent allocations, with a partial bijection
   extending only at the heads that actually execute. *)
From Stdlib Require Import List Lia PeanoNat Wf_nat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate OblTests PLRules.
From Revive.FreshParam.Codex.Ground Require Import Simulation Outcomes.
Import ListNotations.

Definition swap i := match i with 0=>1|1=>0|S(S k)=>S(S k) end.
Definition turn m := ren_cm id id swap m.
Definition world := list(nat*nat).
Definition grows (W T:world) := incl W T.
Definition valid W a b := (forall i j,In (i,j) W -> i<a /\ j<b) /\
 (forall i j k,In(i,j) W -> In(i,k) W -> j=k) /\ (forall i j k,In (i,k) W -> In(j,k) W -> i=j).
Definition add (W:world) a b := (a,b)::W.
Lemma add_valid W a b : valid W a b -> valid (add W a b) (S a) (S b).
Proof.
 intros [Bound [L R]];unfold valid,add;cbn;repeat split.
 all:intros;repeat match goal with E:_ \/ _ |- _ => destruct E as [E|E];[inversion E;subst;clear E|] end;
 try lia;try reflexivity;try solve[eapply L;eassumption|eapply R;eassumption].
 all: match goal with E:In ?p ?ls |- _ => pose proof (Bound _ _ E);lia end.
Qed.
Definition cross (W:world) a b := (S a,b)::(a,S b)::W.
Lemma cross_valid W a b : valid W a b -> valid (cross W a b) (S(S a)) (S(S b)).
Proof.
 intros [Bound [L R]];unfold valid,cross;cbn;repeat split.
 all:intros;repeat match goal with E:_ \/ _ |- _ => destruct E as [E|E];[inversion E;subst;clear E|] end;
 try lia;try reflexivity;try solve[eapply L;eassumption|eapply R;eassumption].
 all: match goal with E:In ?p ?ls |- _ => pose proof (Bound _ _ E);lia end.
Qed.
Section shape.
Variable W:world.
Inductive alikeV : vl -> vl -> Prop :=
| v_var i:alikeV (var_vl i)(var_vl i) | v_true:alikeV VTru VTru | v_false:alikeV VFls VFls
| v_pair a b x y : alikeV a x -> alikeV b y -> alikeV (VPair a b)(VPair x y)
| v_thunk m n : alikeC m n -> alikeV (VThunk m)(VThunk n)
| v_name i j : In (i,j) W -> alikeV(VName i)(VName j)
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
| c_exchange A A' B B' m n : alikeC m n -> alikeC(New A (New B m))(New B' (New A' (turn n)))
| c_match s t v w m n p q : alikeV s t -> alikeV v w -> alikeC m p -> alikeC n q -> alikeC(RecOSum s v m n)(RecOSum t w p q).
Scheme alike_value_ind := Induction for alikeV Sort Prop with alike_comp_ind := Induction for alikeC Sort Prop.
Combined Scheme alike_ind from alike_value_ind,alike_comp_ind.
End shape.
Lemma mono W T : grows W T -> (forall v w,alikeV W v w -> alikeV T v w) /\ (forall m n,alikeC W m n -> alikeC T m n).
Proof. intros H;apply (alike_ind W);intros;first [apply c_exchange;assumption|constructor;auto]. Qed.
Lemma turn_ren n a b f : ren_cm a b (upRen_vl_vl (upRen_vl_vl f)) (turn n) = turn (ren_cm a b (upRen_vl_vl (upRen_vl_vl f)) n).
Proof. unfold turn;rewrite !renRen_cm;apply extRen_cm;intros [|[|i]];reflexivity. Qed.
Lemma turn_sub n a b f :
 subst_cm a b (up_vl_vl (up_vl_vl f)) (turn n) = turn (subst_cm a b (up_vl_vl (up_vl_vl f)) n).
Proof. unfold turn;rewrite renSubst_cm,substRen_cm;apply ext_cm;intros [|[|i]];cbn;unfold funcomp;try reflexivity;
 try solve [rewrite rinstId'_vty;reflexivity|rewrite rinstId'_cty;reflexivity];rewrite !renRen_vl;apply extRen_vl;reflexivity. Qed.
Lemma alike_ren W : (forall x y, alikeV W x y -> forall a b a' b' f,alikeV W (ren_vl a b f x)(ren_vl a' b' f y)) /\
 (forall m n, alikeC W m n -> forall a b a' b' f,alikeC W (ren_cm a b f m)(ren_cm a' b' f n)).
Proof. apply (alike_ind W);intros;cbn;rewrite ?turn_ren;first [apply c_exchange;auto|constructor;auto]. Qed.
Definition point W (g h:nat->vl) := forall i,alikeV W (g i)(h i).
Lemma point_v W g h : point W g h -> point W (up_vl_vl g)(up_vl_vl h).
Proof. intros H [|i];[constructor|apply (proj1 (alike_ren W)),H]. Qed.
Lemma point_V W g h : point W g h -> point W (up_vty_vl g)(up_vty_vl h).
Proof. intros H i;apply (proj1 (alike_ren W)),H. Qed.
Lemma point_C W g h : point W g h -> point W (up_cty_vl g)(up_cty_vl h).
Proof. intros H i;apply (proj1 (alike_ren W)),H. Qed.
Lemma alike_sub W : (forall x y,alikeV W x y -> forall a b a' b' g h, point W g h -> alikeV W (subst_vl a b g x)(subst_vl a' b' h y)) /\
 (forall m n,alikeC W m n -> forall a b a' b' g h,point W g h -> alikeC W (subst_cm a b g m)(subst_cm a' b' h n)).
Proof. apply (alike_ind W);intros;cbn [subst_cm subst_vl];rewrite ?turn_sub;try solve [apply c_exchange;eauto 5 using point_v];try constructor;eauto 4 using point_v,point_V,point_C. Qed.
Lemma sub1 W m n v w : alikeC W m n -> alikeV W v w -> alikeC W (vsubst1 m v)(vsubst1 n w).
Proof. intros;apply (proj2 (alike_sub W));[assumption|intros [|i];[assumption|constructor]]. Qed.
Lemma sub2 W m n x y v w : alikeC W m n -> alikeV W x y -> alikeV W v w -> alikeC W (vsubst2 m x v)(vsubst2 n y w).
Proof. intros;apply (proj2 (alike_sub W));[assumption|intros [|[|i]];try assumption;constructor]. Qed.
Lemma subV W m n A A' : alikeC W m n -> alikeC W (tsubstV m A)(tsubstV n A').
Proof. intro;apply (proj2 (alike_sub W));[assumption|constructor]. Qed.
Lemma subC W m n B B' : alikeC W m n -> alikeC W (tsubstC m B)(tsubstC n B').
Proof. intro;apply (proj2 (alike_sub W));[assumption|constructor]. Qed.

Definition after_one W T q L m :=
 exists W' K r, grows W W' /\ steps T q K r /\
  ((valid W' (length L) (length K) /\ alikeC W' m r) \/
    exists L' m',step L m L' m' /\ valid W' (length L') (length K) /\ alikeC W' m' r).
Lemma plain W T q L m r : valid W (length L) (length T) -> step T q T r -> alikeC W m r -> after_one W T q L m.
Proof. intros V S R;exists W,T,r;repeat split;try apply incl_refl;[econstructor;[exact S|constructor]|left;auto]. Qed.
Definition preserves_step (f:cm->cm) := forall L m K n,step L m K n -> step L (f m) K (f n).
Lemma apply_steps f : preserves_step f -> forall L m K n,steps L m K n -> steps L (f m) K (f n).
Proof. intros F L m K n H;induction H;[constructor|econstructor;eauto]. Qed.
Lemma under W T q L m f g : preserves_step f -> preserves_step g ->
 (forall W',grows W W' -> forall v w,alikeC W' v w -> alikeC W' (f v)(g w)) ->
 after_one W T q L m -> after_one W T (g q) L (f m).
Proof.
 intros F G FG (W'&K&r&I&S&H). exists W',K,(g r);split;[exact I|];split;[eapply apply_steps;eassumption|].
 destruct H as [H|(K'&m'&E&V&R)].
 - left;split;[apply H|apply FG;tauto].
 - right;exists K',(f m');split;[apply F,E|];split;[exact V|apply FG;assumption].
Qed.
Definition inner m i := subst_cm (up_vl_vty var_vty) (up_vl_cty var_cty) (up_vl_vl (scons (VName i) var_vl)) m.
Lemma first L A B m : step L (New A(New B m)) (L++[A]) (New B (inner m (length L))).
Proof. pose proof (S_New L A (New B m)) as H. unfold vsubst1 in H;cbn in H;rewrite instId'_vty in H;exact H. Qed.
Lemma final_keys m i j : vsubst1 (inner m i) (VName j)=vsubst2 m (VName i) (VName j).
Proof. unfold inner,vsubst1,vsubst2;rewrite substSubst_cm;apply ext_cm;intros [|[|k]];reflexivity. Qed.
Lemma swapped_keys m i j : vsubst2 (turn m) (VName i)(VName j) = vsubst2 m (VName j)(VName i).
Proof. unfold turn,vsubst2;rewrite renSubst_cm;apply ext_cm;intros [|[|k]];reflexivity. Qed.
Lemma second L A B m : step (L++[A]) (New B (inner m (length L))) ((L++[A])++[B]) (vsubst2 m (VName (length L)) (VName (S(length L)))).
Proof. rewrite <-(final_keys m (length L)). replace (S(length L)) with (length (L++[A])) by (rewrite length_app;cbn;lia);constructor. Qed.
Lemma double_birth W L T A A' B B' m n :
 valid W (length L) (length T) -> alikeC W m n ->
 after_one W T (New B' (New A' (turn n))) (L++[A]) (vsubst1 (New B m) (VName (length L))).
Proof.
 intros V R;set (a:=length L);set (b:=length T);set (V':=cross W a b).
 assert (I:grows W V') by (unfold grows,V',cross;intros i H;right;right;exact H).
 exists V',((T++[B'])++[A']),(vsubst2 (turn n) (VName b) (VName(S b)));split;[exact I|];split.
 - econstructor;[apply first|];econstructor;[apply second|constructor].
 - right. exists ((L++[A])++[B]),(vsubst2 m (VName a)(VName(S a)));split.
   + unfold vsubst1;cbn [subst_cm];rewrite instId'_vty;apply second.
   + split;[rewrite !length_app;cbn;replace (length L+1+1) with (S(S a)) by (unfold a;lia);
            replace (length T+1+1) with (S(S b)) by (unfold b;lia);apply cross_valid,V|].
     rewrite swapped_keys;apply sub2;[apply (proj2 (mono _ _ I)),R|constructor;right;left;reflexivity|constructor;left;reflexivity].
Qed.
Ltac invert_shape := repeat match goal with
 | H:alikeC _ (?k _) _ |- _ => inversion H;clear H;subst
 | H:alikeC _ (?k _ _) _ |- _ => inversion H;clear H;subst
 | H:alikeC _ (?k _ _ _) _ |- _ => inversion H;clear H;subst
 | H:alikeC _ (?k _ _ _ _) _ |- _ => inversion H;clear H;subst
 | H:alikeC _ Err _ |- _ => inversion H;clear H;subst
 | H:alikeV _ (?k _) _ |- _=>inversion H;clear H;subst
 | H:alikeV _ (?k _ _) _ |- _=>inversion H;clear H;subst
 | H:alikeV _ VTru _ |- _=>inversion H;clear H;subst
 | H:alikeV _ VFls _ |- _=>inversion H;clear H;subst end.
Lemma one S m L r : step S m L r -> forall W T p,valid W (length S)(length T) -> alikeC W m p ->
 after_one W T p L r.
Proof.
 induction 1;intros W0 T p V0 R0;invert_shape;
 try solve [eapply plain;[exact V0|econstructor;eauto|eauto using sub1,sub2,subC,subV,alikeC,alikeV]].
 - set (W':=add W0 (length Σ) (length T)).
   assert (I:grows W0 W') by (unfold grows,W',add;intros i Hi;right;exact Hi).
   exists W',(T++[A']),(vsubst1 n (VName (length T)));split;[exact I|];split;[econstructor;[apply S_New|constructor]|].
   left;split.
   + rewrite !length_app;cbn;replace (length Σ+1) with (S(length Σ)) by lia;replace (length T+1) with (S(length T)) by lia;apply add_valid,V0.
   + apply sub1;[apply (proj2 (mono _ _ I));assumption|constructor;left;reflexivity].
 - apply double_birth;assumption.
 - match goal with H1:In (?i,?j) W0,H2:In (?i,?k) W0 |- _ => assert (j=k) by (eapply (proj1(proj2 V0));[exact H1|exact H2]);subst end.
   eapply plain;[exact V0|apply S_Match|apply sub1;assumption].
 - eapply plain;[exact V0|apply S_NoMatch|assumption]. intro E;subst.
   apply H;eapply (proj2(proj2 V0));eassumption.
 - eapply (under W0 T _ _ _ (fun m=>App m _) (fun m=>App m _)).
   + intros ? ? ? ? St;apply S_App,St.
   + intros ? ? ? ? St;apply S_App,St.
   + intros U I i j R;constructor;[exact R|eapply (proj1 (mono _ _ I));eassumption].
   + eapply IHstep;eassumption.
 - eapply (under W0 T _ _ _ (fun m=>TAppV m _) (fun m=>TAppV m _));[intros ? ? ? ? St;apply S_AppV,St|intros ? ? ? ? St;apply S_AppV,St|intros;constructor;assumption|eapply IHstep;eassumption].
 - eapply (under W0 T _ _ _ (fun m=>TAppC m _) (fun m=>TAppC m _));[intros ? ? ? ? St;apply S_AppC,St|intros ? ? ? ? St;apply S_AppC,St|intros;constructor;assumption|eapply IHstep;eassumption].
Qed.

Lemma append_steps L m T q K p : steps L m T q -> steps T q K p -> steps L m K p.
Proof. intros S;induction S;intros;[assumption|econstructor;eauto]. Qed.
Definition fixed O := forall W r,alikeC W O r -> r=O.
Lemma collect k : forall L m K O,path k L m K O -> terminal O -> fixed O ->
 forall W T r,valid W (length L)(length T) -> alikeC W m r -> exists T',steps T r T' O.
Proof.
 induction k using lt_wf_ind;intros L m K O P FO Eq W T r V R. inversion P;subst.
 - rewrite (Eq W r R);exists T;constructor.
 - match goal with E:step _ _ _ _ |- _ =>
   destruct (one _ _ _ _ E W T r V R) as (U&J&q&I&S&[Single|(J'&p'&Next&V'&R')]) end.
   + destruct Single as [V1 R1]. match goal with Q:path ?k _ _ K O |- _ =>
     destruct (H k ltac:(lia) _ _ _ _ Q FO Eq U J q V1 R1) as [T' S'] end.
     exists T';eapply append_steps;eassumption.
   + assert (P1:path 1 _ _ J' p') by (econstructor;[exact Next|constructor]).
     match goal with Q:path ?k _ _ K O |- _ => destruct (path_terminal_prefix _ _ _ _ _ P1 _ _ _ Q FO) as (j&E&Q') end.
     destruct (H j ltac:(lia) _ _ _ _ Q' FO Eq U J q V' R') as [T' S']. exists T';eapply append_steps;eassumption.
Qed.
Lemma term_refl L : (forall S Γ v A,L ∣ S ∣ Γ ⊢v v:A -> S = [] -> alikeV [] v v) /\
 (forall S Γ m B,L ∣ S ∣ Γ ⊢c m:B -> S = [] -> alikeC [] m m).
Proof.
 apply typed_ind;intros;subst;try solve [constructor;auto].
 match goal with E:nth_error [] ?i=Some _ |- _ => destruct i;discriminate end.
Qed.
Lemma context_refl L Γ B m n : alikeC [] m n ->
 (forall C G D,L ∣ Γ ⊢ B ⇝c C:G ⊢ D -> alikeC [](cplug C m)(cplug C n)) /\
 (forall C G A,L ∣ Γ ⊢ B ⇝v C:G ⊢ A -> alikeV [](vplug C m)(vplug C n)).
Proof. intro R;apply ctx_typed_ind;intros;cbn;try assumption;constructor;try assumption;
 first [eapply (proj1 (term_refl L));[eassumption|reflexivity]|eapply (proj2 (term_refl L));[eassumption|reflexivity]].
Qed.
Lemma closed_forward m n o : alikeC [] m n -> terminal o -> fixed o ->
 (exists L,steps [] m L o) -> exists K,steps [] n K o.
Proof.
 intros R T F [L S];destruct (to_path _ _ _ _ S) as [k K]. eapply (collect k);eauto.
 unfold valid;repeat split;intros;contradiction.
Qed.
Lemma outcomes m n : FPL ∣ [] ∣ [] ⊢c m:TObs -> alikeC [] m n -> (forall b,halts m b -> halts n b) /\ (errs m -> errs n).
Proof.
 intros Ty R;split.
 - intros b [K E]. pose proof (steps_typed _ _ _ _ _ E _ Ty) as At. inversion At;subst.
   match goal with B:vtyped _ _ [] b TBool |- _=> destruct (canon_bool _ _ _ B) as [-> | ->] end.
   + unfold halts; eapply closed_forward;[exact R|apply Te_Halt| |eexists;exact E]. intros W p Rel;invert_shape;reflexivity.
   + unfold halts; eapply closed_forward;[exact R|apply Te_Halt| |eexists;exact E]. intros W p Rel;invert_shape;reflexivity.
 - eapply closed_forward;[exact R|constructor|intros W p S;invert_shape;reflexivity].
Qed.
Lemma equations Γ B m n : FPL ∣ [] ∣ Γ ⊢c m:B -> FPL ∣ [] ∣ Γ ⊢c n:B ->
 alikeC [] m n -> alikeC [] n m -> ctx_equiv FPL Γ m n B.
Proof.
 intros M N H J;split;[exact M|split;[exact N|]];intros C K.
 pose proof (outcomes _ _ (proj1 (plug_typed _ _ _ _ M) _ _ _ K) (proj1 (context_refl _ _ _ _ _ H) _ _ _ K)) as [F E].
 pose proof (outcomes _ _ (proj1 (plug_typed _ _ _ _ N) _ _ _ K) (proj1 (context_refl _ _ _ _ _ J) _ _ _ K)) as [R X].
 split;[intro b;split;auto|split;auto].
Qed.
Lemma turn_turn m : turn(turn m)=m.
Proof. unfold turn;rewrite renRen_cm;rewrite <-(rinstId'_cm m) at 2;apply extRen_cm;intros [|[|k]];reflexivity. Qed.
Lemma turn_typed Γ A B m C : FPL ∣ [] ∣ A::B::Γ ⊢c m:C -> FPL ∣ [] ∣ B::A::Γ ⊢c turn m:C.
Proof.
 intro T. pose proof (proj2 (typed_ren FPL) _ _ _ _ T id id swap (B::A::Γ)) as K.
 rewrite rinstId'_cty in K;apply K;intros [|[|i]];cbn;try rewrite rinstId'_vty;try reflexivity.
 destruct (nth_error Γ i);cbn;rewrite ?rinstId'_vty;reflexivity.
Qed.
Theorem allocation_exchange Γ A B C m : FPL ∣ [] ∣ TCase B::TCase A::Γ ⊢c m:C ->
 ctx_equiv FPL Γ (New A(New B m)) (New B(New A(turn m))) C.
Proof.
 intro M;pose proof (turn_typed _ _ _ _ _ M) as N;apply equations.
 - apply T_New;[reflexivity|apply T_New;[reflexivity|exact M]].
 - apply T_New;[reflexivity|apply T_New;[reflexivity|exact N]].
 - apply c_exchange;apply (proj2 (term_refl FPL)) with (S:=[]) (Γ:=TCase B::TCase A::Γ) (B:=C);trivial.
 - rewrite <-(turn_turn m) at 2. apply c_exchange;apply (proj2 (term_refl FPL)) with (S:=[]) (Γ:=TCase A::TCase B::Γ) (B:=C);trivial.
Qed.
Print Assumptions allocation_exchange.
