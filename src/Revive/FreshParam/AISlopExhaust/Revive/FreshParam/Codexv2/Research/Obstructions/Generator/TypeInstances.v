(* The two type binders admit arbitrary native type arguments. Substituting
   them must carry the abstract packet type through the logical context. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Parametric Require Import NativeHOL.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language Reindex Marked FreshFormulas.
Import ListNotations.

Fixpoint sv a b v := match v with
 | var_vl i=>var_vl i | VTru=>VTru | VFls=>VFls | VName i=>VName i
 | VPair x y=>VPair (sv a b x) (sv a b y) | VThunk m=>VThunk (sc a b m)
 | VInj x y=>VInj (sv a b x) (sv a b y) end
with sc a b m := match m with
 | Force v=>Force (sv a b v) | Halt v=>Halt (sv a b v)
 | Lam A m=>Lam (subst_vty a b A) (sc a b m) | App m v=>App (sc a b m) (sv a b v)
 | TLamV m=>TLamV (sc (up_vty_vty a) (up_vty_cty b) m)
 | TLamC m=>TLamC (sc (up_cty_vty a) (up_cty_cty b) m)
 | TAppV m A=>TAppV (sc a b m) (subst_vty a b A) | TAppC m B=>TAppC (sc a b m) (subst_cty a b B)
 | RecB v m n=>RecB (sv a b v) (sc a b m) (sc a b n) | RecProd v m=>RecProd (sv a b v) (sc a b m)
 | Err=>Err | Fix B m=>Fix (subst_cty a b B) (sc a b m) | New A m=>New (subst_vty a b A) (sc a b m)
 | RecOSum s v m n=>RecOSum (sv a b s) (sv a b v) (sc a b m) (sc a b n) end.
Lemma sv_sc :
 (forall v a b,sv a b v=subst_vl a b var_vl v) /\
 (forall m a b,sc a b m=subst_cm a b var_vl m).
Proof.
 apply ord_ind;intros;cbn [sv sc subst_cm subst_vl];repeat match goal with H:forall a b,_=_ |- _=>rewrite H;clear H end;
 try reflexivity;f_equal;try reflexivity;apply ext_cm;intros [|[|i]];unfold up_vl_vty,up_vl_cty,funcomp;cbn;rewrite ?rinstId'_vty,?rinstId'_cty;reflexivity.
Qed.
Lemma sv_shift a b k v : sv a b (ren_vl id id k v)=ren_vl id id k (sv a b v).
Proof. rewrite !(proj1 sv_sc),renSubst_vl,substRen_vl;apply ext_vl;intros i;cbn;try reflexivity;
 first [apply rinstId'_vty|apply rinstId'_cty|symmetry;apply rinstId'_vty|symmetry;apply rinstId'_cty]. Qed.
Lemma sv_shiftV a b v :
 sv (up_vty_vty a) (up_vty_cty b) (ren_vl shift id id v)=ren_vl shift id id (sv a b v).
Proof. rewrite !(proj1 sv_sc),renSubst_vl,substRen_vl;apply ext_vl;intros i;reflexivity. Qed.
Lemma sv_shiftC a b v :
 sv (up_cty_vty a) (up_cty_cty b) (ren_vl id shift id v)=ren_vl id shift id (sv a b v).
Proof. rewrite !(proj1 sv_sc),renSubst_vl,substRen_vl;apply ext_vl;intros i;reflexivity. Qed.
Lemma pack_sub a b s v : sv a b (pack s v)=pack (sv a b s) (sv a b v).
Proof. unfold pack;cbn [sv sc];rewrite sv_shift;reflexivity. Qed.
Lemma generate_sub a b z X B m : sc a b (generate z X B m)=
 generate (sv a b z) (subst_vty a b X) (subst_cty a b B) (sc a b m).
Proof. unfold generate,bind;cbn [sv sc];rewrite methods_sub;reflexivity. Qed.
Lemma dispatch_sub a b X B s v m n : sc a b (dispatch X B s v m n)=
 dispatch (subst_vty a b X) (subst_cty a b B) (sv a b s) (sv a b v) (sc a b m) (sc a b n).
Proof. unfold dispatch,dispatch0,bind;cbn [sv sc];rewrite !sv_shift;reflexivity. Qed.

Definition translates (a:nat->vty) (b:nat->cty) u v := (forall i,convertV (a i)=u i) /\ (forall i,convertC (b i)=v i).
Lemma translates_V a b u v : translates a b u v ->
 translates (up_vty_vty a) (up_vty_cty b) (up_vty_vty u) (up_vty_cty v).
Proof. intros [A B];split;[intros [|i]|intro i];unfold up_vty_vty,up_vty_cty,funcomp,scons;cbn;
 rewrite ?(proj1 convert_ren),?(proj2 convert_ren),?A,?B;reflexivity. Qed.
Lemma translates_C a b u v : translates a b u v ->
 translates (up_cty_vty a) (up_cty_cty b) (up_cty_vty u) (up_cty_cty v).
Proof. intros [A B];split;[intro i|intros [|i]];unfold up_cty_vty,up_cty_cty,funcomp,scons;cbn;
 rewrite ?(proj1 convert_ren),?(proj2 convert_ren),?A,?B;reflexivity. Qed.
Definition supplies_types a b e f := allocator f=sv a b (allocator e) /\ forall i,token f i=sv a b (token e i).
Lemma supplies_wk a b e f : supplies_types a b e f -> supplies_types a b (wk e) (wk f).
Proof. intros [A T];unfold supplies_types,wk,rename_env;cbn;rewrite ?A;split;[|intro i;rewrite T];rewrite sv_shift;reflexivity. Qed.
Lemma supplies_V a b e f : supplies_types a b e f ->
 supplies_types (up_vty_vty a) (up_vty_cty b) (polyV e) (polyV f).
Proof. intros [A T];unfold supplies_types,polyV,rename_env;cbn;rewrite ?A;split;[|intro i;rewrite T];rewrite sv_shiftV;reflexivity. Qed.
Lemma supplies_C a b e f : supplies_types a b e f ->
 supplies_types (up_cty_vty a) (up_cty_cty b) (polyC e) (polyC f).
Proof. intros [A T];unfold supplies_types,polyC,rename_env;cbn;rewrite ?A;split;[|intro i;rewrite T];rewrite sv_shiftC;reflexivity. Qed.

Theorem lower_types k :
 (forall x y,lowerV k x y -> forall a b c d f,translates a b c d -> supplies_types c d k f ->
    lowerV f (sv a b x) (sv c d y)) /\
 (forall m n,lowerC k m n -> forall a b c d f,translates a b c d -> supplies_types c d k f ->
    lowerC f (sc a b m) (sc c d n)).
Proof.
 apply (lowering_ind (fun k x y _=>forall a b c d f,translates a b c d -> supplies_types c d k f ->
   lowerV f (sv a b x) (sv c d y)) (fun k m n _=>forall a b c d f,translates a b c d -> supplies_types c d k f ->
   lowerC f (sc a b m) (sc c d n)));
 intros;match goal with H:translates _ _ _ _ |- _=>destruct H as [TV TC] eqn:Eq;
   assert (Tr:translates _ _ _ _) by (split;[exact TV|exact TC]) end;
 rewrite ?pack_sub,?generate_sub,?dispatch_sub;cbn [sv sc];
 rewrite <-?(proj1 convert_sub _ _ _ _ _ TV TC),<-?(proj2 convert_sub _ _ _ _ _ TV TC);
 try solve [constructor;eauto using supplies_wk,supplies_V,supplies_C,translates_V,translates_C].
 - match goal with H:supplies_types _ _ _ _ |- _=>rewrite <-(proj2 H) end;constructor.
 - match goal with H:supplies_types _ _ _ _ |- _=>rewrite <-(proj1 H) end;constructor;eauto using supplies_wk.
Qed.

(* A common middle environment factors substitution into input and output
   substitution for the abstract packet semantics. *)
Definition matching u v p q e f := exists k,insub f k u v /\ out e k p q.
Lemma matching_V u v p q e f : matching u v p q e f ->
 matching (up_vty_vty u) (up_vty_cty v) (up_vty_vty p) (up_vty_cty q) (liftV e) (liftV f).
Proof. intros (k&I&O);exists (liftV k);split;auto using insubV,out_V. Qed.
Lemma matching_C u v p q e f : matching u v p q e f ->
 matching (up_cty_vty u) (up_cty_cty v) (up_cty_vty p) (up_cty_cty q) (liftC e) (liftC f).
Proof. intros (k&I&O);exists (liftC k);split;auto using insubC,out_C. Qed.
Lemma matching_v A u v p q e f : matching u v p q e f ->
 typeV f (subst_vty u v A)=subst_vty p q (typeV e A).
Proof. intros (k&I&O);rewrite (proj1 input_sub _ _ _ _ _ I),(proj1 output_sub _ _ _ _ _ O);reflexivity. Qed.
Lemma matching_c B u v p q e f : matching u v p q e f ->
 typeC f (subst_cty u v B)=subst_cty p q (typeC e B).
Proof. intros (k&I&O);rewrite (proj2 input_sub _ _ _ _ _ I),(proj2 output_sub _ _ _ _ _ O);reflexivity. Qed.
Theorem at_type_program :
 (forall x u v p q e f,matching u v p q e f -> value f (sv u v x)=sv p q (value e x)) /\
 (forall m u v p q e f,matching u v p q e f -> comp f (sc u v m)=sc p q (comp e m)).
Proof. apply ord_ind;intros;cbn [sv sc value comp];f_equal;eauto using matching_V,matching_C,matching_v,matching_c. Qed.
Lemma hV_types A a b u v p q e f : translates a b u v -> matching u v p q e f ->
 hV f (subst_vty a b A)=subst_vty p q (hV e A).
Proof. intros [V C] M;unfold hV;rewrite (proj1 convert_sub _ _ _ _ _ V C);now apply matching_v. Qed.
Lemma hC_types B a b u v p q e f : translates a b u v -> matching u v p q e f ->
 hC f (subst_cty a b B)=subst_cty p q (hC e B).
Proof. intros [V C] M;unfold hC;rewrite (proj2 convert_sub _ _ _ _ _ V C);now apply matching_c. Qed.
Lemma hL_types t a b u v p q e f : translates a b u v -> matching u v p q e f ->
 hL f (subst_lty a b t)=subst_lty p q (hL e t).
Proof. intros T M;induction t;cbn;f_equal;eauto using hV_types. Qed.

Definition tyG a b := map (subst_vty a b).
Definition tyD a b := map (subst_lty a b).
Lemma backend_types a b u v G : translates a b u v -> backend (tyG a b G)=tyG u v (backend G).
Proof. intros [V C];unfold tyG,backend;rewrite map_app,!map_map;f_equal;apply map_ext;intro;apply (proj1 convert_sub);assumption. Qed.
Lemma compiler_types a b u v G : supplies_types u v (compiler_env G) (compiler_env (tyG a b G)).
Proof. unfold supplies_types,tyG,compiler_env;cbn;rewrite length_map;auto. Qed.
Lemma types_ok L a b G : Safety.subst_ok L a b var_vl [] G (tyG a b G).
Proof.
 intros i X T;apply T_Var;unfold tyG;rewrite nth_error_map,T;reflexivity.
Qed.
Lemma vi_types G A x y a b u v : vi G A x y -> translates a b u v ->
 vi (tyG a b G) (subst_vty a b A) (sv a b x) (sv u v y).
Proof.
 intros [L T] E;split;[eapply (proj1 (lower_types _));eauto using compiler_types|].
 destruct E as [V C];unfold vi;rewrite (proj1 convert_sub _ _ _ _ _ V C),backend_types with (u:=u) (v:=v)
 by (split;assumption). rewrite (proj1 sv_sc);exact (proj1 (Safety.typed_subst FPL) [] _ _ _ T u v var_vl _ I (types_ok _ _ _ _)).
Qed.

Fixpoint sf a b p := match p with
 | var_ltm i=>var_ltm i | LLamV A p=>LLamV (subst_vty a b A) (sf a b p)
 | LAppV p x=>LAppV (sf a b p) (sv a b x)
 | LLamL t p=>LLamL (subst_lty a b t) (sf a b p)
 | LAppL p q=>LAppL (sf a b p) (sf a b q)
 | PEq A x y=>PEq (subst_vty a b A) (sv a b x) (sv a b y)
 | PImp p q=>PImp (sf a b p) (sf a b q)
 | PAllV A p=>PAllV (subst_vty a b A) (sf a b p)
 | PAllL t p=>PAllL (subst_lty a b t) (sf a b p)
 | PAllTV p=>PAllTV (sf (up_vty_vty a) (up_vty_cty b) p)
 | PAllTC p=>PAllTC (sf (up_cty_vty a) (up_cty_cty b) p)
 | PAdm B C p=>PAdm (subst_cty a b B) (subst_cty a b C) (sf a b p)
 end.
Lemma sf_sub p : forall a b,sf a b p=subst_ltm a b var_vl var_ltm p.
Proof.
 induction p;intros;cbn [sf subst_ltm];rewrite ?IHp,?IHp1,?IHp2,?(proj1 sv_sc);try reflexivity;
 f_equal;apply ext_ltm;intros [|i];unfold up_vl_vty,up_vl_cty,up_ltm_vty,up_ltm_cty,funcomp;cbn;
 rewrite ?rinstId'_vty,?rinstId'_cty;reflexivity.
Qed.
Lemma tyG_V a b G : tyG (up_vty_vty a) (up_vty_cty b) (shiftV G)=shiftV (tyG a b G).
Proof. unfold tyG,shiftV;rewrite !map_map;apply map_ext;apply shift_subV. Qed.
Lemma tyG_C a b G : tyG (up_cty_vty a) (up_cty_cty b) (shiftC G)=shiftC (tyG a b G).
Proof. unfold tyG,shiftC;rewrite !map_map;apply map_ext;apply shift_subC. Qed.
Lemma tyD_V a b D : tyD (up_vty_vty a) (up_vty_cty b) (shiftLV D)=shiftLV (tyD a b D).
Proof. unfold tyD,shiftLV;rewrite !map_map;apply map_ext;intro;rewrite renSubst_lty,substRen_lty;apply ext_lty;reflexivity. Qed.
Lemma tyD_C a b D : tyD (up_cty_vty a) (up_cty_cty b) (shiftLC D)=shiftLC (tyD a b D).
Proof. unfold tyD,shiftLC;rewrite !map_map;apply map_ext;intro;rewrite renSubst_lty,substRen_lty;apply ext_lty;reflexivity. Qed.
Theorem type_representation e G x y : formula e G x y ->
 forall a b u v p q f, translates a b u v -> matching u v p q e f ->
 formula f (tyG a b G) (sf a b x) (sf p q y).
Proof.
 induction 1;intros a0 b0 u0 v0 p0 q0 f T M;cbn [sf];rewrite <-?(hV_types _ _ _ _ _ _ _ _ _ T M),
 <-?(hC_types _ _ _ _ _ _ _ _ _ T M),<-?(hL_types _ _ _ _ _ _ _ _ _ T M),<-?(proj1 at_type_program _ _ _ _ _ _ _ M);
 try solve [econstructor;eauto using vi_types].
 - apply I_alltv;rewrite <-tyG_V;eauto using translates_V,matching_V.
 - apply I_alltc;rewrite <-tyG_C;eauto using translates_C,matching_C.
Qed.

Lemma sv_typing L G x A : L ∣ [] ∣ G ⊢v x:A -> forall a b,Safety.okS L a b ->
 L ∣ [] ∣ tyG a b G ⊢v sv a b x:subst_vty a b A.
Proof. intros H a b K;rewrite (proj1 sv_sc);exact (proj1 (Safety.typed_subst L) [] G x A H a b var_vl _ K (types_ok _ _ _ _)). Qed.
Definition plV_sub := proj1 Safety.pl_subst.
Definition plC_sub := proj2 Safety.pl_subst.
Lemma sort_sub t a b : Safety.plS a b -> plL t=true -> plL (subst_lty a b t)=true.
Proof. intros T;induction t;cbn;auto;rewrite !Bool.andb_true_iff;intros [P Q];split;auto using plV_sub. Qed.
Lemma fv_types G x A : G ⊢Fv x:A -> forall a b,tyG a b G ⊢Fv sv a b x:subst_vty a b A.
Proof. intros T a b;apply sv_typing;[assumption|exact I]. Qed.
Lemma pv_types G x A : G ⊢PLv x:A -> forall a b,Safety.plS a b -> tyG a b G ⊢PLv sv a b x:subst_vty a b A.
Proof. intros;apply sv_typing;assumption. Qed.
Lemma types_native G D x t : G ⨾ D ⊢ₗF x:t -> forall a b,
 tyG a b G ⨾ tyD a b D ⊢ₗF sf a b x:subst_lty a b t.
Proof.
 induction 1;intros;cbn [sf subst_lty] in *;try solve [econstructor;eauto using fv_types].
 - apply FL_Var;unfold tyD;rewrite nth_error_map,H;reflexivity.
 - apply FL_AllTV;rewrite <-tyG_V,<-tyD_V;apply IHfltyped.
 - apply FL_AllTC;rewrite <-tyG_C,<-tyD_C;apply IHfltyped.
Qed.
Lemma types_code G D x t : G ⨾ D ⊢ₗ x:t -> forall a b,Safety.plS a b ->
 tyG a b G ⨾ tyD a b D ⊢ₗ sf a b x:subst_lty a b t.
Proof.
 induction 1;intros;cbn [sf subst_lty] in *;try solve [econstructor;eauto using pv_types,sort_sub,plV_sub,plC_sub].
 - apply L_Var;unfold tyD;rewrite nth_error_map,H;reflexivity.
 - apply L_AllTV;rewrite <-tyG_V,<-tyD_V;apply IHltyped,Safety.plS_upV;assumption.
 - apply L_AllTC;rewrite <-tyG_C,<-tyD_C;apply IHltyped,Safety.plS_upC;assumption.
Qed.

Lemma hG_types G a b u v p q e f : translates a b u v -> matching u v p q e f ->
 hG f (tyG a b G)=tyG p q (hG e G).
Proof. intros T M;unfold hG;rewrite (backend_types _ _ _ _ _ T);unfold tyG;rewrite !map_map;apply map_ext;intro;now apply matching_v. Qed.
Lemma hD_types D a b u v p q e f : translates a b u v -> matching u v p q e f ->
 map (hL f) (tyD a b D)=tyD p q (map (hL e) D).
Proof. intros T M;unfold tyD;rewrite !map_map;apply map_ext;intro;now apply (hL_types _ _ _ _ _ _ _ _ _ T M). Qed.

Definition natural_types (N:vl->vl) := forall a b x,N (sv a b x)=sv a b (N x).
Lemma natural_sf N (F:natural_types N) x : forall a b,map_values N (sf a b x)=sf a b (map_values N x).
Proof. induction x;intros;cbn [map_values sf];rewrite ?IHx,?IHx1,?IHx2,?F;reflexivity. Qed.

Definition retype {N e G D t} (F:natural_types N) (x:expression N e G D t)
 a b u v p q f (T:translates a b u v) (M:matching u v p q e f) (K:Safety.plS p q) :
 expression N f (tyG a b G) (tyD a b D) (subst_lty a b t).
Proof.
 refine {|surface:=sf a b (surface x); code:=sf p q (code x)|}.
 - apply types_native,native_formation.
 - rewrite (natural_sf _ F);eapply type_representation;[apply elaborates|exact T|exact M].
 - rewrite (hG_types _ _ _ _ _ _ _ _ _ T M),(hD_types _ _ _ _ _ _ _ _ _ T M),(hL_types _ _ _ _ _ _ _ _ _ T M).
   apply types_code;[apply code_formation|exact K].
Defined.

Lemma matching_instV e A :
 matching (scons (convertV A) var_vty) var_cty (scons (hV e A) var_vty) var_cty (liftV e) e.
Proof.
 exists (extendV e (hV e A));split;[repeat split;intros [|i];reflexivity|].
 split;[apply dropV|];split;[intros [|i];[reflexivity|apply dropV]|intro;apply dropVC].
Qed.
Lemma matching_instC e B :
 matching var_vty (scons (convertC B) var_cty) var_vty (scons (hC e B) var_cty) (liftC e) e.
Proof.
 exists (extendC e (hC e B));split;[repeat split;intros [|i];reflexivity|].
 split;[apply dropC|];split;[intro;apply dropC|intros [|i];[reflexivity|apply dropCC]].
Qed.
Lemma tabsV A : translates (scons A var_vty) var_cty (scons (convertV A) var_vty) var_cty.
Proof. split;intros [|i];reflexivity. Qed.
Lemma tabsC B : translates var_vty (scons B var_cty) var_vty (scons (convertC B) var_cty).
Proof. split;intros [|i];reflexivity. Qed.
Lemma map_identity {X} (g:X->X) K : (forall x,g x=x) -> map g K=K.
Proof. intro E;induction K;cbn;congruence. Qed.
Lemma tyG_vinst G A : tyG (scons A var_vty) var_cty (shiftV G)=G.
Proof. unfold tyG,shiftV;rewrite map_map;apply map_identity;intro;apply dropV. Qed.
Lemma tyG_cinst G B : tyG var_vty (scons B var_cty) (shiftC G)=G.
Proof. unfold tyG,shiftC;rewrite map_map;apply map_identity;intro;apply dropC. Qed.
Lemma tyD_vinst D A : tyD (scons A var_vty) var_cty (shiftLV D)=D.
Proof. unfold tyD,shiftLV;rewrite map_map;apply map_identity;intro;rewrite renSubst_lty;apply idSubst_lty;reflexivity. Qed.
Lemma tyD_cinst D B : tyD var_vty (scons B var_cty) (shiftLC D)=D.
Proof. unfold tyD,shiftLC;rewrite map_map;apply map_identity;intro;rewrite renSubst_lty;apply idSubst_lty;reflexivity. Qed.

Definition instantiate_vtype {N e G D} (F:natural_types N) (E:plenv e)
 (x:assertion N (liftV e) (shiftV G) (shiftLV D)) (A:vty) : assertion N e G D.
Proof.
 pose (r:=retype F x _ _ _ _ _ _ _ (tabsV A) (matching_instV e A)
  (Safety.okS_instV PL _ (goodV _ _ E))).
 refine {|surface:=instP_vty (surface x) A;code:=instP_vty (code x) (hV e A)|};
 unfold instP_vty;rewrite <-!sf_sub.
 - generalize (native_formation r);cbn [r retype surface subst_lty];rewrite tyG_vinst,tyD_vinst;exact (fun z=>z).
 - generalize (elaborates r);cbn [r retype surface code];rewrite tyG_vinst;exact (fun z=>z).
 - generalize (code_formation r);cbn [r retype code subst_lty hL];rewrite tyG_vinst,tyD_vinst;exact (fun z=>z).
Defined.
Definition instantiate_ctype {N e G D} (F:natural_types N) (E:plenv e)
 (x:assertion N (liftC e) (shiftC G) (shiftLC D)) (B:cty) : assertion N e G D.
Proof.
 pose (r:=retype F x _ _ _ _ _ _ _ (tabsC B) (matching_instC e B)
  (Safety.okS_instC PL _ (goodC _ _ E))).
 refine {|surface:=instP_cty (surface x) B;code:=instP_cty (code x) (hC e B)|};
 unfold instP_cty;rewrite <-!sf_sub.
 - generalize (native_formation r);cbn [r retype surface subst_lty];rewrite tyG_cinst,tyD_cinst;exact (fun z=>z).
 - generalize (elaborates r);cbn [r retype surface code];rewrite tyG_cinst;exact (fun z=>z).
 - generalize (code_formation r);cbn [r retype code subst_lty hL];rewrite tyG_cinst,tyD_cinst;exact (fun z=>z).
Defined.
Theorem eliminate_vtype {N e G D} F E H (x:assertion N (liftV e) (shiftV G) (shiftLV D)) A :
 sequent H (allTV x) -> sequent H (instantiate_vtype F E x A).
Proof. apply (vtype_elim E H x A);split;reflexivity. Qed.
Theorem eliminate_ctype {N e G D} F E H (x:assertion N (liftC e) (shiftC G) (shiftLC D)) B :
 sequent H (allTC x) -> sequent H (instantiate_ctype F E x B).
Proof. apply (ctype_elim E H x B);split;reflexivity. Qed.
Lemma identity_natural_types : natural_types id.
Proof. intros a b x;reflexivity. Qed.
Print Assumptions eliminate_vtype.
Print Assumptions eliminate_ctype.
