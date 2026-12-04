(* Which law of the supplied allocator does the native representation
   kernel use? Its other rules concern the ordinary CBPV operations. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Erase CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Stacks TTBoundary.
From Revive.FreshParam.Codexv2.Research.Boundary Require Kernel Values.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import ErasedAlgebra.
Import ListNotations.

Lemma simulated_step_in s t m n : step s m t n -> s = [] -> t = [] -> forall G B,FPL ∣ [] ∣ G ⊢c m:B ->
 forall h,run h m ⤳* run h n.
Proof.
 intro S;induction S;intros L R G B' T h;subst;cbn [run val];try solve [constructor|econstructor;[constructor|constructor]].
 - rewrite program_beta;econstructor;[apply US_Beta|constructor].
 - unfold tsubstV;rewrite type_beta;constructor.
 - unfold tsubstC;rewrite type_beta;constructor.
 - rewrite product_beta;econstructor;[apply US_RecProd|constructor].
 - rewrite program_beta;econstructor;[apply US_Fix|constructor].
 - discriminate.
 - inversion T;subst;match goal with H:FPL ∣ [] ∣ G ⊢v VName _ : _ |- _=>inversion H;subst;clear H end.
   match goal with H:nth_error [] ?i=Some _ |- _=>destruct i;discriminate end.
 - inversion T;subst;match goal with H:FPL ∣ [] ∣ G ⊢v VName _ : _ |- _=>inversion H;subst;clear H end.
   match goal with H:nth_error [] ?i=Some _ |- _=>destruct i;discriminate end.
 - inversion T;subst;apply usteps_app;eapply IHS;eauto.
 - inversion T;subst;eapply IHS;eauto.
 - inversion T;subst;eapply IHS;eauto.
Qed.
Lemma simulated_step m n : step [] m [] n -> forall G B,FPL ∣ [] ∣ G ⊢c m:B -> forall h,run h m ⤳* run h n.
Proof. intro E;apply (simulated_step_in _ _ _ _ E eq_refl eq_refl). Qed.
Lemma simulated_pure m n : pure_steps m n -> forall G B,FPL ∣ [] ∣ G ⊢c m:B ->
 forall h,run h m ⤳* run h n.
Proof.
 induction 1;intros;[constructor|]. eapply usteps_trans;[apply (simulated_step _ _ (H []) _ _ H1)|].
 eapply IHpure_steps;eapply preservation;[apply (H [])|eassumption].
Qed.
Definition pair_body k := subst_uc (scons (UPair (var_uv 1) (var_uv 0)) (fun i=>var_uv (S(S i)))) k.
Lemma mkpair h : determines (weaken h) (weaken (weaken h))
 (scons (VPair (var_vl 1) (var_vl 0)) (fun i=>var_vl (S(S i))))
 (scons (UPair (var_uv 1) (var_uv 0)) (fun i=>var_uv (S(S i)))).
Proof.
 unfold determines,weaken,move;cbn;split;[|split;[intro|intros [|i];reflexivity]];
 rewrite renRen_uv renSubst_uv rinstInst'_uv;apply ext_uv;reflexivity.
Qed.
Lemma split_erases h k : run (weaken (weaken h)) (Kernel.split_k k)=pair_body (run (weaken h) k).
Proof. apply (proj2 substitution _ _ _ _ _ _ _ (mkpair h)). Qed.
Lemma in_value h k v : val h (Values.fill_value k v)=subst_uv (scons (val h v) var_uv) (val (weaken h) k).
Proof. apply (proj1 substitution _ _ _ _ _ _ _ (skip1 h v)). Qed.

(* All laws in this record are ordinary CBPV beta, eta, structural
   congruence, or reindexing. No field mentions a key or a dictionary. *)
Record theory := Theory {
 vrel:uv->uv->Prop; crel:uc->uc->Prop;
 vr:forall v,vrel v v; cr:forall m,crel m m;
 vs:forall v w,vrel v w -> vrel w v; cs:forall m n,crel m n -> crel n m;
 vt:forall v w z,vrel v w -> vrel w z -> vrel v z; ct:forall m n k,crel m n -> crel n k -> crel m k;
 eval:forall m n,m ⤳* n -> crel m n;
 arrow_eta:forall m,crel (ULam (UApp (ren_uc unscoped.shift m) (var_uv 0))) m;
 thunk_eta:forall v,vrel (UThunk (UForce v)) v;
 product_eta:forall p k,crel (URecProd p (pair_body k)) (usubst1 k p);
 pair:forall x y v w,vrel x y -> vrel v w -> vrel (UPair x v) (UPair y w);
 thunk:forall m n,crel m n -> vrel (UThunk m) (UThunk n);
 force:forall x y,vrel x y -> crel (UForce x) (UForce y);
 lam:forall m n,crel m n -> crel (ULam m) (ULam n);
 app:forall f g x y,crel f g -> vrel x y -> crel (UApp f x) (UApp g y);
 branch:forall x y m n o p,vrel x y -> crel m n -> crel o p -> crel (URecB x m o) (URecB y n p);
 unpack:forall x y m n,vrel x y -> crel m n -> crel (URecProd x m) (URecProd y n);
 halt:forall x y,vrel x y -> crel (UHalt x) (UHalt y);
 loop:forall m n,crel m n -> crel (UFix m) (UFix n);
 rename_value:forall r x y,vrel x y -> vrel (ren_uv r x) (ren_uv r y);
 substitute_v:forall f x y,vrel x y -> vrel (subst_uv (scons x var_uv) f) (subst_uv (scons y var_uv) f);
 substitute_c:forall k x y,vrel x y -> crel (usubst1 k x) (usubst1 k y)
}.
Definition garbage (T:theory) g := forall r m,crel T (allocate (ren_uv r g) (ren_uc unscoped.shift m)) m.
Lemma garbage_weaken T g : garbage T g -> garbage T (ren_uv unscoped.shift g).
Proof. intros H r m;rewrite renRen_uv;apply H. Qed.
Lemma garbage_here T g : garbage T g -> forall m,crel T (allocate g (ren_uc unscoped.shift m)) m.
Proof. intros H m;rewrite <-(rinstId'_uv g);apply H. Qed.
Lemma package_congr T s t x y : vrel T s t -> vrel T x y -> vrel T (package s x) (package t y).
Proof. intros S X;apply thunk,unpack;[exact S|apply app;[apply cr|apply rename_value,X]]. Qed.
Lemma allocate_congr T g m n : crel T m n -> crel T (allocate g m) (allocate g n).
Proof. intro M;apply app;[apply cr|apply thunk,lam,M]. Qed.
Lemma inspect_congr T d e x y k l n o : vrel T d e -> vrel T x y -> crel T k l -> crel T n o ->
 crel T (inspect d x k n) (inspect e y l o).
Proof.
 intros D X K N;unfold inspect,inspect0;apply unpack;[exact D|apply app;[apply force,rename_value,X|]].
 apply thunk,lam,app;[apply app;[apply cr|apply rename_value,thunk,lam,K]|apply rename_value,thunk,N].
Qed.

Lemma gc_shift T h : garbage T (fresh h) -> garbage T (fresh (weaken h)).
Proof. apply garbage_weaken. Qed.
Lemma contexts T m n : (forall h,garbage T (fresh h) -> crel T (run h m) (run h n)) ->
 (forall C h,garbage T (fresh h) -> crel T (run h (cplug C m)) (run h (cplug C n))) /\
 (forall V h,garbage T (fresh h) -> vrel T (val h (vplug V m)) (val h (vplug V n))).
Proof.
 intro E;apply ctx_ind;intros;cbn [cplug vplug run val];eauto 7 using vr,cr,thunk,pair,force,app,lam,branch,unpack,halt,loop,
 allocate_congr,package_congr,inspect_congr,gc_shift.
Qed.
Lemma elementary T G B m n : Kernel.elementary m n -> FPL ∣ [] ∣ G ⊢c m:B ->
 forall h,garbage T (fresh h) -> crel T (run h m) (run h n).
Proof.
 intros E M h GC;destruct E;cbn [run val CloseApply.atArg CloseApply.atV CloseApply.atC].
 - apply eval;eapply simulated_pure;eassumption.
 - rewrite (proj2 renaming _ _ _ _ _ _ (same unscoped.shift h));apply garbage_here,GC.
 - rewrite (proj2 renaming _ _ _ _ _ _ (same unscoped.shift h));apply arrow_eta.
 - rewrite (proj2 renaming _ _ _ _ _ _ (constant h)) rinstId'_uc;apply cr.
 - rewrite (proj2 renaming _ _ _ _ _ _ (constant h)) rinstId'_uc;apply cr.
 - rewrite split_erases program_beta;apply product_eta.
Qed.
Theorem kernel T G B m n : Kernel.equation G B m n ->
 forall h,garbage T (fresh h) -> crel T (run h m) (run h n).
Proof.
 induction 1;intros h GC.
 - apply cr.
 - apply cs,IHequation,GC.
 - eapply ct;[apply IHequation1|apply IHequation2];exact GC.
 - eapply (proj1 (contexts _ _ _ IHequation));exact GC.
 - eapply elementary;eassumption.
 - rewrite !program_beta;apply substitute_c,thunk_eta.
Qed.
Theorem kernel_values T G A v w : Values.vequation G A v w ->
 forall h,garbage T (fresh h) -> vrel T (val h v) (val h w).
Proof.
 induction 1;intros h GC.
 - apply vr.
 - apply vs,IHvequation,GC.
 - eapply vt;[apply IHvequation1|apply IHvequation2];exact GC.
 - eapply (proj2 (contexts _ _ _ (kernel _ _ _ _ _ H)));exact GC.
 - rewrite !in_value;apply substitute_v,thunk_eta.
Qed.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language.
Corollary computation_coherence T e G B m n p q : Kernel.equation G B m n ->
 component G B m p -> component G B n q -> garbage T (fresh (free G)) ->
 crel T (erc (comp e p)) (erc (comp e q)).
Proof. intros K P Q W;rewrite (computation_compiler _ _ _ _ _ P) (computation_compiler _ _ _ _ _ Q);exact (kernel T _ _ _ _ K _ W). Qed.
Corollary value_coherence T e G A v w p q : Values.vequation G A v w ->
 vi G A v p -> vi G A w q -> garbage T (fresh (free G)) ->
 vrel T (erv (value e p)) (erv (value e q)).
Proof. intros K P Q W;rewrite (value_compiler _ _ _ _ _ P) (value_compiler _ _ _ _ _ Q);exact (kernel_values T _ _ _ _ K _ W). Qed.
Print Assumptions computation_coherence.
Print Assumptions value_coherence.
