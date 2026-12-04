(* Annotations selected by elaboration disappear from the method algebra.
   The resulting program is a structural function of the native syntax. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Erase Derived.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language.
Import ListNotations.

Record algebra := Algebra { fresh:uv; names:nat->uv }.
Definition move (r:nat->nat) h := Algebra (ren_uv r (fresh h)) (fun i=>ren_uv r (names h i)).
Definition weaken := move shift.
Definition package d v := UThunk (URecProd d (UApp (UForce (var_uv 1)) (ren_uv (fun i=>S(S i)) v))).
Definition allocate g m := UApp (UForce g) (UThunk (ULam m)).
Definition inspect0 d v yes no :=
 URecProd d (UApp (UForce (ren_uv (fun i=>S(S i)) v))
 (UThunk (ULam (UApp (UApp (UApp (UForce (var_uv 1)) (var_uv 0))
      (ren_uv (fun i=>S(S(S i))) yes))
      (ren_uv (fun i=>S(S(S i))) no))))).
Definition inspect d v yes no:=inspect0 d v (UThunk (ULam yes)) (UThunk no).

Fixpoint val h v := match v with
 | var_vl i=>var_uv i | VTru=>UTru | VFls=>UFls | VName i=>names h i
 | VPair x y=>UPair (val h x) (val h y) | VThunk m=>UThunk (run h m) | VInj d v=>package (val h d) (val h v)
 end
with run h m := match m with
 | Force v=>UForce (val h v) | Halt v=>UHalt (val h v)
 | Lam _ m=>ULam (run (weaken h) m) | App m v=>UApp (run h m) (val h v)
 | TLamV m|TLamC m|TAppV m _|TAppC m _=>run h m
 | RecB v m n=>URecB (val h v) (run h m) (run h n)
 | RecProd v m=>URecProd (val h v) (run (weaken (weaken h)) m)
 | Fix _ m=>UFix (run (weaken h) m) | Err=>UErr
 | New _ m=>allocate (fresh h) (run (weaken h) m)
 | RecOSum d v m n=>inspect (val h d) (val h v) (run (weaken h) m) (run h n)
 end.

Definition realizes e h := erv (allocator e)=fresh h /\ forall i,erv (token e i)=names h i.
Lemma realizes_wk e h : realizes e h -> realizes (wk e) (weaken h).
Proof. intros [G T];unfold realizes,wk,weaken,move,rename_env;cbn;rewrite (proj1 erase_ren),G;split;[reflexivity|];intro;rewrite (proj1 erase_ren),T;reflexivity. Qed.
Lemma realizes_V e h : realizes e h -> realizes (polyV e) h.
Proof. intros [G T];split;cbn;rewrite ?(proj1 erase_ren),?rinstId'_uv;[apply G|intro;rewrite (proj1 erase_ren),rinstId'_uv;apply T]. Qed.
Lemma realizes_C e h : realizes e h -> realizes (polyC e) h.
Proof. intros [G T];split;cbn;rewrite ?(proj1 erase_ren),?rinstId'_uv;[apply G|intro;rewrite (proj1 erase_ren),rinstId'_uv;apply T]. Qed.
Lemma erase_pack d v : erv (pack d v)=package (erv d) (erv v).
Proof. unfold pack,package;cbn [erv erc];rewrite (proj1 erase_ren);reflexivity. Qed.
Lemma erase_generate g A B m : erc (generate g A B m)=allocate (erv g) (erc m).
Proof. reflexivity. Qed.
Lemma erase_dispatch X B d v k n : erc (dispatch X B d v k n)=inspect (erv d) (erv v) (erc k) (erc n).
Proof. unfold dispatch,dispatch0,inspect,inspect0,bind;cbn [erv erc];rewrite !(proj1 erase_ren);reflexivity. Qed.

Theorem erased_lower e :
 (forall v p,lowerV e v p -> forall h,realizes e h -> erv p=val h v) /\
 (forall m q,lowerC e m q -> forall h,realizes e h -> erc q=run h m).
Proof.
 apply (lowering_ind (fun e v p _=>forall h,realizes e h -> erv p=val h v)
  (fun e m q _=>forall h,realizes e h -> erc q=run h m));intros;
 rewrite ?erase_pack,?erase_generate,?erase_dispatch;cbn [erv erc val run];
 try solve [reflexivity|eauto using realizes_wk,realizes_V,realizes_C|f_equal;eauto using realizes_wk,realizes_V,realizes_C].
 - match goal with H:realizes _ _ |- _=>apply (proj2 H) end.
 - f_equal;[match goal with H:realizes _ _ |- _=>apply (proj1 H) end|eauto using realizes_wk].
Qed.
Lemma erase_abstract :
 (forall v e,erv (value e v)=erv v) /\ (forall m e,erc (comp e m)=erc m).
Proof. apply ord_ind;intros;cbn;try reflexivity;try solve [f_equal;auto];auto. Qed.
Definition free G := Algebra (var_uv (length (G:list vty))) (fun i=>var_uv (length G+S i)).
Lemma realizes_compiler G : realizes (compiler_env G) (free G).
Proof. split;reflexivity. Qed.
Theorem value_compiler e G A v p : vi G A v p -> erv (value e p)=val (free G) v.
Proof. intros [P T];rewrite (proj1 erase_abstract);eapply (proj1 (erased_lower _));[exact P|apply realizes_compiler]. Qed.
Theorem computation_compiler e G B m p : component G B m p -> erc (comp e p)=run (free G) m.
Proof. intros [P T];rewrite (proj2 erase_abstract);eapply (proj2 (erased_lower _));[exact P|apply realizes_compiler]. Qed.
Print Assumptions computation_compiler.

Definition renamed r h i := fresh i=ren_uv r (fresh h) /\ forall j,names i j=ren_uv r (names h j).
Lemma weakened r h i : renamed r h i -> renamed (up_ren r) (weaken h) (weaken i).
Proof. intros [G N];unfold renamed,weaken,move;cbn;rewrite G;split;[|intro j;rewrite N];rewrite !renRen_uv;apply extRen_uv;reflexivity. Qed.
Lemma ren2_v r v :
 ren_uv (up_ren (up_ren r)) (ren_uv (fun i=>S(S i)) v)=ren_uv (fun i=>S(S i)) (ren_uv r v).
Proof. rewrite !renRen_uv;apply extRen_uv;reflexivity. Qed.
Lemma ren3_v r v :
 ren_uv (up_ren (up_ren (up_ren r))) (ren_uv (fun i=>S(S(S i))) v)=ren_uv (fun i=>S(S(S i))) (ren_uv r v).
Proof. rewrite !renRen_uv;apply extRen_uv;reflexivity. Qed.
Lemma ren_pack r d v : ren_uv r (package d v)=package (ren_uv r d) (ren_uv r v).
Proof. unfold package;cbn [ren_uv ren_uc];rewrite ren2_v;reflexivity. Qed.
Lemma ren_inspect r d v k n : ren_uc r (inspect d v k n)=inspect (ren_uv r d) (ren_uv r v) (ren_uc (up_ren r) k) (ren_uc r n).
Proof. assert (E:forall d v y n,ren_uc r (inspect0 d v y n)=inspect0 (ren_uv r d) (ren_uv r v) (ren_uv r y) (ren_uv r n)).
 { intros;unfold inspect0;cbn [ren_uc ren_uv];rewrite ren2_v,!ren3_v;reflexivity. }
 apply E. Qed.
Theorem renaming :
 (forall v a b r h i,renamed r h i -> val i (ren_vl a b r v)=ren_uv r (val h v)) /\
 (forall m a b r h i,renamed r h i -> run i (ren_cm a b r m)=ren_uc r (run h m)).
Proof.
 apply ord_ind;intros;cbn [ren_cm ren_vl val run ren_uv ren_uc];rewrite ?ren_pack,?ren_inspect;
 try solve [reflexivity|eauto using weakened|f_equal;eauto using weakened].
 - match goal with R:renamed _ _ _ |- _=>apply (proj2 R) end.
 - unfold allocate;cbn [ren_uv ren_uc];f_equal;[f_equal;apply (proj1 H0)|f_equal;f_equal;eauto using weakened].
Qed.
Definition same r h : renamed r h (move r h) := conj eq_refl (fun _=>eq_refl).
Lemma constant h : renamed id h h.
Proof. split;[|intro];symmetry;apply rinstId'_uv. Qed.
Definition shifted_value v a b r h := proj1 renaming v a b r h (move r h) (same r h).
Definition shifted_computation m a b r h := proj2 renaming m a b r h (move r h) (same r h).

Definition determines h i σ θ := fresh i=subst_uv θ (fresh h) /\
 (forall j,names i j=subst_uv θ (names h j)) /\ forall j,val i (σ j)=θ j.
Lemma uv_wk_sub θ x : subst_uv (up_uv_uv θ) (ren_uv shift x)=ren_uv shift (subst_uv θ x).
Proof. rewrite renSubst_uv,substRen_uv;apply ext_uv;reflexivity. Qed.
Lemma sub_wk h i σ θ : determines h i σ θ ->
 determines (weaken h) (weaken i) (up_vl_vl σ) (up_uv_uv θ).
Proof. intros (A&N&V);unfold determines,weaken,move;cbn;rewrite A,uv_wk_sub;split;[reflexivity|];split.
 - intro j;rewrite N,uv_wk_sub;reflexivity.
 - intros [|j];[reflexivity|];unfold up_vl_vl,up_uv_uv,funcomp,scons;cbn.
   rewrite <-A.
   change (val (weaken i) (ren_vl id id shift (σ j))=ren_uv shift (θ j)).
   rewrite (proj1 renaming _ _ _ _ _ _ (same shift i)),V;reflexivity.
Qed.
Lemma sub_tv h i σ θ : determines h i σ θ -> determines h i (up_vty_vl σ) θ.
Proof. intros (A&N&V);split;[exact A|split;[exact N|]];intro j;unfold up_vty_vl,funcomp;
 rewrite (proj1 renaming _ _ _ _ _ _ (constant i)),rinstId'_uv;auto. Qed.
Lemma sub_tc h i σ θ : determines h i σ θ -> determines h i (up_cty_vl σ) θ.
Proof. intros (A&N&V);split;[exact A|split;[exact N|]];intro j;unfold up_cty_vl,funcomp;
 rewrite (proj1 renaming _ _ _ _ _ _ (constant i)),rinstId'_uv;auto. Qed.
Lemma sub2_v θ v :
 subst_uv (up_uv_uv (up_uv_uv θ)) (ren_uv (fun i=>S(S i)) v)=ren_uv (fun i=>S(S i)) (subst_uv θ v).
Proof. rewrite renSubst_uv,substRen_uv;apply ext_uv;intro i;unfold funcomp,up_uv_uv;cbn;unfold funcomp;rewrite renRen_uv;reflexivity. Qed.
Lemma sub3_v θ v :
 subst_uv (up_uv_uv (up_uv_uv (up_uv_uv θ))) (ren_uv (fun i=>S(S(S i))) v)=ren_uv (fun i=>S(S(S i))) (subst_uv θ v).
Proof. rewrite renSubst_uv,substRen_uv;apply ext_uv;intro i;unfold funcomp,up_uv_uv;cbn;unfold funcomp;rewrite !renRen_uv;reflexivity. Qed.
Lemma sub_pack θ d v : subst_uv θ (package d v)=package (subst_uv θ d) (subst_uv θ v).
Proof. unfold package;cbn [subst_uv subst_uc];rewrite sub2_v;reflexivity. Qed.
Lemma sub_inspect θ d v k n : subst_uc θ (inspect d v k n)=inspect (subst_uv θ d) (subst_uv θ v) (subst_uc (up_uv_uv θ) k) (subst_uc θ n).
Proof. assert (E:forall d v y n,subst_uc θ (inspect0 d v y n)=inspect0 (subst_uv θ d) (subst_uv θ v) (subst_uv θ y) (subst_uv θ n)).
 { intros;unfold inspect0;cbn [subst_uc subst_uv];rewrite sub2_v,!sub3_v;reflexivity. }
 apply E. Qed.
Theorem substitution :
 (forall v a b σ θ h i,determines h i σ θ -> val i (subst_vl a b σ v)=subst_uv θ (val h v)) /\
 (forall m a b σ θ h i,determines h i σ θ -> run i (subst_cm a b σ m)=subst_uc θ (run h m)).
Proof.
 apply ord_ind;intros;cbn [subst_cm subst_vl val run subst_uc subst_uv];rewrite ?sub_pack,?sub_inspect;
 try solve [reflexivity|eauto using sub_wk,sub_tv,sub_tc|f_equal;eauto using sub_wk,sub_tv,sub_tc].
 - match goal with R:determines _ _ _ _ |- _=>apply (proj2 (proj2 R)) end.
 - match goal with R:determines _ _ _ _ |- _=>apply (proj1 (proj2 R)) end.
 - unfold allocate;cbn [subst_uv subst_uc];f_equal;[f_equal;apply (proj1 H0)|f_equal;f_equal;eauto using sub_wk].
Qed.
Lemma skip1 h v : determines (weaken h) h (scons v var_vl) (scons (val h v) var_uv).
Proof. unfold determines,weaken,move;cbn;split;[|split;[intro|intros [|i];reflexivity]];rewrite renSubst_uv;symmetry;apply idSubst_uv;reflexivity. Qed.
Lemma skip2 h v w : determines (weaken (weaken h)) h (scons w (scons v var_vl)) (scons (val h w) (scons (val h v) var_uv)).
Proof. unfold determines,weaken,move;cbn;split;[|split;[intro|intros [|[|i]];reflexivity]];rewrite !renSubst_uv;symmetry;apply idSubst_uv;reflexivity. Qed.
Lemma program_beta h m v : run h (vsubst1 m v)=usubst1 (run (weaken h) m) (val h v).
Proof. apply (proj2 substitution _ _ _ _ _ _ _ (skip1 h v)). Qed.
Lemma product_beta h m v w : run h (vsubst2 m v w)=usubst2 (run (weaken (weaken h)) m) (val h v) (val h w).
Proof. apply (proj2 substitution _ _ _ _ _ _ _ (skip2 h v w)). Qed.
Lemma same_parameters h : determines h h var_vl var_uv.
Proof. split;[|split;[intro|reflexivity]];symmetry;apply instId'_uv. Qed.
Lemma type_beta h m a b : run h (subst_cm a b var_vl m)=run h m.
Proof. rewrite (proj2 substitution _ _ _ _ _ _ _ (same_parameters h)),instId'_uc;reflexivity. Qed.
