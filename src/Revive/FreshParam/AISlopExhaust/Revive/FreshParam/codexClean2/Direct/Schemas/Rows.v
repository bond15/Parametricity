(* A finite list of allocation sites determines a common impredicative sum. *)
From Stdlib Require Import List Bool PeanoNat.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import PLRules Erase CtxEquiv.
From Revive.FreshParam.codexClean2.Interaction Require Import Packets.
From Revive.FreshParam.codexClean2.Direct Require Import Dictionary.
From Revive.FreshParam.codexClean2.Target Require Encoding Language.
From Revive.FreshParam.codexClean2.Direct.Schemas Require Import Sites Codecs.
Import ListNotations PL.
(* A sum is a suspended Church eliminator. The final Boolean is an unused
   tail. Growing the list prefixes one more alternative, so a codec can
   be selected structurally without allocating or comparing object keys. *)
Definition sum A B :=
  let handler X := TU (TArr (ren_vty Datatypes.id shift X) (var_cty 0)) in
  TU (TAllC (TArr (handler A) (TArr (handler B) (var_cty 0)))).
Definition row (schemas : list vty) := fold_right sum TBool schemas.

Definition pack (left : bool) payload :=
  client (ULam (Machine.call (var_uv (if left then 1 else 0)) (Encoding.up2 payload))).
Definition visit packet on_left on_right := UApp (Machine.call packet on_left) on_right.
Definition drop no := client (UForce (ren_uv shift no)).
Lemma up2_sub s x:subst_uv(up_uv_uv(up_uv_uv s))(Encoding.up2 x)=Encoding.up2(subst_uv s x).
Proof. unfold Encoding.up2;rewrite renSubst_uv,substRen_uv;apply ext_uv;intro i;change(ren_uv shift(ren_uv shift(s i))=ren_uv (fun n=>S(S n))(s i));rewrite renRen_uv;reflexivity. Qed.
Lemma pack_sub s b x:subst_uv s(pack b x)=pack b(subst_uv s x).
Proof. unfold pack,client,Machine.call;cbn [subst_uv subst_uc];rewrite up2_sub;destruct b;reflexivity. Qed.
Lemma drop_sub s n:subst_uv s(drop n)=drop(subst_uv s n).
Proof. unfold drop,client;cbn [subst_uv subst_uc];rewrite shift_sub;reflexivity. Qed.
Lemma enter b x:Machine.call(client b)x ⤳* usubst1 b x.
Proof. eapply USt_step;[apply US_App,US_Force|];eapply USt_step;[apply US_Beta|constructor]. Qed.
Lemma enter_app m n x:m ⤳* n->UApp m x ⤳* UApp n x.
Proof. induction 1;eauto using USt_step,USt_refl,US_App. Qed.
Lemma visit_pack b x y n:visit(pack b x)y n ⤳* Machine.call(if b then y else n)x.
Proof.
 unfold visit,pack;apply(usteps_trans _ _ _ (enter_app _ _ _ (enter _ _))).
 cbn [usubst1 subst_uc];eapply USt_step;[apply US_Beta|].
 unfold usubst1,Machine.call,Encoding.up2;cbn [subst_uc subst_uv];rewrite substSubst_uv,renSubst_uv.
 destruct b;cbn;unfold funcomp,up_uv_uv,scons;cbn;rewrite ?renSubst_uv;
 repeat match goal with |-context[subst_uv ?s ?v]=>replace(subst_uv s v)with v by(symmetry;apply idSubst_uv;reflexivity) end;constructor.
Qed.
Definition identity:codec.
Proof. refine(Codec (fun x=>x)(fun p y _=>Machine.call y p) _ _ _);intros;[reflexivity|reflexivity|constructor]. Defined.
Definition first:codec.
Proof.
 refine(Codec (pack true)(fun p y n=>visit p y (drop n)) _ _ _);intros;[apply pack_sub| |apply visit_pack].
 unfold visit,Machine.call;cbn [subst_uc subst_uv];rewrite drop_sub;reflexivity.
Defined.
Definition later (c:codec):codec.
Proof.
 refine(Codec (fun x=>pack false(embed_payload c x))(fun p y n=>visit p (drop n)(deliver c y n)) _ _ _);intros.
 - rewrite pack_sub,embed_sub;reflexivity.
 - unfold visit,Machine.call;cbn [subst_uc subst_uv];rewrite drop_sub,deliver_sub;reflexivity.
 - eapply usteps_trans;[apply visit_pack|];eapply usteps_trans;[apply enter|].
   unfold usubst1;rewrite project_sub,!shift_apply;apply roundtrip.
Defined.
(* Codecs at repeated sites share their first summand. Physical allocations
   still have different labels; their untyped methods check those labels
   before invoking a row projection. *)
Fixpoint choose_codec (schemas : list vty) (payload : vty) :=
  match schemas with
  | [] => identity
  | head :: tail => if value_type_eq payload head then first else later (choose_codec tail payload)
  end.

(* The raw semantic typing of an injection and a partial projection. The
   projection may be used at any computation answer type R. *)
Definition typed (wire payload : vty) (c : codec) :=
  (forall env x y, rawV env x y payload -> rawV env (embed_payload c x) (embed_payload c y) wire) /\
  (forall env R x y yes yes' no no',
    rawV env x y wire -> rawV env yes yes' (TU (TArr payload R)) -> rawV env no no' (TU R) ->
    rawC env (project_payload c x yes no) (project_payload c y yes' no') R).

Lemma sum_inst A B R:cinst (TArr(TU(TArr(ren_vty Datatypes.id shift A)(var_cty 0)))(TArr(TU(TArr(ren_vty Datatypes.id shift B)(var_cty 0)))(var_cty 0))) R=
 TArr(TU(TArr A R))(TArr(TU(TArr B R))R).
Proof. cbn;rewrite !renSubst_vty;f_equal;[|f_equal];f_equal;f_equal;apply idSubst_vty;reflexivity. Qed.
Lemma pack_typed G A B b x y:rawV G x y (if b:bool then A else B)->rawV G(pack b x)(pack b y)(sum A B).
Proof.
 intro H;unfold pack,sum,client;apply v_thunk,c_tlamC,c_lam,c_lam;unfold Machine.call;eapply c_app with(A:=ren_vty Datatypes.id shift(if b then A else B)).
 - apply c_force,raw_var;destruct b;reflexivity.
 - eapply(raw_value_rename G _ Datatypes.id shift (fun n=>S(S n)));[|exact H].
   intros i;cbn;unfold shiftC;rewrite nth_error_map;reflexivity.
Qed.
Lemma visit_typed G A B R x y p q n m:rawV G x y(sum A B)->rawV G p q(TU(TArr A R))->rawV G n m(TU(TArr B R))->
 rawC G(visit x p n)(visit y q m)R.
Proof. intros S Y N;unfold visit,Machine.call;eapply c_app;[|exact N];eapply c_app;[|exact Y];rewrite <-sum_inst;apply c_tappC,c_force,S. Qed.
Lemma drop_typed G A R x y:rawV G x y(TU R)->rawV G(drop x)(drop y)(TU(TArr A R)).
Proof. intros H;unfold drop,client;apply v_thunk,c_lam,c_force;eapply(raw_weaken G);[reflexivity|exact H]. Qed.
Lemma deliver_typed c G A W R y z n m:typed W A c->rawV G y z(TU(TArr A R))->rawV G n m(TU R)->
 rawV G(deliver c y n)(deliver c z m)(TU(TArr W R)).
Proof.
 intros [In Out] Y N;unfold deliver,client;apply v_thunk,c_lam,Out;[apply raw_var;reflexivity| |].
 all:
 eapply(raw_weaken G);[reflexivity|assumption].
Qed.
Theorem row_codec schemas A : In A schemas -> typed (row schemas) A (choose_codec schemas A).
Proof.
 induction schemas as[|h t IH];cbn;[contradiction|];destruct(value_type_eq A h)as[->|NE].
 - intros _;split.
   + intros;apply(pack_typed _ _ _ true);assumption.
   + intros;eapply visit_typed;[eassumption|eassumption|apply drop_typed;assumption].
 - intros [Bad|In];[congruence|];pose proof(IH In)as[Enc Dec];split.
   + intros;apply(pack_typed _ _ _ false),Enc;assumption.
   + intros;eapply visit_typed;[eassumption|apply drop_typed;assumption|eapply deliver_typed;[exact(IH In)|eassumption|eassumption]].
Qed.
Lemma sum_sub a b A B:subst_vty a b(sum A B)=sum(subst_vty a b A)(subst_vty a b B).
Proof.
 unfold sum;cbn [subst_vty subst_cty];rewrite !renSubst_vty,!substRen_vty;
 repeat first[reflexivity|solve[apply ext_vty;reflexivity]|f_equal].
Qed.
Lemma sum_pure A B:plV A=true->plV B=true->plV(sum A B)=true.
Proof. intros VA VB;unfold sum;cbn [plV plC];rewrite !(proj1 pl_ren),VA,VB;reflexivity. Qed.
Lemma row_closed xs:Forall Sites.closed xs->Sites.closed(row xs).
Proof. induction 1;[split;[reflexivity|intros a b;reflexivity]|];split;[apply sum_pure;[apply H|apply IHForall]|intros a b;cbn [row fold_right];rewrite sum_sub,(proj2 H),(proj2 IHForall);reflexivity]. Qed.
Lemma wire_closed W:Sites.closed W->Sites.closed(Dictionary.Wire W).
Proof. intros [P Closed];split;[cbn;rewrite P;reflexivity|intros a b;cbn;rewrite Closed;reflexivity]. Qed.
Lemma prepare_send_typed c A W G f g :
 typed W A c->rawV G f g (TU(TArr W(FTy(Dictionary.Wire W))))->
 rawV G(prepare_send c f)(prepare_send c g)(TU(TArr A(FTy(Dictionary.Wire W)))).
Proof.
 intros [Enc Dec] F;unfold prepare_send,client,Machine.call;apply v_thunk,c_lam;eapply c_app with(A:=W).
 - apply c_force;eapply(raw_weaken G);[reflexivity|exact F].
 - apply Enc,raw_var;reflexivity.
Qed.
Lemma prepare_recv_typed c A W G r s :
 Sites.closed W -> typed W (Language.upC A) c ->
 rawV G r s (TU (TArr (Dictionary.Wire W) (Language.opt W))) ->
 rawV G (prepare_recv c r) (prepare_recv c s) (TU (TArr (Dictionary.Wire W) (Language.opt A))).
Proof.
 intros CW Codec R;unfold prepare_recv,client;apply v_thunk,c_lam,c_tlamC,c_lam,c_lam.
 lazymatch goal with |-rawC _ ?m ?n ?B=>change(rawC (TU(var_cty 0)::TU(TArr(Language.upC A)(var_cty 0))::ren_vty Datatypes.id shift(Dictionary.Wire W)::shiftC G) m n B) end.
 rewrite (closed_ren _ (wire_closed W CW)).
 unfold Encoding.call3,Encoding.call2,Encoding.call.
 eapply c_app;[|apply raw_var;reflexivity].
 eapply c_app with(A:=TU(TArr W(var_cty 0)));[|apply(deliver_typed c _ (Language.upC A) W);[exact Codec|apply raw_var;reflexivity|apply raw_var;reflexivity]].
 rewrite <-(NativeClients.Rules.option_inst W(var_cty 0));apply c_tappC.
 eapply c_app with(A:=Dictionary.Wire W);[|apply raw_var;reflexivity].
 apply c_force.
 assert(E:ren_vty Datatypes.id shift(TU(TArr(Dictionary.Wire W)(Language.opt W)))=TU(TArr(Dictionary.Wire W)(Language.opt W))).
 { cbn [ren_vty ren_cty];rewrite Language.opt_ren,(closed_ren W CW),(closed_ren _ (wire_closed W CW));reflexivity. }
 fold (Language.opt W). rewrite <-E;apply(raw_value_rename G _ Datatypes.id shift (fun n=>S(S(S n))));[|exact R].
 intro i;cbn;unfold shiftC;rewrite nth_error_map;reflexivity.
Qed.
Lemma typed_shaped c A W G f g r s :
 Sites.closed W -> typed W A c -> typed W (Language.upC A) c ->
 rawV G f g (TU (TArr W (FTy (Dictionary.Wire W)))) ->
 rawV G r s (TU (TArr (Dictionary.Wire W) (Language.opt W))) ->
 rawV G (shaped c f r) (shaped c g s) (Dictionary.Key W A).
Proof. intros CW P P' F S;apply v_pair;[apply prepare_send_typed|apply prepare_recv_typed];assumption. Qed.

(* The producer that returns a key and the consumer that projects the wire
   each bind a computation type. Their erasures use the same codec. *)
Theorem allocator_at c A W G :
 Sites.closed W -> typed W (Language.upC A) c -> typed W (Language.upC (Language.upC A)) c ->
 rawC G (UForce (make c)) (UForce (make c)) (FTy (Dictionary.Key W A)).
Proof.
 intros CW TC TC';apply c_force;unfold make,client;apply v_thunk,c_tlamC,c_lam.
 unfold Encoding.fresh,Encoding.call;eapply NativeClients.Rules.run_producer with(A:=Dictionary.Key W W);[apply Dictionary.allocate_at|].
 eapply c_recProd;[apply raw_var;reflexivity|].
 unfold Machine.call;eapply c_app with(A:=Dictionary.Key W (Language.upC A)).
 - apply c_force,raw_var;cbn [nth_error];unfold Dictionary.Key;rewrite Language.dictionary_ren,(closed_ren _ (wire_closed W CW));reflexivity.
 - apply typed_shaped;[exact CW|exact TC|exact TC'|apply raw_var;reflexivity|apply raw_var;reflexivity].
Qed.
Corollary indexed_allocator c A W G :
 Sites.closed A -> Sites.closed W -> typed W A c ->
 rawC G (UForce (make c)) (UForce (make c)) (FTy (Dictionary.Key W A)).
Proof.
 intros CA CW code. apply allocator_at;[exact CW| |];unfold Language.upC;rewrite !(closed_ren A CA);exact code.
Qed.
Print Assumptions indexed_allocator.
