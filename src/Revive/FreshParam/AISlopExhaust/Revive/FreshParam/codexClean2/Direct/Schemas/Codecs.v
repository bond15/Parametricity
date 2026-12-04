(* An injection of A into a shared wire and its partial projection. *)
From Stdlib Require Import List PeanoNat.
From Revive.gen Require Import core unscoped.
From Revive.FreshParam Require Import CtxEquiv Erase.
From Revive.FreshParam.codexClean2.Interaction Require Import Packets.
From Revive.FreshParam.codexClean2.Direct Require Import Dictionary Evaluation.
From Revive.FreshParam.codexClean2.Target Require Import Encoding.
Import ListNotations.
Record codec := Codec {
  embed_payload : uv -> uv;
  project_payload : uv -> uv -> uv -> uc;
  embed_sub : forall subst value,
    subst_uv subst (embed_payload value) = embed_payload (subst_uv subst value);
  project_sub : forall subst packet yes no,
    subst_uc subst (project_payload packet yes no) =
      project_payload (subst_uv subst packet) (subst_uv subst yes) (subst_uv subst no);
  roundtrip : forall value yes no,
    project_payload (embed_payload value) yes no ⤳* Machine.call yes value
}.

(* Wrapping a key changes only its payload representation. The sender
   embeds before calling the original method. The receiver checks the
   labels first, so a mismatch never inspects the packet's summand. *)
Definition var i := var_uv i.
Definition prepare_send (c : codec) method :=
  client (Machine.call (ren_uv shift method) (embed_payload c (var 0))).
Definition deliver (c : codec) yes no :=
  client (project_payload c (var 0) (ren_uv shift yes) (ren_uv shift no)).
Definition prepare_recv (c : codec) method :=
  client (ULam (ULam (Encoding.call3 (up3 method) (var 2) (deliver c (var 1) (var 0)) (var 0)))).
Definition shaped c send receive := UPair (prepare_send c send) (prepare_recv c receive).
Definition make c :=
  client (fresh Dictionary.actual (URecProd (var 0) (Machine.call (var 3) (shaped c (var 1) (var 0))))).
Definition named c index := shaped c (Dictionary.sender index) (Dictionary.receiver index).
Lemma shift_sub s x:subst_uv(up_uv_uv s)(ren_uv shift x)=ren_uv shift(subst_uv s x).
Proof. rewrite renSubst_uv,substRen_uv;apply ext_uv;reflexivity. Qed.
Lemma shift_apply x v:subst_uv(scons v var_uv)(ren_uv shift x)=x.
Proof. rewrite renSubst_uv;apply idSubst_uv;reflexivity. Qed.
Lemma prepare_send_sub c σ s:subst_uv σ (prepare_send c s)=prepare_send c (subst_uv σ s).
Proof. unfold prepare_send,client,Machine.call;cbn;rewrite shift_sub,embed_sub;reflexivity. Qed.
Lemma deliver_sub c σ y n:subst_uv σ(deliver c y n)=deliver c (subst_uv σ y)(subst_uv σ n).
Proof. unfold deliver,client;cbn;rewrite project_sub,!shift_sub;reflexivity. Qed.
Lemma prepare_recv_sub c σ r:subst_uv σ(prepare_recv c r)=prepare_recv c (subst_uv σ r).
Proof. unfold prepare_recv,client,Encoding.call3,Encoding.call2,Encoding.call;cbn [subst_uv subst_uc];rewrite substitute_3,deliver_sub;reflexivity. Qed.
Lemma shaped_sub c σ s r:subst_uv σ (shaped c s r)=shaped c (subst_uv σ s)(subst_uv σ r).
Proof. unfold shaped;cbn [subst_uv];rewrite prepare_send_sub,prepare_recv_sub;reflexivity. Qed.
Lemma make_closed c:closedV(make c).
Proof. intro σ;unfold make,client;cbn [subst_uv subst_uc];rewrite (fresh_sub _ closed_actual);cbn [subst_uv subst_uc Machine.call];rewrite shaped_sub;reflexivity. Qed.
Lemma named_closed c n:closedV(named c n).
Proof.
 intro σ;unfold named;rewrite shaped_sub;unfold Dictionary.sender,Dictionary.receiver.
 rewrite (closed_value_at _ _ (cons_closed _ _ (close_label n) close_methods)),
 (closed_value_at _ _ (cons_closed _ _ (close_label n) close_methods));reflexivity.
Qed.
(* A call to the wrapped allocator consumes the same fresh-name request as
   the underlying method and returns the wrapped key. *)
Lemma alloc_codec c k b:
 implements k (Encoding.fresh (make c) b) (assert_mark 0 (read (fun n=>resume k (usubst1 b (named c n))))).
Proof.
 unfold Encoding.fresh at 1;fold(client b);fold Machine.call.
 unfold make;intros s o;rewrite apply_client.
 unfold usubst1;rewrite (fresh_sub _ closed_actual);cbn [subst_uc subst_uv Machine.call];rewrite shaped_sub.
 rewrite (Dictionary.alloc k _ s o).
 destruct s as [|[a|a|h] s];cbn [run];try reflexivity.
 destruct s as [|[q|q|h] s];cbn [run];try reflexivity.
 apply and_iff_compat_l;unfold usubst1;cbn [subst_uc subst_uv var scons up_uv_uv funcomp].
 rewrite shaped_sub.
 change (scons (key q) var_uv var_zero) with (UPair (Dictionary.sender q)(Dictionary.receiver q)).
 rewrite (pure_step _ _ (plug_step k _ _ (US_RecProd _ _ _))).
 unfold usubst2;cbn [subst_uc subst_uv var scons up_uv_uv funcomp];rewrite shaped_sub.
 fold (named c q). unfold Machine.call. rewrite ?substRen_uv,?renSubst_uv.
 lazymatch goal with |- observes _ (plug _ (UApp(UForce ?d) _)) _ <-> _=> replace d with (client b)
  by (change (client b=subst_uv (scons (Dictionary.receiver q)(scons(Dictionary.sender q)var_uv)) (subst_uv (up_uv_uv(up_uv_uv(scons(key q)var_uv))) (ren_uv shift (ren_uv shift (ren_uv shift (client b))))));
      rewrite !substSubst_uv,!renSubst_uv;symmetry;apply idSubst_uv;reflexivity) end.
 apply apply_client.
Qed.

Lemma sender_args c f x k t o:
 observes t (plug k (Machine.call(prepare_send c f)x)) o <->
 observes t (plug k (Machine.call f(embed_payload c x))) o.
Proof. unfold prepare_send;rewrite apply_client;unfold usubst1,Machine.call;cbn [subst_uc subst_uv];rewrite shift_apply,embed_sub;reflexivity. Qed.
Lemma deliver_args c y n x k t o:
 observes t (plug k (Machine.call(deliver c y n)x)) o <->
 observes t (plug k (project_payload c x y n)) o.
Proof. unfold deliver;rewrite apply_client;unfold usubst1;rewrite project_sub,!shift_apply;reflexivity. Qed.
Lemma receiver_args c f p y n k t o:
 observes t (plug k (decode(prepare_recv c f)p y n)) o <->
 observes t (plug k (decode f p (deliver c y n) n)) o.
Proof.
 unfold prepare_recv,decode;match goal with |- observes _ (plug _ (UApp(UApp ?head _)_)) _ <-> ?rhs=>change(observes t(plug(y::n::k)head)o <->rhs) end.
 rewrite apply_client;cbn [usubst1 subst_uc];match goal with |- observes _ (plug _ ?head) _ <-> ?rhs=>change(observes t(plug(n::k)(UApp head y))o <->rhs) end.
 rewrite app_beta;cbn [usubst1 subst_uc];match goal with |-observes _ (plug _ ?head) _ <-> ?rhs=>change(observes t(plug k(UApp head n))o <->rhs) end;rewrite app_beta.
 unfold usubst1,Encoding.call3,Encoding.call2,Encoding.call;cbn [subst_uc subst_uv].
 rewrite !deliver_sub;rewrite !substSubst_uv;unfold up3;rewrite renSubst_uv.
 lazymatch goal with |- observes _ (plug _ (UApp(UApp(UApp(UForce ?h)_)_)_)) _ <-> _=>replace h with f
 by (symmetry;apply idSubst_uv;reflexivity) end; cbn [var subst_uv var_zero];unfold funcomp,scons,up_uv_uv;cbn [subst_uv];rewrite ?renSubst_uv,?substSubst_uv,?renSubst_uv;asimpl;reflexivity.
Qed.
Lemma congruent_pure k s o x y:x ⤳* y->(observes s (plug k x) o <-> observes s (plug k y) o).
Proof. induction 1;[reflexivity|rewrite (pure_step _ _ (plug_step k _ _ H));apply IHusteps]. Qed.
Lemma open_methods s r t u x h m k l o :
 observes l (plug k (Encoding.request (UPair t u) (Encoding.packet (UPair s r) x) h m)) o <->
 observes l (plug k (UApp (Machine.call s x) (client (Encoding.body (UPair t u)(client h)(UThunk m))))) o.
Proof.
 unfold Encoding.request,Encoding.inspect,Encoding.packet,Encoding.call,Machine.call.
 rewrite (pure_step _ _ (plug_step k _ _ (US_App _ _ _ (US_Force _)))).
 rewrite (pure_step _ _ (plug_step k _ _ (US_App _ _ _ (US_RecProd _ _ _)))).
 unfold usubst2,Encoding.up2;cbn [subst_uc subst_uv scons];rewrite renSubst_uv.
 match goal with |-context[ subst_uv ?f x]=>replace(subst_uv f x)with x by (symmetry;apply idSubst_uv;reflexivity) end.
 reflexivity.
Qed.
Definition colored (c d:codec) p q x y n:= Encoding.request(named d q)(Encoding.packet(named c p)x)y n.
Lemma handle_color c d p q x y n k t o:
 observes t (plug k (colored c d p q x y n)) o <->
 run(assert_mark 1 (assert_mark p (assert_mark q (decide (resume k n) (resume k(project_payload d (embed_payload c x)(client y)(UThunk n))))))) t o.
Proof.
 unfold colored,named,shaped;rewrite open_methods.
 set(done:=client (Encoding.body _ _ _)).
 match goal with |- _ <-> ?rhs=>change(observes t (plug (done::k)(Machine.call(prepare_send c (Dictionary.sender p))x)) o <->rhs) end.
 rewrite sender_args;match goal with |- _ <-> ?rhs=>change(observes t(plug k(UApp(Machine.call(Dictionary.sender p)(embed_payload c x))done))o <->rhs) end.
 rewrite (Dictionary.send_round k p (embed_payload c x) done t o);cbn [run];unfold done;rewrite decode_pair,receiver_args,(Dictionary.recv_round k q p (embed_payload c x)(deliver d (client y)(UThunk n))(UThunk n) t o).
 destruct t as [|[z|z|h] t];cbn [run];try reflexivity.
 destruct t as [|[a|a|h] t];cbn [run];try reflexivity.
 destruct t as [|[b|b|h] t];cbn [run];try reflexivity.
 destruct t as [|[v|v|[]] t];cbn [run];try reflexivity;rewrite ?deliver_args,?force_thunk;reflexivity.
Qed.
Lemma legal_cast (shape:nat->codec) i tape p q x y n k o:valid i tape->
 (observes tape(plug k (colored (shape p)(shape q)p q x y n))o <->
 exists s,tape=Dictionary.word(test p q)s /\ observes s(plug k (if Nat.eqb p q then usubst1 y x else n))o).
Proof.
 intros T;rewrite handle_color;inversion T as [i₀|i₀ tail H|i₀ a b tail H];subst;cbn [Dictionary.word run].
 - split;[contradiction|intros (? & E & _);discriminate].
 - split;[intros [bad _];discriminate|intros (? & E & _);discriminate].
 - split.
   + intros [_ [Ea [Eb Found]]];subst a b;eexists;split;[reflexivity|destruct(Nat.eqb_spec p q)].
     * subst;cbn [run] in *;rewrite (congruent_pure _ _ _ _ _ (roundtrip _ _ _ _)),apply_client in Found;exact Found.
     * exact Found.
   + intros (? & E & Found);inversion E;subst;repeat split;destruct(Nat.eqb_spec p q).
     * subst;cbn [run] in *;rewrite (congruent_pure _ _ _ _ _ (roundtrip _ _ _ _)),apply_client;exact Found.
     * exact Found.
Qed.
