From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived Erase.
From Revive.FreshParam.codexClean2.Interaction Require Import Packets.
From Revive.FreshParam.codexClean2.Target Require Encoding Wire.
Import ListNotations Code PL.

(* A common wire for keys at one payload type. A key labels and sends the
   actual value. Its receiver checks the two labels before delivering it. *)
Definition Wire A := TProd guard A.
Definition Key W A := Language.dictionary (Wire W) A.
Definition X := var_vty 0.
Local Notation wire := (Wire X).
Local Notation keyty := (Key X).
Definition unpack (p : Code.value) b : Code.computation :=
  fun d => RecProd (p d) (b (Code.bound d) (Code.bound (S d)) (S (S d))).
Definition send (name : Code.value) :=
  thunk (lam X (fun x => return_ wire (pair name x))).
Definition recv (compare name choose_branch : Code.value) :=
  thunk (lam wire (fun incoming => poly (lam (TU (TArr X Q)) (fun yes =>
    lam (TU Q) (fun no => unpack incoming (fun src x =>
      at_answer compare (at_answer src (at_answer name (choose choose_branch (force no) (apply yes x)))))))))).
Definition make_key compare name choose_branch := pair (send name) (recv compare name choose_branch).
Definition allocation := poly (lam (TU (TArr (keyty X) Q)) (fun done =>
  at_answer (slot 3) (app (inst (force (slot 2)) Q) (thunk (lam guard (fun name =>
    apply done (make_key (slot 4) name (slot 1)))))))).
Definition allocator := VThunk (TLamV (allocation 0)).

Definition allocation_ty := TU (TAllV (FTy (Key X X))).
Lemma allocator_typed : capabilities ⊢PLv allocator : allocation_ty.
Proof. tc. Qed.
Definition actual := value_at methods allocator.
Lemma actual_typed η : vdom (tPV (semV allocation_ty) η) actual.
Proof. exact (fund_val _ _ _ η methods methods allocator_typed (methods_typed η)). Qed.
Lemma closed_actual : Encoding.closedV actual.
Proof. apply closed_value_at,close_methods. Qed.
Definition env n := scons (label n) methods.
Definition sender n := value_at (env n) (send (slot 0) 0).
Definition receiver n := value_at (env n) (recv (slot 5) (slot 0) (slot 2) 0).
Definition key n := UPair (sender n) (receiver n).
Lemma closed_keys n : Encoding.closedV (key n).
Proof. intros σ; unfold key,sender,receiver; cbn [subst_uv]; f_equal;
  apply closed_value_at, cons_closed; auto using close_methods,close_label. Qed.

Ltac code_at k m := lazymatch goal with |- implements _ _ ?d =>
  change (implements k m d) end.
Ltac move_arguments := lazymatch goal with |- implements (?a :: ?k) ?m ?d =>
  change (implements k (UApp m a) d); enter_lambda end.
Lemma alloc k b :
  implements k (Encoding.fresh actual b) (assert_mark 0 (read (fun n => resume k (usubst1 b (key n))))).
Proof.
  code_at k (Machine.call (value_at methods allocator) (client b)).
  apply force_code. enter_lambda. eapply mark_code; [reflexivity|]. eapply read_code; [reflexivity|].
  intro n. code_at k (Machine.call (client b) (key n)).
  apply enter_client, leaf.
Qed.

Lemma send_round k n x done :
  implements k (UApp (Machine.call (sender n) x) done)
    (resume k (Machine.call done (UPair (label n) x))).
Proof.
  code_at (done :: k) (Machine.call (value_at (env n) (send (slot 0) 0)) x).
  apply force_code. enter_lambda.
  move_arguments. apply leaf.
Qed.

Lemma instantiate_pair ρ m a b :
  usubst2 (subst_uc (up_uv_uv (up_uv_uv ρ)) m) a b =
  subst_uc (scons b (scons a ρ)) m.
Proof.
  unfold usubst2; rewrite substSubst_uc. apply ext_uc; intros [|[|i]]; cbn; auto.
  unfold funcomp, up_uv_uv,scons; cbn. rewrite !renSubst_uv; apply idSubst_uv; reflexivity.
Qed.

Lemma unpack_code k ρ i a b m d : ρ i=UPair a b ->
  implements k (code (scons b (scons a ρ)) m) d ->
  implements k (code ρ (RecProd (var_vl i) m)) d.
Proof.
  intros E H; change (implements k (URecProd (ρ i) (subst_uc (up_uv_uv (up_uv_uv ρ)) (erc m))) d).
  rewrite E; eapply expands; [apply US_RecProd|]. rewrite instantiate_pair. exact H.
Qed.

Lemma recv_round k n p x yes no :
  implements k (decode (receiver n) (UPair (label p) x) yes no)
    (assert_mark 1 (assert_mark p (assert_mark n (decide
      (resume k (UForce no)) (resume k (Machine.call yes x)))))).
Proof.
  code_at (yes :: no :: k) (Machine.call (value_at (env n) (recv (slot 5) (slot 0) (slot 2) 0)) (UPair (label p) x)).
  apply force_code. enter_lambda.
  move_arguments; move_arguments.
  eapply unpack_code; [reflexivity|].
  do 3 (eapply mark_code; [reflexivity|]).
  eapply choice_code; [reflexivity|apply leaf|apply leaf].
Qed.

Definition cast src dst x yes no :=
  Encoding.request (key dst) (Encoding.packet (key src) x) yes no.
Definition continuation dst yes no :=
  client (Encoding.body (key dst) (client yes) (UThunk no)).
Lemma open_sender src dst x yes no k s o :
  observes s (plug k (cast src dst x yes no)) o <->
  observes s (plug k (UApp (Machine.call (sender src) x) (continuation dst yes no))) o.
Proof.
  unfold cast,Encoding.request,Encoding.inspect,Encoding.packet,Encoding.call,key at 1.
  rewrite (pure_step _ _ (plug_step k _ _ (US_App _ _ _ (US_Force _)))).
  rewrite (pure_step _ _ (plug_step k _ _ (US_App _ _ _ (US_RecProd _ _ _)))).
  unfold usubst2,Encoding.up2. cbn [subst_uc subst_uv scons]. rewrite renSubst_uv.
  match goal with |- context [subst_uv ?f x] =>
    replace (subst_uv f x) with x by (symmetry; apply idSubst_uv; reflexivity) end.
  reflexivity.
Qed.

Lemma cast_round src dst x yes no k s o :
  observes s (plug k (cast src dst x yes no)) o <->
    run (assert_mark 1 (assert_mark src (assert_mark dst
      (decide (resume k no) (resume k (usubst1 yes x)))))) s o.
Proof.
  rewrite open_sender, (send_round k src x (continuation dst yes no) s o).
  lazymatch goal with |- _ <-> ?rhs => change (observes s (plug k (Machine.call (client (Encoding.body (UPair (sender dst) (receiver dst))
    (client yes) (UThunk no))) (UPair (label src) x))) o <-> rhs) end.
  rewrite decode_pair, (recv_round k dst src x (client yes) (UThunk no) s o).
  destruct s as [|[tag|tag|h] s]; cbn [run]; try reflexivity.
  destruct s as [|[a|a|h] s]; cbn [run]; try reflexivity.
  destruct s as [|[b|b|h] s]; cbn [run]; try reflexivity.
  destruct s as [|[v|v|[]] s]; cbn [run]; try reflexivity;
    rewrite ?apply_client,?force_thunk; reflexivity.
Qed.

Inductive action := allocate (n : nat) | test (src dst : nat).
Definition word op s := match op with
  | allocate n => mark 0 :: supply n :: s
  | test i j => mark 1 :: mark i :: mark j :: answer (Nat.eqb i j) :: s
  end.

Lemma alloc_cons p k b s o :
  observes (word (allocate p) s) (plug k (Encoding.fresh actual b)) o <->
  observes s (plug k (usubst1 b (key p))) o.
Proof. rewrite (alloc k b _ o);cbn [word run];intuition. Qed.

Lemma cast_cons p q x yes no k s o :
  observes (word (test p q) s) (plug k (cast p q x yes no)) o <->
  observes s (plug k (if Nat.eqb p q then usubst1 yes x else no)) o.
Proof. rewrite cast_round. unfold word. cbn [run]. destruct (Nat.eqb p q); cbn [run]; intuition. Qed.

Lemma raw_gen G : rawV G actual actual allocation_ty.
Proof. exact (closed_value_self G actual allocation_ty closed_actual eq_refl actual_typed). Qed.
Lemma allocate_at G P : rawC G (UForce actual) (UForce actual) (FTy (Key P P)).
Proof.
  assert (E:vinst (FTy (Key X X)) P=FTy (Key P P)).
  { unfold vinst;unfold Key;rewrite Language.Fsub,Language.dictionary_sub;reflexivity. }
  rewrite <-E; apply c_tappV,c_force,raw_gen.
Qed.
