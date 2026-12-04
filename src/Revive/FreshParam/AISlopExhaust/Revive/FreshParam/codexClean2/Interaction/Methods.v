(* The complete dialogue performed by each method of a generated key.
   A leaf displays both the resume stack and the computation run there. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Derived Erase.
From Revive.FreshParam.codexClean2.Interaction Require Export Dictionary Dialogue.
Import ListNotations.

Definition code ρ m := subst_uc ρ (erc m).
Definition value_at ρ v := subst_uv ρ (erv v).
Definition client b := UThunk (ULam b).
Definition blank_out := erv (blankOut 0).
Definition blank_in := erv (blankIn 0).
Definition represent x := UThunk (ULam (call (var_uv 0) (ren_uv shift x))).
Definition take_after k yes := UThunk (ULam
  (call (ren_uv shift (escape k)) (UThunk (call (ren_uv shift yes) (var_uv 0))))).

Definition frame birth k caller :=
  scons (label birth) (scons (escape k) (scons caller Model.methods)).
Definition entry := invoke (service_slots 3) (Code.slot 1) (Code.slot 2) 0.
Definition loop ρ := UThunk (code ρ entry).
Definition installed ρ p out saved :=
  scons saved (scons out (scons (label p) (scons (loop ρ) ρ))).
Definition send_code :=
  transmit (service_slots 7) (Code.slot 5) (Code.slot 3) (Code.slot 2) (Code.slot 1) 0.
Definition receive_code :=
  project (service_slots 7) (Code.slot 5) (Code.slot 3) (Code.slot 2) (Code.slot 0) 0.
Definition sender ρ p out saved := value_at (installed ρ p out saved) send_code.
Definition receiver ρ p out saved := value_at (installed ρ p out saved) receive_code.
Definition dict ρ p out saved := UPair (sender ρ p out saved) (receiver ρ p out saved).
Definition install k caller p := call caller (dict (frame p k caller) p blank_out blank_in).
Definition decode f v yes no := UApp (UApp (call f v) yes) no.

(* Erasing a source binder after closing its environment. *)
Lemma instantiate ρ m x :
  usubst1 (subst_uc (up_uv_uv ρ) m) x = subst_uc (scons x ρ) m.
Proof.
  unfold usubst1; rewrite substSubst_uc. apply ext_uc; intros [|i]; cbn; auto.
  unfold funcomp, up_uv_uv, scons. cbn; rewrite renSubst_uv. apply idSubst_uv; reflexivity.
Qed.

Lemma beta_code k A ρ b x d :
  implements k (code (scons x ρ) b) d ->
  implements k (UApp (code ρ (Lam A b)) x) d.
Proof.
  intros H; eapply expands; [apply US_Beta|].
  unfold code; cbn [erc subst_uc]. rewrite instantiate. exact H.
Qed.

Ltac enter_lambda :=
  lazymatch goal with |- implements ?k (UApp (code ?env ?body) ?x) ?d =>
    let head := eval hnf in body in
    lazymatch head with
    | TLamV ?b => change (implements k (UApp (code env b) x) d); enter_lambda
    | TLamC ?b => change (implements k (UApp (code env b) x) d); enter_lambda
    | Lam ?A ?b => eapply (beta_code k A env b x d)
    end
  end.

Lemma force_code k ρ b x d :
  implements k (UApp (code ρ b) x) d ->
  implements k (call (value_at ρ (VThunk b)) x) d.
Proof. intros H. eapply expands; [apply US_App, US_Force|exact H]. Qed.

Lemma fix_code k ρ B b d :
  implements k (code (scons (UThunk (code ρ (Fix B b))) ρ) b) d ->
  implements k (code ρ (Fix B b)) d.
Proof.
  intros H; eapply expands; [apply US_Fix|]. unfold code; cbn [erc subst_uc]. rewrite instantiate. exact H.
Qed.

Lemma enter_client k x b d : implements k (usubst1 b x) d -> implements k (call (client b) x) d.
Proof. intro H; apply expands with (n:=UApp (ULam b) x); [apply US_App, US_Force|]. eapply expands; [apply US_Beta|exact H]. Qed.

Lemma entering k ρ p out saved d :
  implements k (call (ρ 2) (dict ρ p out saved)) d ->
  implements k (UApp (UApp (UApp (code ρ entry) (label p)) out) saved) d.
Proof.
  intro H. change (implements (label p :: out :: saved :: k) (code ρ entry) d).
  unfold entry at 1. apply fix_code.
  do 3 (lazymatch goal with |- implements (?x :: ?k) ?m ?d =>
    change (implements k (UApp m x) d); apply beta_code end).
  exact H.
Qed.

Lemma mark_code k ρ i n B m d : ρ i = label n -> implements k (code ρ m) d ->
  implements k (code ρ (App (TAppC (Force (var_vl i)) B) (VThunk m))) (assert_mark n d).
Proof.
  intros E H. change (implements k (call (ρ i) (UThunk (code ρ m))) (assert_mark n d)). rewrite E.
  eapply refines with (m:=call _ _) (n:=emit n (code ρ m)); [|apply emits, H].
  intros s o. unfold label. rewrite app_force, (guard_response n (code ρ m) k s o), emit_iff.
  cbn [marking]. split; [intros ([] & t & -> & R); eauto|intros (t & -> & R); exists tt, t; split; [reflexivity|exact R]].
Qed.

Lemma choice_code k ρ i B m n l r : ρ i = UThunk chooser ->
  implements k (code ρ m) l -> implements k (code ρ n) r ->
  implements k (code ρ (App (App (TAppC (Force (var_vl i)) B) (VThunk m)) (VThunk n))) (decide l r).
Proof.
  intros E L R. change (implements k (UApp (call (ρ i) (UThunk (code ρ m))) (UThunk (code ρ n))) (decide l r)).
  rewrite E. eapply refines with (h:=k) (n:=branch (code ρ m) (code ρ n)); [|apply decides; assumption].
  intros s o. unfold call. rewrite (pure_step _ _ (plug_step k _ _ (US_App _ _ _ (US_App _ _ _ (US_Force _))))).
  rewrite (choose_response (code ρ m) (code ρ n) k s o), branch_iff. reflexivity.
Qed.

Lemma read_code k ρ i A B b d : ρ i = UThunk reader ->
  (forall n, implements k (code (scons (label n) ρ) b) (d n)) ->
  implements k (code ρ (App (TAppC (Force (var_vl i)) B) (VThunk (Lam A b)))) (read d).
Proof.
  intros E H. change (implements k (call (ρ i) (value_at ρ (VThunk (Lam A b)))) (read d)). rewrite E.
  eapply expands; [apply US_App, US_Force|]. eapply expands; [apply US_Beta|].
  apply supplies. intro n. apply force_code. enter_lambda. apply H.
Qed.

Lemma capture_code k ρ i A B b d : ρ i = UThunk controller ->
  implements k (code (scons (escape k) ρ) b) d ->
  implements k (code ρ (App (TAppC (Force (var_vl i)) B) (VThunk (Lam A b)))) d.
Proof.
  intros E H. change (implements k (call (ρ i) (value_at ρ (VThunk (Lam A b)))) d). rewrite E.
  eapply expands; [apply US_App, US_Force|]. eapply expands; [apply US_Beta|].
  apply calls, force_code, beta_code, H.
Qed.

Lemma jump_code k h ρ i B b d : ρ i = escape h -> implements h (code ρ b) d ->
  implements k (code ρ (App (TAppC (Force (var_vl i)) B) (VThunk b))) d.
Proof.
  intros E H. change (implements k (call (ρ i) (UThunk (code ρ b))) d). rewrite E. apply jumps, H.
Qed.

(* Opened bodies of the two methods, relative to their calling environments. *)
Definition send_body := send (service_slots 9) (Code.slot 7) (Code.slot 5)
  (Code.slot 4) (Code.slot 3) (Code.slot 1) (Code.slot 0) 0.
Definition receive_body := receive (service_slots 10) (Code.slot 8) (Code.slot 6)
  (Code.slot 5) (Code.slot 3) (Code.slot 1) (Code.slot 0) 0.
Definition create_body := save_stack (service_slots 1) (start (service_slots 1) (Code.slot 0)) 0.

Lemma send_enters ρ p out saved x cont k d :
  implements k (code (scons cont (scons x (installed ρ p out saved))) send_body) d ->
  implements k (UApp (call (sender ρ p out saved) x) cont) d.
Proof.
  intro H. change (implements (cont :: k) (call (value_at (installed ρ p out saved) send_code) x) d).
  apply force_code. apply beta_code.
  lazymatch goal with |- implements (?a :: ?k) ?m ?d => change (implements k (UApp m a) d) end.
  enter_lambda. exact H.
Qed.

Lemma receive_enters ρ p out saved src yes no k d :
  implements k (code (scons no (scons yes (scons src (installed ρ p out saved)))) receive_body) d ->
  implements k (decode (receiver ρ p out saved) src yes no) d.
Proof.
  intro H. change (implements (yes :: no :: k) (call (value_at (installed ρ p out saved) receive_code) src) d).
  apply force_code, beta_code.
  do 2 (lazymatch goal with |- implements (?a :: ?k) ?m ?d =>
    change (implements k (UApp m a) d); enter_lambda end).
  exact H.
Qed.

Lemma create_enters caller k d :
  implements k (code (scons caller Model.methods) create_body) d ->
  implements k (call actual caller) d.
Proof.
  intro H. change (implements k (call (value_at Model.methods allocator) caller) d).
  apply force_code. enter_lambda. exact H.
Qed.

Theorem create_dialogue k caller :
  implements k (call actual caller) (assert_mark 0 (read (fun p => resume k (install k caller p)))).
Proof.
  apply create_enters. eapply capture_code; [reflexivity|].
  eapply mark_code; [reflexivity|]. eapply read_code; [reflexivity|]. intro p.
  apply entering, leaf.
Qed.

Lemma restart k ρ q out saved d :
  implements k (call (ρ 2) (dict ρ q out saved)) d ->
  implements k (UApp (UApp (call (loop ρ) (label q)) out) saved) d.
Proof. intro H. eapply expands; [apply US_App, US_App, US_App, US_Force|]. apply entering, H. Qed.

Definition sending birth home caller p out x cont k :=
  assert_mark 1 (assert_mark p
    (decide (resume k (call cont (label p)))
      (decide (resume k (call out x))
        (read (fun q => resume home (call caller
          (dict (frame birth home caller) q blank_out (represent x)))))))).

Theorem send_dialogue birth home caller p out saved x cont k :
  implements k (UApp (call (sender (frame birth home caller) p out saved) x) cont)
             (sending birth home caller p out x cont k).
Proof.
  unfold sending. apply send_enters.
  eapply mark_code; [reflexivity|]. eapply mark_code; [reflexivity|].
  eapply choice_code; [reflexivity|apply leaf|]. eapply choice_code; [reflexivity|apply leaf|].
  eapply read_code; [reflexivity|]. intro q. eapply jump_code; [reflexivity|].
  apply (restart home (frame birth home caller) q blank_out (represent x)), leaf.
Qed.

Definition receiving birth home caller p saved yes no k :=
  assert_mark 2 (assert_mark p
    (decide (resume k (UForce no))
      (decide (resume k (UApp (UForce saved) yes))
        (read (fun q => resume home (call caller
          (dict (frame birth home caller) q (take_after k yes) blank_in))))))).

Theorem receive_dialogue birth home caller p out saved src yes no k :
  implements k (decode (receiver (frame birth home caller) p out saved) (label src) yes no)
             (receiving birth home caller p saved yes no k).
Proof.
  unfold receiving. apply receive_enters.
  eapply mark_code; [reflexivity|]. eapply mark_code; [reflexivity|].
  eapply choice_code; [reflexivity|apply leaf|].
  eapply choice_code; [reflexivity|apply leaf|].
  eapply read_code; [reflexivity|]. intro q. eapply capture_code; [reflexivity|].
  eapply jump_code; [reflexivity|].
  apply (restart home (frame birth home caller) q (take_after k yes) blank_in), leaf.
Qed.

Lemma reply_saved h k x yes s o :
  observes s (plug h (call (take_after k yes) x)) o <-> observes s (plug k (call yes x)) o.
Proof.
  unfold take_after. rewrite app_force, app_beta. unfold usubst1, call.
  cbn [subst_uc subst_uv scons]. rewrite !renSubst_uv.
  repeat match goal with |- context [subst_uv ?e ?v] =>
    replace (subst_uv e v) with v by (symmetry; apply idSubst_uv; reflexivity) end.
  apply escape_law.
Qed.

Lemma payload_saved k x yes s o :
  observes s (plug k (UApp (UForce (represent x)) yes)) o <-> observes s (plug k (call yes x)) o.
Proof.
  unfold represent. rewrite (pure_step _ _ (plug_step k _ _ (US_App _ _ _ (US_Force _)))).
  rewrite app_beta. unfold usubst1, call. cbn [subst_uc subst_uv scons]. rewrite renSubst_uv.
  match goal with |- context [subst_uv ?e x] =>
    replace (subst_uv e x) with x by (symmetry; apply idSubst_uv; reflexivity) end.
  reflexivity.
Qed.

Definition spin := UFix (UForce (var_uv 0)).
Lemma spin_never s k o : ~ observes s (plug k spin) o.
Proof.
  apply diverges_silently. set (m := plug k spin). set (n := plug k (UForce (UThunk spin))).
  assert (to_n : m ⤳ n) by (unfold m,n; apply plug_step, US_Fix).
  assert (to_m : n ⤳ m) by (unfold m,n; apply plug_step, US_Force).
  assert (I : forall q p, q ⤳* p -> q = m \/ q = n -> p = m \/ p = n).
  { intros q p steps. induction steps as [q | q u p step _ IH]; [tauto|].
    intros [-> | ->]; apply IH; [right|left]; eapply ustep_det; eassumption. }
  intros p steps. destruct (I _ _ steps (or_introl eq_refl)) as [-> | ->]; eauto.
Qed.

Lemma blank_sender s k x o : ~ observes s (plug k (call blank_out x)) o.
Proof.
  unfold blank_out. change (~ observes s (plug k (call (UThunk (ULam spin)) x)) o).
  rewrite app_force, app_beta. apply spin_never.
Qed.

Lemma blank_receiver s k yes o : ~ observes s (plug k (UApp (UForce blank_in) yes)) o.
Proof.
  change (~ observes s (plug k (call (UThunk (ULam spin)) yes)) o).
  rewrite app_force, app_beta. apply spin_never.
Qed.
