(* Can a pure PL allocator carry all its state in a value of type S?
   Suppose it takes an initial state and returns a new state and a key.
   The key's encoder and decoder thread S through a common wire type W.

   The client below makes two allocations from the same saved state, first
   at an abstract X and then at Bool. It feeds the first encoder's wire and
   state into the second decoder. Both allocations execute the same erased
   program. Successful round trips for true and false would let the client
   distinguish two values of the abstract type.

   no_PL_state_implementation quantifies over S, W and the implementation.
   It requires one successful allocation and two successful round trips.
   The decoder may fail on every other input. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Derived Erase.
From Revive.FreshParam.codexClean2.Target Require Import Wire Language.
From Revive.FreshParam.codexClean2.Source Require Import Soundness.
Import ListNotations.

Module Pure <: OBSERVATIONS.
  Definition experiments := pure_observations.
End Pure.
Module Rules := WireRules Pure.
Import Rules.PL.

Definition X := var_vty 0.
Definition action S A B := TArr A (TArr S B).
Definition key S W A :=
  TProd (TU (action S A (FTy (TProd S W))))
        (TU (action S W (opt (TProd S A)))).
Definition lift_type := ren_vty shift id.
Definition allocator_type S W :=
  TU (TAllV (TArr (lift_type S)
    (FTy (TProd (lift_type S) (key (lift_type S) (lift_type W) X))))).

Lemma instantiate_lift A T : subst_vty (scons A var_vty) var_cty (lift_type T) = T.
Proof. unfold lift_type; rewrite renSubst_vty; apply idSubst_vty; reflexivity. Qed.

Lemma instantiate_allocator S W A :
  vinst (TArr (lift_type S)
     (FTy (TProd (lift_type S) (key (lift_type S) (lift_type W) X)))) A =
  TArr S (FTy (TProd S (key S W A))).
Proof.
  unfold vinst, key, action; cbn [subst_vty subst_cty].
  rewrite Fsub; cbn [subst_vty subst_cty]; rewrite Fsub, opt_sub.
  cbn [subst_vty subst_cty]; rewrite !instantiate_lift; reflexivity.
Qed.

Definition invoke f x := UApp (UForce f) x.
Definition perform f x state := UApp (invoke f x) state.
Definition callback body := UThunk (ULam body).
Definition bind m body := UApp m (callback body).
Definition on_success m body := UApp (bind m body) (UThunk UErr).

(* During a pair elimination, variable zero is its second component.
   The open experiment starts with [input; allocator; initial state]. *)
Definition observe_payload := URecProd (var_uv 0) (UHalt (var_uv 0)).
Definition decode := URecProd (var_uv 5)
  (on_success (perform (var_uv 0) (var_uv 2) (var_uv 3)) observe_payload).
Definition encode := URecProd (var_uv 3)
  (bind (perform (var_uv 1) (var_uv 8) (var_uv 6)) (URecProd (var_uv 0) decode)).
Definition allocate_again := URecProd (var_uv 0)
  (bind (invoke (var_uv 4) (var_uv 5)) (URecProd (var_uv 0) encode)).
Definition experiment := bind (invoke (var_uv 1) (var_uv 2)) allocate_again.

Lemma issue G a v S W A : rawV G a a (allocator_type S W) -> rawV G v v S ->
  rawC G (invoke a v) (invoke a v) (FTy (TProd S (key S W A))).
Proof.
  intros H V; unfold invoke; eapply c_app; [|exact V].
  rewrite <- instantiate_allocator; apply c_tappV, c_force, H.
Qed.

Lemma method G f x s S A B :
  rawV G f f (TU (action S A B)) -> rawV G x x A -> rawV G s s S ->
  rawC G (perform f x s) (perform f x s) B.
Proof.
  intros F V T; unfold perform, invoke; eapply c_app; [|exact T].
  eapply c_app; [apply c_force, F|exact V].
Qed.

Lemma test_option G A m body :
  rawC G m m (opt A) -> rawC (A :: G) body body TObs ->
  rawC G (on_success m body) (on_success m body) TObs.
Proof.
  intros M K; unfold on_success, bind, callback; eapply c_app; [|apply v_thunk, raw_err].
  eapply c_app; [|apply v_thunk, c_lam, K].
  rewrite <- (Rules.option_inst A TObs); apply c_tappC, M.
Qed.

Lemma experiment_typed S W : rawC [X; allocator_type S W; S] experiment experiment TObs.
Proof.
  unfold experiment, allocate_again, encode, decode, observe_payload, bind, callback.
  Local Ltac variable := apply raw_var; reflexivity.
  eapply Rules.run_producer with (A := TProd S (key S W X)); [apply issue; variable|].
  eapply c_recProd; [variable|].
  eapply Rules.run_producer with (A := TProd S (key S W TBool)); [apply issue; variable|].
  eapply c_recProd; [variable|]. eapply c_recProd; [variable|].
  eapply Rules.run_producer with (A := TProd S W); [eapply method with (A := X); variable|].
  eapply c_recProd; [variable|]. eapply c_recProd; [variable|].
  apply (test_option _ (TProd S TBool)); [eapply method with (A := W); variable|].
  eapply c_recProd; [variable|apply c_halt; variable].
Qed.

(* A successful producer supplies its result to every continuation.
   A successful decoder takes the first of its two continuations. *)
Definition yields m v := forall k, UApp m k ⤳* invoke k v.
Definition accepts m v := forall yes no, UApp (UApp m yes) no ⤳* invoke yes v.
Definition roundtrip send receive state x :=
  exists middle wire final,
   yields (perform send x state) (UPair middle wire) /\
   accepts (perform receive wire middle) (UPair final x).

Lemma invoke_body γ body v :
  invoke (callback (subst_uc (up_uv_uv γ) body)) v ⤳* subst_uc (scons v γ) body.
Proof.
  eapply USt_step; [apply US_App, US_Force|].
  eapply USt_step; [apply US_Beta|]; rewrite usubst1_up; constructor.
Qed.

Lemma bind_value γ m body v : yields (subst_uc γ m) v ->
  subst_uc γ (bind m body) ⤳* subst_uc (scons v γ) body.
Proof. intros H; eapply usteps_trans; [apply H|apply invoke_body]. Qed.
Lemma accept_value γ m body v : accepts (subst_uc γ m) v ->
  subst_uc γ (on_success m body) ⤳* subst_uc (scons v γ) body.
Proof. intros H; eapply usteps_trans; [apply H|apply invoke_body]. Qed.
Lemma open_pair γ i a b body : γ i = UPair a b ->
  subst_uc γ (URecProd (var_uv i) body) ⤳* subst_uc (scons b (scons a γ)) body.
Proof.
  intro E; cbn [subst_uc subst_uv]; rewrite E.
  eapply USt_step; [apply US_RecProd|]; rewrite usubst2_up; constructor.
Qed.

Definition inputs x a s := scons x (scons a (scons s var_uv)).
Lemma experiment_runs a s initial send receive x :
  yields (invoke a s) (UPair initial (UPair send receive)) ->
  roundtrip send receive initial x -> subst_uc (inputs x a s) experiment ⤳* UHalt x.
Proof.
  intros A (mid & w & last & enc & dec); unfold experiment, allocate_again, encode, decode, observe_payload.
  eapply usteps_trans; [apply bind_value; exact A|].
  eapply usteps_trans; [apply open_pair; reflexivity|].
  eapply usteps_trans; [apply bind_value; exact A|].
  do 2 (eapply usteps_trans; [apply open_pair; reflexivity|]).
  eapply usteps_trans; [apply bind_value; exact enc|].
  do 2 (eapply usteps_trans; [apply open_pair; reflexivity|]).
  eapply usteps_trans; [apply accept_value; exact dec|].
  eapply usteps_trans; [apply open_pair; reflexivity|constructor].
Qed.

Definition total : VPER.
Proof. refine {| Model.vper := fun _ _ => True |}; firstorder. Defined.
Definition environment := PEnv (fun _ => total) (fun _ => obsC).

Lemma observe_ground : perp (Lift obs_rel) [] [].
Proof.
  intros m n [[D E] | [[[M _] [N _]] | (t & u & [M _] & [N _] & _ & _ & b & -> & -> & _)]] [o O].
  all: change (m ⇓ o <-> n ⇓ o).
  - split; intro H; exfalso; [exact (ueval_not_div _ _ H D)|exact (ueval_not_div _ _ H E)].
  - rewrite (ueval_steps _ _ _ M), (ueval_steps _ _ _ N); reflexivity.
  - rewrite (ueval_steps _ _ _ M), (ueval_steps _ _ _ N); reflexivity.
Qed.

Lemma indistinguishable_inputs S W a s :
  rawV [] a a (allocator_type S W) -> rawV [] s s S ->
  Grel (diag environment) [X; allocator_type S W; S] (inputs UTru a s) (inputs UFls a s).
Proof.
  intros A T.
  assert (empty : Grel (diag environment) [] var_uv var_uv) by (intros [|i] B H; discriminate).
  pose proof (A _ _ _ (wf_diag environment) empty) as allocator. rewrite !instId'_uv in allocator.
  pose proof (T _ _ _ (wf_diag environment) empty) as state. rewrite !instId'_uv in state.
  unfold inputs. apply Grel_cons; [|exact I|exact I|exact I].
  apply Grel_cons; [|exact allocator|apply diag_domV, allocator|apply diag_domV, allocator].
  apply Grel_cons; [exact empty|exact state|apply diag_domV, state|apply diag_domV, state].
Qed.

Theorem no_uniform_state_allocator S W a s initial send receive :
  rawV [] a a (allocator_type S W) -> rawV [] s s S ->
  yields (invoke a s) (UPair initial (UPair send receive)) ->
  roundtrip send receive initial UTru -> roundtrip send receive initial UFls -> False.
Proof.
  intros A T alloc tru fls. pose proof (indistinguishable_inputs _ _ _ _ A T) as inputs_related.
  assert (O : obs (UHalt UTru)) by (unfold obs; auto).
  pose proof (experiment_typed S W _ _ _ (wf_diag environment) inputs_related [] []
    observe_ground (exist _ (UHalt UTru) O)) as equal.
  change (subst_uc (inputs UTru a s) experiment ⇓ UHalt UTru <->
          subst_uc (inputs UFls a s) experiment ⇓ UHalt UTru) in equal.
  rewrite (ueval_steps _ _ _ (experiment_runs _ _ _ _ _ _ alloc tru)),
          (ueval_steps _ _ _ (experiment_runs _ _ _ _ _ _ alloc fls)) in equal.
  assert (yes : UHalt UTru ⇓ UHalt UTru) by (split; constructor).
  assert (no : UHalt UFls ⇓ UHalt UFls) by (split; constructor).
  pose proof (ueval_det _ _ _ no (proj1 equal yes)); discriminate.
Qed.

Corollary no_PL_state_implementation S W allocator state initial send receive :
  [] ⊢PLv allocator : allocator_type S W -> [] ⊢PLv state : S ->
  yields (invoke (erv allocator) (erv state)) (UPair initial (UPair send receive)) ->
  roundtrip send receive initial UTru -> roundtrip send receive initial UFls -> False.
Proof.
  intros A T; apply (no_uniform_state_allocator S W (erv allocator) (erv state) initial send receive);
  unfold rawV; intros; [eapply (proj1 fundamental _ _ _ _ A)|eapply (proj1 fundamental _ _ _ _ T)]; eassumption.
Qed.

Print Assumptions no_PL_state_implementation.
