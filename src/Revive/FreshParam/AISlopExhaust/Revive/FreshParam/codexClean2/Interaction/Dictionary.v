(* A fresh key closes over one invocation at its representation type X.
   The encoder can save a value of X and the decoder can save a
   continuation expecting X. Both return to the invocation that created
   them. The finite observer selects when each saved operation is used. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived Erase.
From Revive.FreshParam.codexClean2.Interaction Require Export Model.
From Revive.FreshParam.codexClean2.Target Require Language.
Import PL ListNotations.

(* Named binders for the small PL program below. A variable occurrence uses
   its binding depth to compute its de Bruijn index when the code is built. *)
Module Code.
Definition value := nat -> vl.
Definition computation := nat -> cm.
Definition slot i : value := fun d => var_vl (d + i).
Definition bound i : value := fun d => var_vl (d - S i).
Definition lam A (body : value -> computation) : computation :=
  fun d => Lam A (body (bound d) (S d)).
Definition fix_ B (body : value -> computation) : computation :=
  fun d => Fix B (body (bound d) (S d)).
Definition poly (m : computation) : computation := fun d => TLamC (m d).
Definition thunk (m : computation) : value := fun d => VThunk (m d).
Definition force (v : value) : computation := fun d => Force (v d).
Definition app (f : computation) (v : value) : computation := fun d => App (f d) (v d).
Definition inst (m : computation) B : computation := fun d => TAppC (m d) B.
Definition pair (v w : value) : value := fun d => VPair (v d) (w d).
Definition apply (f x : value) := app (force f) x.
Definition at_answer f m := app (inst (force f) Q) (thunk m).
Definition apply3 f x y z := app (app (apply f x) y) z.
Definition choose f m n := app (at_answer f m) (thunk n).
Definition return_ A (x : value) : computation := fun d => ret A (x d).
Definition bottom B := fix_ B (fun self => force self).
End Code.

Import Code.
Definition X := var_vty 0.
Definition outbox := TU (TArr X (TAllC Q)).
Definition inbox := TU (FTy X).
Definition blankOut := thunk (lam X (fun _ => poly (bottom Q))).
Definition blankIn := thunk (poly (lam (TU (TArr X Q)) (fun _ => bottom Q))).

Record services := Services {
  control : value; choice : value; read_label : value;
  on_create : value; on_send : value; on_receive : value
}.
Definition service_slots offset :=
  Services (slot offset) (slot (1+offset)) (slot (2+offset))
           (slot (3+offset)) (slot (4+offset)) (slot (5+offset)).
Definition fresh_label api (body : value -> computation) :=
  app (inst (force (read_label api)) Q) (thunk (lam guard body)).
Definition save_stack api (body : value -> computation) :=
  at_answer (control api) (lam (escapeTy Q) body).

(* Pass the label, use a saved receiver, or replay the allocating call
   with this payload available to the decoder. *)
Definition send api home loop key out x cont :=
  at_answer (on_send api) (at_answer key
    (choose (choice api) (apply cont key)
      (choose (choice api) (inst (apply out x) Q)
        (fresh_label api (fun new =>
           at_answer home (apply3 loop new blankOut (thunk (return_ X x)))))))).

(* Miss, deliver a saved payload, or replay with a continuation that
   jumps back here when an encoder produces an argument. *)
Definition receive api home loop key saved yes no :=
  at_answer (on_receive api) (at_answer key
    (choose (choice api) (force no)
      (choose (choice api) (app (inst (force saved) Q) yes)
        (fresh_label api (fun new => save_stack api (fun here =>
           let reply := thunk (lam X (fun x => poly (at_answer here (apply yes x)))) in
           at_answer home (apply3 loop new reply blankIn))))))).

Definition transmit api home loop key out :=
  thunk (lam X (fun x => poly (lam (TU (TArr guard Q)) (fun cont => send api home loop key out x cont)))).
Definition project api home loop key saved :=
  thunk (lam guard (fun _ => poly (lam (TU (TArr X Q)) (fun yes =>
    lam (TU Q) (fun no => receive api home loop key saved yes no))))).

Definition invoke api home client :=
  fix_ (TArr guard (TArr outbox (TArr inbox Q))) (fun loop =>
    lam guard (fun key => lam outbox (fun out => lam inbox (fun saved =>
      apply client (pair (transmit api home loop key out) (project api home loop key saved)))))).

Definition start api client home :=
  at_answer (on_create api) (fresh_label api (fun key =>
    app (app (app (invoke api home client) key) blankOut) blankIn)).

Definition allocate api :=
  fun d => VThunk (TLamV ((poly (lam (TU (TArr (Language.dictionary guard X) Q)) (fun client =>
    save_stack api (start api client)))) d)).

Definition allocator := allocate (service_slots 0) 0.
Lemma allocator_typed : capabilities ⊢PLv allocator : (Language.generator guard).
Proof. tc. Qed.

Definition actual := subst_uv methods (erv allocator).
Lemma actual_typed η : vdom (tPV (semV (Language.generator guard)) η) actual.
Proof. exact (fund_val _ _ _ η methods methods allocator_typed (methods_typed η)). Qed.

Lemma supplies_dictionaries G A : rawC G (UForce actual) (UForce actual) (FTy (Language.dictionary guard A)).
Proof.
  rewrite <-(Language.generator_inst guard A). apply c_tappV,c_force.
  exact (closed_value_self G actual (Language.generator guard) (fun _ => eq_refl) eq_refl actual_typed).
Qed.

Print Assumptions actual_typed.
