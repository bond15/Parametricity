(* Represent each already allocated name by a variable bound by an ordinary
   native allocation. An observer with typed runtime names can thereby be
   constructed by syntax typed at the empty store. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam Require Import FPLSubst.
Import ListNotations.

Fixpoint quoteV (n:nat) (r:nat->nat) (d:nat) (v:vl) : vl :=
 match v with
 | var_vl i => var_vl (r i)
 | VName j => if Nat.eq_dec j n then var_vl d else VName j
 | VTru => VTru | VFls => VFls
 | VPair a b => VPair (quoteV n r d a) (quoteV n r d b)
 | VThunk m => VThunk (quoteC n r d m)
 | VInj a b => VInj (quoteV n r d a) (quoteV n r d b)
 end
with quoteC n r d (m:cm) : cm :=
 match m with
 | Force x => Force (quoteV n r d x)
 | Lam A m => Lam A (quoteC n (up_ren r) (S d) m)
 | App m x => App (quoteC n r d m) (quoteV n r d x)
 | TLamV m => TLamV (quoteC n r d m)
 | TAppV m A => TAppV (quoteC n r d m) A
 | TLamC m => TLamC (quoteC n r d m)
 | TAppC m B => TAppC (quoteC n r d m) B
 | RecB x m l => RecB (quoteV n r d x) (quoteC n r d m) (quoteC n r d l)
 | RecProd x m => RecProd (quoteV n r d x) (quoteC n (up_ren (up_ren r)) (S (S d)) m)
 | Halt x => Halt (quoteV n r d x) | Err => Err
 | Fix B m => Fix B (quoteC n (up_ren r) (S d) m)
 | New A m => New A (quoteC n (up_ren r) (S d) m)
 | RecOSum k x m l => RecOSum (quoteV n r d k) (quoteV n r d x) (quoteC n (up_ren r) (S d) m) (quoteC n r d l)
 end.

Record maps (h G h' G':list vty) n r d := Maps {
 maps_var : forall i A, nth_error G i=Some A -> nth_error G' (r i)=Some A;
 maps_key : forall i A, nth_error h i=Some A ->
    if Nat.eq_dec i n then nth_error G' d=Some(TCase A) else nth_error h' i=Some A
}.
Arguments maps_var {_ _ _ _ _ _ _} _ _ _ _.
Arguments maps_key {_ _ _ _ _ _ _} _ _ _ _.
Lemma maps_bind h G h' G' n r d A : maps h G h' G' n r d ->
 maps h (A::G) h' (A::G') n (up_ren r) (S d).
Proof.
 intro M;constructor.
 - intros [|i] T H;[exact H|exact (maps_var M i T H)].
 - intros i T H;specialize (maps_key M i T H) as X;destruct (Nat.eq_dec i n);exact X.
Qed.
Lemma maps_types h G h' G' n r d a b : maps h G h' G' n r d ->
 let f:=ren_vty a b in maps (map f h) (map f G) (map f h') (map f G') n r d.
Proof.
 intro M;constructor; intros i T U;rewrite nth_error_map in U.
 - destruct (nth_error G i) as [W|] eqn:E;[injection U as <-|discriminate].
   rewrite nth_error_map,(maps_var M i W E);reflexivity.
 - destruct (nth_error h i) as [W|] eqn:E;[injection U as <-|discriminate].
   specialize (maps_key M i W E) as X;destruct (Nat.eq_dec i n);rewrite nth_error_map,X;reflexivity.
Qed.

Lemma quote_typed :
 (forall h G v A, FPL ∣ h ∣ G ⊢v v:A -> forall h' G' n r d,maps h G h' G' n r d ->
    FPL ∣ h' ∣ G' ⊢v quoteV n r d v:A) /\
 (forall h G m B, FPL ∣ h ∣ G ⊢c m:B -> forall h' G' n r d,maps h G h' G' n r d ->
    FPL ∣ h' ∣ G' ⊢c quoteC n r d m:B).
Proof.
 apply typed_ind;intros;cbn [quoteV quoteC].
 all: try solve [econstructor;eauto 7 using maps_var,maps_bind,maps_types].
 match goal with M:maps _ _ _ _ _ _ _,E:nth_error _ ?i=Some ?T |- _ =>
  specialize (maps_key M i T E) as U end.
 destruct (Nat.eq_dec _ _);[apply T_Var|apply T_Name];auto.
Qed.

Lemma maps_last h G A : maps (h++[A]) G h (TCase A::G) (length h) shift 0.
Proof.
 constructor;[intros;assumption|]. intros i T E.
 destruct (Nat.eq_dec i (length h)) as [->|N].
 - rewrite nth_error_app2, Nat.sub_diag in E;[injection E as <-;reflexivity|lia].
 - assert (i < length h) by (assert (i < length (h++[A])) by (apply nth_error_Some;congruence);
      rewrite length_app in H;cbn in H;lia).
   rewrite nth_error_app1 in E;assumption.
Qed.

Record restores n r d (γ δ:nat->vl) := Restores {
 restore_variable : forall i, γ (r i)=δ i;
 restore_name : γ d = VName n
}.
Lemma restore_bind n r d γ δ : restores n r d γ δ ->
 restores n (up_ren r) (S d) (up_vl_vl γ) (up_vl_vl δ).
Proof.
 intros [E N];constructor.
 - intros [|i];[reflexivity|]. change (ren_vl id id shift (γ (r i)) = ren_vl id id shift (δ i)).
   now rewrite E.
 - change (ren_vl id id shift (γ d)=VName n). now rewrite N.
Qed.
Lemma restore_type n r d γ δ a b : restores n r d γ δ ->
 restores n r d (fun i=>ren_vl a b id (γ i)) (fun i=>ren_vl a b id (δ i)).
Proof. intros [E N];constructor;cbn;[intros;now rewrite E|now rewrite N]. Qed.

Lemma instantiate_quote n :
 (forall v r d a b γ δ, restores n r d γ δ ->
    subst_vl a b γ (quoteV n r d v) = subst_vl a b δ v) /\
 (forall m r d a b γ δ, restores n r d γ δ ->
    subst_cm a b γ (quoteC n r d m) = subst_cm a b δ m).
Proof.
 apply atom_ind;intros;cbn [quoteV quoteC subst_vl subst_cm].
 all: try solve [reflexivity | eapply restore_variable;eassumption | f_equal;eauto 7 using restore_bind,restore_type].
 destruct (Nat.eq_dec n0 n) as [->|];[apply (restore_name _ _ _ _ _ H)|reflexivity].
Qed.

Fixpoint initialize (h tail:list vty) (m:cm) :=
 match tail with
 | []=>m
 | A::rest=>New A (quoteC (length h) shift 0 (initialize (h++[A]) rest m))
 end.

Lemma initialize_typed h tail G m B : FPL ∣ h++tail ∣ G ⊢c m:B ->
 FPL ∣ h ∣ G ⊢c initialize h tail m:B.
Proof.
 revert h;induction tail as [|A rest IH];intros h E;cbn [initialize].
 - now rewrite app_nil_r in E.
 - apply T_New;[reflexivity|]. eapply (proj2 quote_typed);[apply IH|apply maps_last].
   now rewrite <-app_assoc.
Qed.

Lemma initialize_run h tail m a b γ j : length j=length h ->
 steps j (subst_cm a b γ (initialize h tail m)) (j++map (subst_vty a b) tail) (subst_cm a b γ m).
Proof.
 revert h j;induction tail as [|A rest IH];intros h j Len.
 - cbn [initialize map];rewrite app_nil_r;constructor.
 - cbn [initialize subst_cm map]. eapply St_step;[apply S_New|].
   rewrite sub_vl1, (proj2 (instantiate_quote (length h)) _ _ _ _ _ _ γ).
   + replace (j ++ subst_vty a b A :: map (subst_vty a b) rest) with
       ((j++[subst_vty a b A])++map (subst_vty a b) rest) by now rewrite <-app_assoc.
     apply IH;rewrite !length_app, Len;reflexivity.
   + constructor;[reflexivity|cbn;now rewrite Len].
Qed.
Print Assumptions initialize_run.
