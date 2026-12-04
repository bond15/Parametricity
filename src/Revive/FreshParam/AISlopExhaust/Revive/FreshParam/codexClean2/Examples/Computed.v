(* Read a finite prefix of ordinary FPL evaluation and compute its observer
   from the syntax alone. At an ordinary reduction, reducing the term with
   its name occurrences individually numbered gives their origins in the
   successor. A fresh allocation and an inspection additionally supply the
   data needed for the next observer operation. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.ClaudeTT Require TopTop.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Logic.Worlds Require Import CastDepth SourceClosure.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Machine Traces Charts Routing.
From Revive.FreshParam.codexClean.Logic.State Require Import Coordinates NativeCharts.
From Revive.FreshParam.codexClean2.Rendezvous Require Import Plan Schedule Observer.
Import ListNotations.

Definition argument_result p v := match p with
 | Lam _ b=>Some(vsubst1 b v) | Err=>Some Err | _=>None end.
Definition vi_result p A := match p with
 | TLamV b=>Some(tsubstV b A) | Err=>Some Err | _=>None end.
Definition ci_result p B := match p with
 | TLamC b=>Some(tsubstC b B) | Err=>Some Err | _=>None end.
Definition under (k:frame) (q:option cm) fallback := match q with Some m=>Some(perform k m)|None=>fallback end.
Fixpoint pure_result (m:cm) : option cm := match m with
 | Force (VThunk b)=>Some b
 | App p v=>under (argument v) (pure_result p) (argument_result p v)
 | TAppV p A=>under (value_instance A) (pure_result p) (vi_result p A)
 | TAppC p B=>under (comp_instance B) (pure_result p) (ci_result p B)
 | RecB VTru t e=>Some t | RecB VFls t e=>Some e
 | RecProd (VPair v w) b=>Some(vsubst2 b v w)
 | Fix B b=>Some(vsubst1 b (VThunk(Fix B b)))
 | _=>None end.
Lemma under_complete k m q f : q=Some m -> under k q f=Some(perform k m).
Proof. intros ->;reflexivity. Qed.
Lemma pure_complete_ L m K q (E:step L m K q) : L=K -> cast_cost m=0 -> pure_result m=Some q.
Proof.
 induction E;cbn [cast_cost pure_result];intros store cost;try discriminate;try reflexivity.
 - apply(f_equal (@length vty)) in store;rewrite length_app in store;cbn in store;lia.
 - exact(under_complete (argument V) _ _ _ (IHE store cost)).
 - exact(under_complete (value_instance A) _ _ _ (IHE store cost)).
 - exact(under_complete (comp_instance B) _ _ _ (IHE store cost)).
Qed.
Lemma pure_complete m q : ordinary m q -> pure_result m=Some q.
Proof. intros [E C];exact(pure_complete_ _ _ _ _ E eq_refl C). Qed.
Definition origin m := match pure_result (enumerate m) with Some q=>q|None=>Err end.
Lemma origin_exact m q : ordinary m q ->
 ordinary (enumerate m) (origin m) /\ atomsC (owner m) (origin m)=q /\ bounded (origin m) (length(labelsC m)).
Proof.
 intro E;destruct(ordinary_positions _ _ E) as (p&step&same&width).
 unfold origin;rewrite (pure_complete _ _ step);auto.
Qed.
(* The routing chart for an ordinary reduction uses precisely this numbering. *)
Definition pure_chart h L m q (E:ordinary m q) :
 Charts.action (node (Conf h L m)) (node (Conf h L q)).
Proof.
 pose proof(proj1 (origin_exact _ _ E)) as step.
 pose proof(proj1 (proj2 (origin_exact _ _ E))) as same.
 pose proof(proj2 (proj2 (origin_exact _ _ E))) as width.
 refine(quiet _ _ (owner (origin m)) (image_routed _ _ _ _ _ _ _ same width) eq_refl eq_refl _).
 intro f;right. change (ordinary (atomsC f (enumerate m)) (paintC q (route (owner(origin m)) f))).
 rewrite <-same;unfold route;rewrite recolor_result. split;[apply ordinary_under,step|rewrite atoms_cost;apply step].
Defined.

(* Factor the active head from its native evaluation context. *)
Fixpoint decompose m : cm*stack := match m with
 | App p v=>let '(r,k):=decompose p in (r,k++[argument v])
 | TAppV p A=>let '(r,k):=decompose p in (r,k++[value_instance A])
 | TAppC p B=>let '(r,k):=decompose p in (r,k++[comp_instance B])
 | _=>(m,[]) end.
Lemma decomposition m b k : decompose m=(b,k) ->
 execute k b=m /\ Forall strict k.
Proof.
 revert b k;induction m;cbn [decompose];intros head k E;
 try solve [injection E as <- <-;split;[reflexivity|constructor]].
 all:destruct (decompose m) as [r frames] eqn:found;injection E as <- <-;
 destruct (IHm r frames eq_refl) as [rebuild strict_frames];split;
 [rewrite run_join;cbn;now rewrite rebuild|apply extended_stack;[exact I|exact strict_frames]].
Defined.

Lemma run_decompose k : Forall strict k -> forall m b r, decompose m=(b,r) ->
 decompose (execute k m)=(b,r++k).
Proof.
 induction 1 as [|e k strict_e strict_k IH];intros m b r head;cbn [execute].
 - now rewrite app_nil_r.
 - change (decompose (execute k (perform e m))=(b,r++([e]++k))). rewrite (app_assoc r [e] k). apply IH. destruct e;cbn in strict_e;
   try contradiction;cbn [perform decompose];rewrite head;reflexivity.
Qed.
Definition effect b := match b with New _ _ | RecOSum _ _ _ _=>true|_=>false end.
Lemma pure_head m q : pure_result m=Some q -> effect (active_head m)=false.
Proof.
 revert q;induction m;intros q E;cbn [pure_result] in E;try discriminate;try reflexivity.
 all:cbn [active_head];destruct (pure_result m) as [v'|] eqn:sub;
   [exact (IHm v' eq_refl)|destruct m;try discriminate;reflexivity].
Qed.
Lemma active_is_head m : fst(decompose m)=active_head m.
Proof.
 induction m;cbn [decompose active_head];try reflexivity.
 all:destruct (decompose m) as [b k];exact IHm.
Qed.

(* The name arguments in the numbered reduct remember their positions in
   the old computation. In an allocation the new name uses the next unused
   position. At a matching inspection the interval occupied by the payload
   distinguishes its occurrences from those coming from the receiver. *)
Definition annotation h L k b : transition*conf :=
 let m:=execute k b in
 let make:=Transition (length L) in
 match b with
 | New A body=>
    let c:=Creation h L k A body in
    (make (fun j=>match new_source c j with Some i=>i|None=>0 end) (fun _=>new_key),Traces.after c)
 | RecOSum (VName r) (VInj (VName s) x) accept reject=>
    let t:=Inspection h L k r s x accept reject in
    if r=?s then let wire:=owner (opened t) in
      (make wire (fun j=>let v:=in_payload t (wire j) in matched_cast (chosen v) r (if v then 0 else 1)),
       result t (resume t x))
    else (make (owner (missed t)) (fun _=>failed_cast),result t (execute k reject))
 | _=>(make (owner (origin m)) (fun _=>internal),
       Conf h L (match pure_result m with Some q=>q|None=>m end))
 end.
Definition describe z := let '(b,k):=decompose (term z) in annotation (count z) (store z) k b.
Definition next z:=snd(describe z).
Fixpoint state_at z n := match n with 0=>z|S k=>next(state_at z k) end.
Definition native_history z n := fst(describe(state_at z n)).
Lemma state_tail z n : state_at z (S n)=state_at (next z) n.
Proof. induction n;[reflexivity|change (next(state_at z (S n))=next(state_at (next z) n));now rewrite IHn]. Qed.
(* Evaluate once and keep the routing information for each native step. *)
Fixpoint record n z := match n with
 | 0=>[]
 | S k=>let '(entry,q):=describe z in entry::record k q
 end.
Definition recorded_history rows i := nth i rows (Transition 0 (fun j=>j) (fun _=>internal)).
Lemma recorded_at n z i : i<n -> recorded_history (record n z) i=native_history z i.
Proof.
 revert z i;induction n;intros z [|i] live;try lia.
 - unfold native_history;cbn [state_at record]. destruct (describe z);reflexivity.
 - cbn [record];unfold native_history. rewrite state_tail;unfold next.
   destruct(describe z) as [entry q]. apply IHn;lia.
Qed.
Lemma recorded_prefix n z : same_prefix n (recorded_history (record n z)) (native_history z).
Proof. intros i live;rewrite recorded_at by assumption;split;[reflexivity|intro j;split;reflexivity]. Qed.

(* This function takes no typing derivation or evaluation witness. *)
Definition plan_for m n := Plan.interval (recorded_history (record n (Conf 0 [] m))) n 0 0.

Lemma describe_plain h L m k b : decompose m=(b,k) -> effect b=false ->
 describe (Conf h L m)=(Transition (length L) (owner (origin m)) (fun _=>internal),
                         Conf h L (match pure_result m with Some q=>q|None=>m end)).
Proof.
 intros E P;unfold describe;cbn [term count store];rewrite E.
 destruct b;try discriminate;cbn [annotation];now rewrite (proj1(decomposition _ _ _ E)).
Qed.

(* Each row describes the same step as the relational FPL machine. *)
Lemma describes_step z q : Traces.action z q ->
 next z=q /\ exists a:Charts.action (node z) (node q), same_transition (summarize a) (fst(describe z)).
Proof.
 intros step;unfold next;destruct step as [h L m q H|c St|t St N|t St Y].
 - pose proof(pure_complete _ _ H) as performs. pose proof(pure_head _ _ performs) as plain.
   rewrite <-active_is_head in plain;destruct(decompose m) as [b k] eqn:E.
   rewrite(describe_plain _ _ _ _ _ E plain),performs;split;[reflexivity|exists(pure_chart h L m q H)].
   split;[reflexivity|intro j;split;reflexivity].
 - unfold describe,Traces.before,create_redex;cbn [term store count].
   rewrite(run_decompose _ St (New (payload_type c) (body c)) _ [] eq_refl).
   destruct c;cbn [app annotation];split;[reflexivity|eexists(Charts.allocate _ _ (new_chart _ St))].
   split;[reflexivity|intro j;split;reflexivity].
 - unfold describe,checking,cast_redex;cbn [term store count].
   rewrite(run_decompose _ St (RecOSum (VName (receiver t)) (VInj (VName (sender t)) (payload t)) (success t) (failure t)) _ [] eq_refl).
   cbn [app annotation];rewrite(proj2(Nat.eqb_neq _ _) N). destruct t as [h L k r s x y b];cbn [inspected test_heap before_cast sender receiver payload success failure] in *.
   set(t:=Inspection h L k r s x y b). set(v:=execute k b).
   set(s0:=chart_for_test t v (missed t) St (miss_native t St) (miss_bounded t St)).
   split;[reflexivity|]. assert (neg:label(node(checking t))(rx s0)<>label(node(checking t))(tx s0)).
   { change (owner (cast_redex t) 0<>owner (cast_redex t) 1);rewrite receiver_label,sender_label by assumption;exact N. }
   assert (wire:forall f,execute(before_cast(test_form s0 f))(failure(test_form s0 f))=draw(node(result t v))(route(test_wire s0)f)).
   { intro f;change (execute (before_cast(test_at t f))(failure(test_at t f))=paintC v (route(owner(missed t))f)).
     unfold v,route;change (execute (before_cast(test_at t f))(failure(test_at t f))=paintC (execute(before_cast t)(failure t)) (fun j=>f(owner(missed t)j))).
     rewrite <-(miss_native t St),recolor_result;apply eq_sym,miss_polynomial,St. }
   exists (Charts.mismatch _ _ s0 neg wire);split;[reflexivity|intro j;split;reflexivity].
 - unfold describe,checking,cast_redex;cbn [term store count].
   rewrite(run_decompose _ St (RecOSum (VName (receiver t)) (VInj (VName (sender t)) (payload t)) (success t) (failure t)) _ [] eq_refl).
   cbn [app annotation];rewrite(proj2(Nat.eqb_eq _ _) Y). destruct t as [h L k r s x y b];cbn [inspected test_heap before_cast sender receiver payload success failure] in *.
   set(t:=Inspection h L k r s x y b). set(v:=resume t (payload t)).
   set(s0:=chart_for_test t v (opened t) St (open_native t St) (open_bounded t St)).
   split;[reflexivity|]. assert (same:label(node(checking t))(rx s0)=label(node(checking t))(tx s0)).
   { change (owner(cast_redex t)0=owner(cast_redex t)1);rewrite receiver_label,sender_label by assumption;exact Y. }
   set(how:=fun j=>in_payload t (owner(opened t)j)).
   assert (wire:forall f g,resume(test_form s0 f)(payload(test_form s0 g))=draw(node(result t v))(mix how (test_wire s0) f g)).
   { intros f g. change(resume(test_at t f)(payload(test_at t g))=paintC v (fun j=>merged t f g (owner(opened t)j))).
     unfold v;rewrite <-(open_native t St),recolor_result;apply resume_merge,St. }
   exists (match_keys _ _ s0 how same wire);split;[reflexivity|intro j;split;[reflexivity|]].
   change (matched_cast (chosen(how j)) (label(node(checking t))(other_slot s0 (how j))) (other_slot s0 (how j))=
     matched_cast (chosen(how j)) r (if how j then 0 else 1)).
   destruct(how j);f_equal;first [exact (receiver_label t St)|exact (eq_trans (sender_label t St) (eq_sym Y))].
Qed.

Lemma add_entry p q W (entry:Charts.action p q) (valid:supported p) : pos W 0=q ->
 exists V,pos V 0=p /\ (forall n,pos V(S n)=pos W n) /\
   log_of V 0=summarize entry /\ forall n,log_of V(S n)=log_of W n.
Proof.
 intros <-;exists(add_point _ W entry valid);repeat split;reflexivity.
Qed.
(* Glue the local charts along the given native run. *)
Lemma records_execution fuel L m K q : TopTop.nsteps fuel L m K q -> forall B (T:FPL ∣ L ∣ [] ⊢c m:B) h,
 exists W last, pos W 0=node(Conf h L m) /\ pos W fuel=node(Conf last K q) /\
 same_prefix fuel (log_of W) (native_history (Conf h L m)) /\ state_at (Conf h L m) fuel=Conf last K q.
Proof.
 induction 1 as [Σ M|n Σ M Σ' M' Σ'' M'' H run IH];intros B T h.
 - exists (NativeCharts.stationary (node(Conf h Σ M))(typed_live (Conf h Σ M) B T)),h.
   repeat split;intros;unfold same_prefix;lia.
 - pose proof(preservation _ _ _ _ _ H _ _ T) as T'.
   destruct (IH _ T' (h+cast_cost M)) as (W&k&start&finish&known&reached).
   destruct (describes_step _ _ (action_of_step _ _ _ _ H h)) as [next_is [entry agrees]].
   destruct (add_entry _ _ W entry (typed_live (Conf h Σ M) B T) start) as (V&beg&later&first&more).
   exists V,k;split;[exact beg|];split;[|split].
   + now rewrite later,finish.
   + intros [|i] span.
     * rewrite first;exact agrees.
     * rewrite more. unfold native_history. rewrite state_tail,next_is. apply known;lia.
   + now rewrite state_tail,next_is.
Qed.

From Revive.FreshParam.codexClean2.Rendezvous Require Import Realization.
From Revive.FreshParam.codexClean2.Target Require Import NameTable.
From Revive.FreshParam Require Import Erase.
Theorem computed_test m (T:[] ∣ [] ⊢FPLc m:TObs) o fuel L :
 TopTop.nsteps fuel [] m L (observation o) ->
 term (state_at (Conf 0 [] m) fuel)=observation o /\
 Observer.passes (plan_for m fuel) (code initial_names m) (erc(observation o)).
Proof.
 intro R;destruct(records_execution _ _ _ _ _ R _ T 0) as (W&h&beg&finish&known&reached).
 split;[rewrite reached;reflexivity|].
 assert (empty:labelsC m=[]) by
  (destruct(labelsC m) as [|k ks] eqn:E;[reflexivity|];pose proof(typed_live (Conf 0 [] m) TObs T 0) as F;
   change (0<length(labelsC m) -> Occurrences.owner m 0<0) in F;rewrite E in F;cbn in F;lia).
 assert (start:forall f,draw(pos W 0) f=m).
 { intro f;rewrite beg;change (paintC m f=m);rewrite <-(paintC_owner m) at 2;apply paintC_ext;rewrite empty;cbn;lia. }
 destruct (Schedule.arranged_walk W fuel m ltac:(now rewrite beg) ltac:(now rewrite beg)
    ltac:(rewrite beg;exact empty) start) as (d&f&t&G&shape).
 unfold plan_for;rewrite (read_ext _ _ _ (recorded_prefix _ _)),<-(read_ext _ _ _ known);fold (plan W fuel 0 0).
 rewrite <-shape;eapply target_observes_schedule;[exact T|exact G|].
 change (draw(pos W fuel)f=observation o);rewrite finish;destruct o;reflexivity.
Qed.
Theorem native_iff_computed m (T:[] ∣ [] ⊢FPLc m:TObs) o :
 Replay.reaches [] m o <-> exists fuel,
 Observer.passes (plan_for m fuel) (code initial_names m) (erc(observation o)).
Proof.
 split;[|intros [fuel H];exact(test_reflects m o T _ H)].
 intros [L R]. assert (count:forall K p J q,steps K p J q -> exists n,TopTop.nsteps n K p J q).
 { intros K p J q H;induction H as [|K p J q F b E _ [n tail]];[exists 0;constructor|exists(S n);econstructor;eassumption]. }
 destruct(count _ _ _ _ R) as [fuel run]. exists fuel;exact(proj2(computed_test m T o fuel L run)).
Qed.
Print Assumptions native_iff_computed.
