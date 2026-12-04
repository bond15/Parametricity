(* A partial decision procedure for one-sided tests. A search cutoff and an
   unsupported redex both give the inconclusive answer. Thus a negative result
   rules out tests of every size, independently of the chosen search fuel. *)
From Stdlib Require Import List PeanoNat Lia.
From Revive.FreshParam Require Import PLRules Erase OblTests.
From Revive.FreshParam.codexClean.Nominal Require Import Replay.
From Revive.FreshParam.codexClean.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Addresses Machine Bidirectional.
From Revive.FreshParam.codexClean2.Rendezvous Require Import Adequacy Journal.
From Revive.FreshParam.codexClean2.Rendezvous Require Observer.
From Revive.FreshParam.codexClean2.Examples Require Import ReplayBounds.
Import ListNotations.
Definition simple m := match m with New _ _|RecOSum _ _ _ _|Halt _=>true|_=>false end.
Lemma simple_ordinary m q : simple m= true -> ~ ordinary m q.
Proof.
 intros M [E C];destruct m;try discriminate;inversion E;subst;try discriminate;
    match goal with H:[] = ?L++[_] |- _ => apply (f_equal (@length vty)) in H;rewrite length_app in H;cbn in H;lia end.
Qed.
Lemma inert_empty st w q : Path.path st w q -> w= [] -> simple (program st)=true -> q= st.
Proof.
 induction 1 as [|st op q w end0 (G & edge & can) rest IH];[auto|].
 destruct op;[discriminate|]. intros _ plain. inversion edge;subst. exfalso;eapply simple_ordinary;[exact plain|eassumption].
Qed.

Lemma stack_exposed k m : Forall strict k -> simple (execute k m)= true -> k= [].
Proof.
 intro K;revert m;induction K as [|f k strict_f strict_k IH];intro m;[reflexivity|].
 cbn [execute];intro S;specialize (IH _ S);subst k. destruct f;cbn in strict_f,S;contradiction || discriminate.
Qed.

Definition find_cell p := @find (nat*cell) (fun entry=>p=?fst entry).
Lemma cell_found d p c : good_keys d -> In (p,c) d -> find_cell p d= Some(p,c).
Proof.
  intros [unique _];revert unique;induction d as [|[q x] d IH];[intros _ []|].
  intros unique entry;cbn [find_cell find fst].
  destruct (Nat.eqb_spec p q) as [<-|diff];[now rewrite (map_unique _ _ _ _ unique entry (or_introl eq_refl))|].
  apply IH;[inversion unique;assumption|destruct entry as [E|I];congruence].
Qed.

Definition alloc_at st := match program st with
| New A b => Some (Creation (clock st) (heap st) [] A b) | _=>None end.
Definition cast_at st := match program st with
| RecOSum (VName r) (VInj (VName s) x) accept decline =>Some (Inspection (clock st) (heap st) [] r s x accept decline)
| _=>None end.
Definition grant d i c k := let p:=physical i (length d) in
 State ((p,Cell c k)::d) (created c) (old_heap c++[payload_type c]) (give c p).
Definition make st := match alloc_at st with
 | Some c=>Some(grant (registry st) (length (heap st)) c idle) | None=>None end.
Definition reject st := match cast_at st with
 | Some t=>if logical (receiver t)=?logical (sender t) then None
   else Some(State (registry st) (S (inspected t)) (test_heap t) (execute (before_cast t) (failure t)))
 | None=>None end.
Definition begin h st := match cast_at st with
 | None=>None
 | Some t=>let key:=source h (sender t) (receiver t) in
   match find_cell key (registry st) with Some (_,c)=>let i:=logical key in
      Some(physical i (length (registry st)),grant (registry st) i (born c) (save_at h t))
   | None=>None end end.
Definition join (d:table) t u := State d (S (inspected t)) (test_heap t) (resume t (payload u)).
Definition close h p st := match cast_at st with
 | None=>None | Some t=>let key:=match h with value_side=>receiver t|receiver_side=>sender t end in
   if key=?p then match find_cell p (registry st) with Some (_,c)=>match h,armed c with
    | value_side,carrying u=>if inspected t=?inspected u then Some(join (registry st) t u) else None
    | receiver_side,waiting u=>if inspected t=?inspected u then Some(join (registry st) u t) else None
    | _,_=>None end | _=>None end else None end.

Lemma allocation_top d c : Forall strict (before_new c) -> simple (create_redex c)=true ->
 alloc_at (State d (created c) (old_heap c) (create_redex c))=Some c.
Proof. destruct c as [h L k A b];intros S plain;cbn [create_redex before_new] in S,plain.
  pose proof (stack_exposed _ _ S plain) as ->;reflexivity.
Qed.
Lemma cast_top d t : Forall strict (before_cast t) -> simple (cast_redex t)=true ->
 cast_at (State d (inspected t) (test_heap t) (cast_redex t))=Some t.
Proof. destruct t as [h L k r s x yes no];intros S plain;cbn [cast_redex before_cast] in S,plain.
  pose proof (stack_exposed _ _ S plain) as ->;reflexivity.
Qed.
Lemma make_step st p q : simple (program st)=true -> performs st (Label.create p) q -> make st=Some q.
Proof.
 intros plain (ready & silent & G & edge & accepted);pose proof (inert_empty _ _ _ silent eq_refl plain) as ->.
 inversion edge;subst. subst p.
 unfold make;rewrite allocation_top;[reflexivity|assumption|exact plain].
Qed.
Lemma reject_step st s r q : simple (program st)=true -> performs st (Label.miss s r) q -> reject st=Some q.
Proof.
 intros plain (ready & silent & G & edge & accepted);pose proof (inert_empty _ _ _ silent eq_refl plain) as ->.
 inversion edge;subst.
 unfold reject;rewrite cast_top;[rewrite (proj2 (Nat.eqb_neq _ _) accepted);reflexivity|assumption|exact plain].
Qed.
Lemma begin_step h st s r p q : good_keys (registry st) -> simple (program st)=true -> performs st (open_side h s r p) q -> begin h st=Some(p,q).
Proof.
 intros keys plain (ready & silent & G & edge & accepted);pose proof (inert_empty _ _ _ silent eq_refl plain) as ->.
 destruct h;cbn [open_side] in edge;inversion edge;subst;subst p;unfold begin;rewrite cast_top by assumption;
 cbn [source save_at registry] in *;
 match goal with E:In (_,Cell _ _) _ |- _=>rewrite (cell_found _ _ _ keys E);reflexivity end.
Qed.
Lemma close_step h st p again q : good_keys (registry st) -> simple (program st)=true -> performs st (close_side h p again) q -> close h p st=Some q.
Proof.
 intros keys plain (ready & silent & G & edge & accepted);pose proof (inert_empty _ _ _ silent eq_refl plain) as ->.
 destruct h;cbn [close_side] in edge;inversion edge;subst;unfold close;rewrite cast_top by assumption;
 cbn [registry] in *;rewrite Nat.eqb_refl;
 match goal with E:In (_,Cell _ _) _ |- _=>rewrite (cell_found _ _ _ keys E);cbn [armed] end. all: rewrite (proj2 (Nat.eqb_eq _ _) accepted);reflexivity.
Qed.

Definition same_side x y := match x,y with value_side,value_side|receiver_side,receiver_side=>true|_,_=>false end.
Fixpoint uniform h p := match p with
 | Observer.stop=>true | Observer.allocate rest|Observer.mismatch rest=>uniform h rest
 | Observer.rendezvous k replay rest=>(same_side h k && uniform h replay && uniform h rest)%bool end.

Definition optional {A B} (v:option A) (f:A->list B) := match v with Some a=>f a | None=>[] end.
Definition frontier_set := list (option state).
Definition possible q (xs:frontier_set) := In None xs \/ In (Some q) xs.
Definition room (n:nat) (limit:option nat) := match limit with Some k=>n<=k | None=>True end.
Definition earlier (n:nat) (limit:option nat) := match limit with Some k=>n<?k | None=>true end.

Fixpoint prefixes fuel h limit st : frontier_set := match fuel with
 | 0=>[None]
 | S n=>
   if simple (program st) then
    let more q:=prefixes n h limit q in
    Some st::optional (make st) more ++
     (if earlier (clock st) limit then optional (reject st) more ++
       optional (begin h st) (fun '(p,entered)=>
         flat_map (fun mid=>match mid with
          | None=>[None] | Some z=>if simple (program z) then optional (close h p z) more else [None] end)
          (prefixes n h (Some (clock st)) entered))
      else [])
   else [None]
 end.

Lemma possible_cons q x xs : possible q xs -> possible q (x::xs).
Proof. intros [U|K];[left|right];now right. Qed.
Lemma possible_app_l q xs ys : possible q xs -> possible q (xs++ys).
Proof. intros [U|K];[left|right];apply in_or_app;auto. Qed.
Lemma possible_app_r q xs ys : possible q ys -> possible q (xs++ys).
Proof. intros [U|K];[left|right];apply in_or_app;auto. Qed.
Lemma more_room n k limit : room (n+S k) limit -> earlier n limit=true.
Proof. destruct limit as [l|];[intro R;apply Nat.ltb_lt;cbn [room] in R;lia|reflexivity]. Qed.

Definition exhaustive h fuel t := forall st q limit, good_keys (registry st) ->
 uniform h (Observer.erase t)=true -> room (clock q) limit ->
 Path.path st (Tree.flatten t) q -> possible q (prefixes fuel h limit st).

Lemma exhaust_match h k s r p nested again tail pool :
 exhaustive h pool nested -> exhaustive h pool tail ->
 exhaustive h (S pool) (Observer.new_tree k s r p nested again tail).
Proof.
 intros IN IR st q limit keys U bound path.
 destruct (simple (program st)) eqn:plain;[|cbn [prefixes];rewrite plain;left;now left].
 pose proof (proj1 (surface_native _ _ _ keys path)) as time.
 rewrite Observer.erase_new in time,U;cbn [surface uniform] in time,U.
 assert (k=h) by (destruct k,h;cbn [same_side] in U;auto;discriminate);subst k.
 apply Bool.andb_true_iff in U as [U UR];apply Bool.andb_true_iff in U as [_ UN].
 rewrite Observer.flatten_new in path.
 destruct (path_uncons _ _ _ path _ _ eq_refl) as (entered & open_edge & nested_path).
 destruct (path_split _ _ _ _ nested_path) as (mid & range & tail_path).
 destruct (path_uncons _ _ _ tail_path _ _ eq_refl) as (returned & close_edge & rest).
 destruct (performs_open _ _ _ _ _ _ keys open_edge) as (_ & _ & _ & _ & pending).
 pose proof (perform_good _ _ _ open_edge keys) as entered_keys.
 pose proof (path_good _ _ _ range entered_keys) as mid_keys.
 pose proof (pending_grows _ _ _ _ _ (path_grows _ _ _ range) pending) as waiting.
 pose proof (proj1 (performs_close _ _ _ _ _ _ mid_keys waiting close_edge)) as same_clock.
 change (clock mid=clock st) in same_clock.
 cbn [prefixes];rewrite plain;apply possible_cons,possible_app_r.
 assert (proceed:earlier (clock st) limit=true) by (eapply more_room;now rewrite <-time).
 rewrite proceed;apply possible_app_r.
 rewrite (begin_step _ _ _ _ _ _ keys plain open_edge);cbn [optional].
 destruct (IN entered mid (Some (clock st)) entered_keys UN ltac:(cbn [room];lia) range) as [unknown|found].
 - left;apply in_flat_map;exists None;split;[exact unknown|now left].
 - destruct (simple (program mid)) eqn:plain_mid.
   + pose proof (IR _ _ _ (perform_good _ _ _ close_edge mid_keys) UR bound rest) as candidates.
     destruct candidates as [unknown|known];[left|right];apply in_flat_map;exists (Some mid);split;
       [exact found| |exact found| ];rewrite plain_mid,(close_step _ _ _ _ _ mid_keys plain_mid close_edge);assumption.
   + left;apply in_flat_map;exists (Some mid);split;[exact found|rewrite plain_mid;now left].
Qed.

Theorem search_complete h fuel : forall t, exhaustive h fuel t.
Proof.
 induction fuel as [|n IH];intro t;[intros st q limit keys U bound path;left;now left|].
 destruct t as [|p t|s r t|s p nested again rest|s r p nested rest].
 - intros st q limit keys U bound path;cbn [prefixes].
   destruct (simple (program st)) eqn:plain;[right;left;f_equal;symmetry;exact (inert_empty _ _ _ path eq_refl plain)|left;now left].
 - intros st q limit keys U bound path;cbn [prefixes].
   destruct (simple (program st)) eqn:plain;[|left;now left]. apply possible_cons,possible_app_l.
   destruct (path_uncons _ _ _ path _ _ eq_refl) as (mid&E&R).
   rewrite (make_step _ _ _ plain E);apply (IH t);try assumption;exact (perform_good _ _ _ E keys).
 - intros st q limit keys U bound path;cbn [prefixes].
   destruct (simple (program st)) eqn:plain;[|left;now left]. apply possible_cons,possible_app_r.
   pose proof (proj1 (surface_native _ _ _ keys path)) as time.
   cbn [Observer.erase surface] in time;rewrite (more_room _ _ _ (eq_ind _ (fun n=>room n limit) bound _ time)).
   apply possible_app_l;destruct (path_uncons _ _ _ path _ _ eq_refl) as (mid&E&R).
   rewrite (reject_step _ _ _ _ plain E);apply (IH t);try assumption;exact (perform_good _ _ _ E keys).
 - exact (exhaust_match h value_side s s p nested again rest n (IH _) (IH _)).
 - exact (exhaust_match h receiver_side s r p nested p rest n (IH _) (IH _)).
Qed.

Definition possible_yes z := match z with
 | None=>true | Some st=>match program st with Halt VTru=>true|_=>false end end.
Definition no_success h fuel code := negb (existsb possible_yes (prefixes fuel h None (Bidirectional.start code))).
Theorem fails_fixed_side code (typed:[] ∣ [] ⊢FPLc code:TObs) h fuel : no_success h fuel code=true -> forall p,
 Observer.passes p (NameTable.code NameTable.initial_names code) (UHalt UTru) -> uniform h p=false.
Proof.
 intros excludes p test;apply Bool.negb_true_iff in excludes.
 destruct (test_path code yes typed p test) as (t & last & <- & path & final).
 destruct (uniform h (Observer.erase t)) eqn:U;[|reflexivity];exfalso.
 assert (present:existsb possible_yes (prefixes fuel h None (Bidirectional.start code))=true).
 { apply existsb_exists;destruct (search_complete h fuel t (Bidirectional.start code) last None good_empty U I path) as [cutoff|found].
   - exists None;auto.
   - exists (Some last);split;[exact found|cbn;now rewrite final]. }
 congruence.
Qed.
