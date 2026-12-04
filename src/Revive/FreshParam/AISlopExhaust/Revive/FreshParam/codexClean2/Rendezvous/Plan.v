(* One native reduction contributes one record. The record identifies the
   original occurrence for each surviving name. For a successful cast, it
   also identifies the side that supplies it and the other endpoint. *)
From Stdlib Require Import List PeanoNat Lia.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Charts Routing.
From Revive.FreshParam.codexClean2.Rendezvous Require Import Observer.
Import ListNotations.

Inductive instruction :=
 | internal | new_key | failed_cast
 | matched_cast (hold:side) (key port:nat).
Record transition := Transition { heap_size:nat; prior_occurrence:nat->nat; instruction_at:nat->instruction }.
Definition history := nat->transition.
Fixpoint join (p q:test) := match p with
 | stop=>q | Observer.allocate t=>Observer.allocate (join t q)
 | Observer.mismatch t=>Observer.mismatch (join t q)
 | rendezvous h inside t=>rendezvous h inside (join t q)
 end.
Definition chosen (b:bool) := if b then value_side else receiver_side.

(* The heap grows at each allocation. Scanning backwards identifies the
   first configuration that could contain the requested key. *)
Fixpoint born_at (log:history) n key := match n with
 | 0=>0 | S k=>if key <? heap_size(log k) then born_at log k key else S k end.
Definition turn (what:instruction) (replay:nat->nat->test) (birth:nat->nat) :=
 match what with
 | internal=>stop | new_key=>Observer.allocate stop | failed_cast=>Observer.mismatch stop
 | matched_cast h key port=>rendezvous h (replay (birth key) port) stop end.
(* Both recursive calls end at the strict predecessor of the destination.
   The inner call begins immediately after the chosen key was allocated. *)
Fixpoint interval (log:history) n start j := match n with
 | 0=>stop
 | S k=>if k <? start then stop else let r:=log k in
   join (interval log k start (prior_occurrence r j)) (turn (instruction_at r j) (interval log k) (born_at log k))
 end.

Definition summarize {z q} (e:Charts.action z q) := Transition (length (memory z))
 (fun j=>match predecessor e j with Some i=>i|None=>0 end)
 (fun j=>match e with
  | quiet _ _ _ _ _ _ _=>internal | Charts.allocate _ _ _=>new_key
  | Charts.mismatch _ _ _ _ _=>failed_cast | match_keys _ _ s from _ _=>
    let b:=from j in let port:=other_slot s b in matched_cast (chosen b) (label z port) port end).
Definition log_of (W:walk) n := summarize (Charts.edge W n).
Definition plan W := interval (log_of W).
Definition round (W:walk) n (e:action (pos W n)(pos W(S n))) (replay:nat->nat->test) j :=
 turn (instruction_at (summarize e) j) replay (born_at (log_of W) n).

Lemma birth_known W u (b:birth_chart (pos W u) (pos W (S u))) n :
 S u<=n -> born_at (log_of W) n (length(memory(pos W u)))=S u.
Proof.
 intro order;induction order as [|k order IH];cbn [born_at log_of summarize heap_size].
 - now rewrite Nat.ltb_irrefl.
 - destruct (Nat.ltb_spec (length(memory(pos W u))) (length(memory(pos W k))));[exact IH|].
   pose proof(grows_to W _ _ order) as growth;rewrite(new_memory _ _ b (fun j=>j)),length_app in growth;cbn in growth;lia.
Qed.
Lemma plan_same W n j : plan W n n j=stop.
Proof. destruct n;cbn [plan interval];[reflexivity|rewrite(proj2(Nat.ltb_lt _ _) (Nat.lt_succ_diag_r n));reflexivity]. Qed.
Lemma plan_step W n a j : a<=n -> plan W (S n) a j=
 join (plan W n a (match predecessor (Charts.edge W n) j with Some i=>i|None=>0 end))
      (round W n (Charts.edge W n) (plan W n) j).
Proof. intro H;unfold plan;cbn [interval];now rewrite (proj2(Nat.ltb_ge _ _) H). Qed.

Definition same_transition a b := heap_size a=heap_size b /\ forall j,prior_occurrence a j=prior_occurrence b j /\ instruction_at a j=instruction_at b j.
Definition same_prefix n (p q:history) := forall k,k<n->same_transition (p k) (q k).
Lemma prefix_back n p q : same_prefix (S n) p q -> same_prefix n p q.
Proof. intros H k K;apply H;lia. Qed.
Lemma born_ext n p q : same_prefix n p q -> forall key,born_at p n key=born_at q n key.
Proof.
 induction n;cbn [born_at];[reflexivity|]. intros H key;rewrite (proj1(H n ltac:(lia))).
 destruct (key <? heap_size (q n));[apply IHn,prefix_back,H|reflexivity].
Qed.
Lemma read_ext n p q : same_prefix n p q -> forall start j,interval p n start j=interval q n start j.
Proof.
 induction n;[reflexivity|]. intros H start j;cbn [interval];destruct (n<?start);[reflexivity|].
 destruct (proj2(H n ltac:(lia)) j) as [port op];rewrite port,op.
 pose proof(prefix_back _ _ _ H) as earlier. rewrite (IHn earlier start);f_equal.
 destruct(instruction_at(q n) j);try reflexivity;cbn;rewrite (born_ext _ _ _ earlier);f_equal;apply IHn,earlier.
Qed.

(* Connecting addressed trees to the choice of operations in the plan. *)
Definition follows p st q := exists t, Path.path st (Tree.flatten t) q /\ Observer.erase t=p.
Lemma finish z : follows stop z z.
Proof. exists Tree.finish;split;[constructor|reflexivity]. Qed.
Lemma erase_follow t u : Observer.erase (Tree.follow t u)=join (Observer.erase t) (Observer.erase u).
Proof. induction t;cbn;congruence. Qed.
Lemma extend p q a b c : follows p a b -> follows q b c -> follows (join p q) a c.
Proof.
 intros (t&H&<-) (u&G&<-). exists (Tree.follow t u);split;[rewrite Tree.flatten_follow;eapply Path.append;eassumption|apply erase_follow].
Qed.
Lemma silent a b : Path.edge a None b -> follows stop a b.
Proof. intro H;exists Tree.finish;split;[exact(Path.one _ None _ H)|reflexivity]. Qed.
Lemma fresh a p b : Path.edge a (Some (Bidirectional.Label.create p)) b -> follows (Observer.allocate stop) a b.
Proof. intro H;exists (Tree.allocate p Tree.finish);split;[exact(Path.one _ (Some _) _ H)|reflexivity]. Qed.
Lemma mismatch a s r b : Path.edge a (Some (Bidirectional.Label.miss s r)) b -> follows (Observer.mismatch stop) a b.
Proof. intro H;exists (Tree.mismatch s r Tree.finish);split;[exact(Path.one _ (Some _) _ H)|reflexivity]. Qed.
Lemma call h s r p u inside a b c z :
 Path.edge a (Some(open_side h s r p)) b -> follows inside b c ->
 Path.edge c (Some(close_side h p u)) z -> follows (rendezvous h inside stop) a z.
Proof.
 intros open (t&H&<-) close. exists(new_tree h s r p t u Tree.finish);split;[|apply erase_new].
 rewrite flatten_new. eapply (Path.advance _ (Some _));[exact open|].
 eapply Path.append;[exact H|exact (Path.one _ (Some _) _ close)].
Qed.
