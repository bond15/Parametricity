(* The visible events of a run of the existing auxiliary machine. *)
From Stdlib Require Import List.
From Revive.FreshParam.codexClean.Logic.Pull Require Import Bidirectional.
Import ListNotations.

Definition issue_optional {A} (op:option A) rest := match op with None=>rest | Some p=>p::rest end.
Definition edge st op last := exists G, interaction st op last G /\ G.
Inductive path : state -> list Label.packet -> state -> Prop :=
| at_rest st : path st [] st
| advance st op q word last : edge st op q -> path q word last ->
    path st (issue_optional op word) last.

Lemma append st u a : path st u a -> forall v b, path a v b -> path st (u++v) b.
Proof.
  induction 1 as [|st op q u a E body IH]; intros v b tail; [exact tail|].
  destruct op as [e|];cbn;[eapply (advance _ (Some e))|eapply (advance _ None)];[exact E|apply IH,tail|exact E|apply IH,tail].
Qed.
Lemma one st op q : edge st op q -> path st (issue_optional op []) q.
Proof. intro E;eapply advance;[exact E|constructor]. Qed.

Lemma path_native st w q : Path.path st w q -> forall origin, run origin st -> run origin q.
Proof.
  induction 1 as [|st op q w last (G&edge&allowed) rest IH];intros origin reached;[exact reached|].
  apply IH;exact (more _ _ _ reached (authorize edge allowed)).
Qed.

Theorem run_iff_path st last : run st last <-> exists w, path st w last.
Proof.
 split.
 - induction 1 as [|u v reached [w prefix] [op step]].
   + exists [];constructor.
   + eexists;exact (append _ _ _ prefix _ _ (one _ op _ step)).
 - intros [w p];apply (path_native _ _ _ p),done.
Qed.
