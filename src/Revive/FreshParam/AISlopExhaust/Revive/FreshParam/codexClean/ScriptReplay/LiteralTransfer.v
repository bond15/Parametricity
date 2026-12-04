(* A typed native context preserves the semantic relation between the two
   compiled programs. At ground type their observations agree for every script. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam.codexClean.ScriptReplay Require Import CompilerParameters Encoding Focus Emission CaseTypes RawTerms TypedInterface.
From Revive.FreshParam Require Import PLRules Derived.
From Revive.FreshParam.codexClean.ScriptReplay Require Import Soundness.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.codexClean.ScriptReplay Require Import ControlTyped Effects.
From Revive.FreshParam.codexClean.Nominal Require Replay.
Import ListNotations.

(* Interpret the context while leaving its argument in the model. *)
Fixpoint contextC (C : cctx) (p : uc) : uc :=
  match C with
  | CHole => p
  | CForce C => UForce (contextV C p)
  | CLam _ C => ULam (contextC C p)
  | CAppL C v => UApp (contextC C p) (emitV v)
  | CAppR m C => UApp (emitC m) (contextV C p)
  | CTLamV C | CTAppV C _ | CTLamC C | CTAppC C _ => contextC C p
  | CRecB0 C m n => URecB (contextV C p) (emitC m) (emitC n)
  | CRecB1 v C n => URecB (emitV v) (contextC C p) (emitC n)
  | CRecB2 v m C => URecB (emitV v) (emitC m) (contextC C p)
  | CRecProd0 C m => URecProd (contextV C p) (emitC m)
  | CRecProd1 v C => URecProd (emitV v) (contextC C p)
  | CHalt C => UHalt (contextV C p)
  | CFix _ C => UFix (contextC C p)
  | CNew _ C => fresh (contextC C p)
  | CRecOSum0 C v m n => request (contextV C p) (emitV v) (emitC m) (emitC n)
  | CRecOSum1 s C m n => request (emitV s) (contextV C p) (emitC m) (emitC n)
  | CRecOSum2 s v C n => request (emitV s) (emitV v) (contextC C p) (emitC n)
  | CRecOSum3 s v m C => request (emitV s) (emitV v) (emitC m) (contextC C p)
  | CUnpack0 _ _ C m => UApp (ULam (emitC m)) (contextV C p)
  | CUnpack1 _ _ v C => UApp (ULam (contextC C p)) (emitV v)
  end
with contextV (C : vctx) (p : uc) : uv :=
  match C with
  | VCPairL C v => UPair (contextV C p) (emitV v)
  | VCPairR v C => UPair (emitV v) (contextV C p)
  | VCThunk C => UThunk (contextC C p)
  | VCInjL C v => packet (contextV C p) (emitV v)
  | VCInjR s C => packet (emitV s) (contextV C p)
  | VCPack _ _ C => contextV C p
  end.

Lemma interpret_plug m :
  (forall C, emitC (cplug C m) = contextC C (emitC m)) /\
  (forall C, emitV (vplug C m) = contextV C (emitC m)).
Proof.
  apply ctx_ind; intros; cbn [cplug vplug emitC emitV contextC contextV]; congruence.
Qed.

Lemma contexts G B p q : rawC (handleG G) p q (handleC B) ->
 (forall C D A, FPL ∣ G ⊢ B ⇝c C : D ⊢ A ->
    rawC (handleG D) (contextC C p) (contextC C q) (handleC A)) /\
 (forall C D A, FPL ∣ G ⊢ B ⇝v C : D ⊢ A ->
    rawV (handleG D) (contextV C p) (contextV C q) (handleV A)).
Proof.
 intro E;apply ctx_typed_ind;intros;
 repeat match goal with
 | T:FPL ∣ [] ∣ _ ⊢c _:_ |- _ => pose proof (proj2 self _ _ _ _ T eq_refl);clear T
 | T:FPL ∣ [] ∣ _ ⊢v _:_ |- _ => pose proof (proj1 self _ _ _ _ T eq_refl);clear T
 end;
 unfold output,input in *; cbn [contextC contextV handleG handleV handleC] in *;rewrite ?hvinst,?hcinst,?heinst,?hshiftV,?VG,?CG in *.
 all: first [assumption | apply c_force;assumption | apply c_lam;assumption | eapply c_app;eassumption |
  apply c_tlamV;assumption | apply c_tappV;assumption | apply c_tlamC;assumption | apply c_tappC;assumption |
  apply c_recB;assumption | eapply c_recProd;eassumption | apply c_halt;assumption | apply c_fix;assumption |
  eapply emit_new;eassumption | eapply emit_match;eassumption | eapply emit_inj;eassumption |
  apply v_pair;assumption | apply v_thunk;assumption | eapply v_pack;eassumption |
  eapply c_unpack;[eassumption|rewrite <-VG;eassumption] ].
Qed.

Lemma model_pair G B m n : G ⊢PLc n:B ->
 Soundness.valid G [] [] (PEqC B m n) -> rawC G (erc m) (erc n) B.
Proof.
 intros N D.
 intros ρ γ δ W R;set (d:=fun _:nat=>existT lsem KProp False : {τ:lsk & lsem τ}).
 assert (F:GrelP (eL ρ) G γ γ) by (intros i A T;exact (proj1 (proj2 (R _ _ T)))).
 pose proof (D (eL ρ) γ d ltac:(intros i;cbn;tauto) F
 ltac:(intros [|i] τ Ht;discriminate) ltac:(intros φ [])) as H.
 apply holds_PEqC in H. destruct (tRC_sat (semC B) ρ W) as [L _].
 eapply L;[exact H|exact (proj2 fundamental _ _ _ _ N ρ γ δ W R)].
Qed.
Definition observation_code o :=
 match o with Replay.yes => UHalt UTru | Replay.no => UHalt UFls | Replay.error => UErr end.
Lemma valid_observation o : term_obs (observation_code o).
Proof. destruct o;unfold term_obs;tauto. Qed.
Lemma ground_tests p q : rawC [] p q TObs -> forall s o,
  observes s p (observation_code o) <-> observes s q (observation_code o).
Proof.
 intros D s o;pose proof (D (diag fixed_env) var_uv var_uv (wf_diag _) ltac:(intros [|i] A T;discriminate)) as H.
 rewrite !instId'_uc in H;exact (H [] [] empty_stack (s,observation_code o) (valid_observation o)).
Qed.
