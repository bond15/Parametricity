(* Equalizers of two native term maps preserve observational limits.
   Their admissibility has exactly one additional requirement, agreement
   when the supplied computation diverges. This is the native criterion
   missing from the archived unary rule F_AdmUEq. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLRules CtxEquiv.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codexv2.Research.Boundary Require Import PublicPredicates ProgramPredicates.
From Revive.FreshParam.Codexv2.Research.Fibres Require Import Admissibility ThunkSort.
Import ListNotations.

Definition template G B C := programs (TU B::G) C.
Definition call {G B C} (t:template G B C) (m:programs G B) : programs G C :=
 exist _ (vsubst1 (proj1_sig t) (VThunk (proj1_sig m)))
  (typed_vsubst1 FPL [] G (TU B) _ C _ (proj2_sig t) (T_Thunk _ _ _ _ _ (proj2_sig m))).
Definition as_context B k := CAppR (Lam (TU B) k) (VCThunk CHole).
Lemma as_context_typed G B C (t:template G B C) : FPL ∣ G ⊢ B ⇝c as_context B (proj1_sig t):G ⊢ C.
Proof. apply (CT_AppR _ _ _ _ _ _ (TU B));[apply T_Lam;[exact I|exact (proj2_sig t)]|apply VCT_Thunk,CT_Hole]. Qed.
Lemma as_context_same G B C (t:template G B C) (x:programs G B) :
 ctx_equiv FPL G (cplug (as_context B (proj1_sig t)) (proj1_sig x)) (proj1_sig (call t x)) C.
Proof.
 apply pure_equal;[exact (proj1 (plug_typed _ _ _ _ (proj2_sig x)) _ _ _ (as_context_typed _ _ _ t))|
 exact (proj2_sig (call t x))|econstructor;[intros;apply S_Beta|constructor]].
Qed.
Lemma observes_plug G B C (t:template G B C) (x:programs G B) D (T:ctx_typed FPL D G C) o :
 reached [] (cplug (ccomp D (as_context B (proj1_sig t))) (proj1_sig x)) o <->
 reached [] (cplug D (proj1_sig (call t x))) o.
Proof.
 rewrite (proj1 (plug_comp _ _));apply observation.
 exact (proj2 (proj2 (as_context_same G B C t x)) D T).
Qed.
Theorem continuous G B C (t:template G B C) xs x : limit G B xs x ->
 limit G C (fun i=>call t (xs i)) (call t x).
Proof.
 intros L D T o;pose proof (L (ccomp D (as_context B (proj1_sig t)))
 (proj1 (comp_typed _ _ _ _ _ _ (as_context_typed _ _ _ t)) _ _ _ T) o) as F.
 rewrite <-(observes_plug G B C t x D T o),F.
 split;intros [i N];exists i;apply (observes_plug G B C t (xs i) D T o),N.
Qed.

Section pull.
Context {G D:list vty} {B T C E:cty} (f:template G B C) (g:template D T E)
 (R:programs G C->programs D E->Prop).
Definition inverse_image (m:programs G B) (n:programs D T) := R (call f m) (call g n).
Lemma inverse_closed : closure R -> closure inverse_image.
Proof.
 intros L xs ys x y X Y P.
 exact (L _ _ _ _ (continuous _ _ _ f xs x X) (continuous _ _ _ g ys y Y) P).
Qed.
Theorem inverse_admissible : closure R ->
 (adm inverse_image <-> R (call f (bottom G B)) (call g (bottom D T))).
Proof. intro E0;split;[apply proj1|intro Bot;split;[exact Bot|apply inverse_closed,E0]]. Qed.
End pull.

Section equalizers.
Context (G:list vty) (B C:cty) (f g:template G B C).
Definition equalizer (x:programs G B) := @same (observations G C) (call f x) (call g x).
Definition diagonal (x y:programs G B) := equalizer x /\ @same (observations G B) x y.
Theorem equalizer_admissible : adm diagonal <-> equalizer (bottom G B).
Proof.
 split;[intros [[H _] _];exact H|intro H;split;[split;[exact H|apply reflex]|]].
 intros xs ys x y X Y N;split.
 - apply (proj2 (equality_admissible G C) _ _ _ _
    (continuous G B C f xs x X) (continuous G B C g xs x X)).
   intro i;exact (proj1 (N i)).
 - apply (proj2 (equality_admissible G B) _ _ _ _ X Y).
   intro i;exact (proj2 (N i)).
Qed.
End equalizers.
Print Assumptions inverse_admissible.
Print Assumptions equalizer_admissible.
