(* Congruence of symbolic equality under native program formers.
   The allocation rule is continuation congruence for the generic generator. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra AlgebraContexts.
From Revive.FreshParam.Codexv2.Research.Obstructions.Generator Require Import Language.
Import ListNotations.

Lemma context_form G :
 hG schematic G = map compiled_type G ++ [abstract_generator].
Proof. unfold hG, backend; now rewrite map_app, map_map. Qed.

Lemma introduce G B m n p q : component G B m p -> component G B n q ->
 hG schematic G ⨾ [] ⨾ [] ⊩ PEqC (hC schematic B) (comp schematic p) (comp schematic q) ->
 proves G [] [] (PEqC B m n).
Proof.
 intros [Lp Tp] [Lq Tq] D. exists [], (PEqC (hC schematic B) (comp schematic p) (comp schematic q)).
 split; [constructor|]. split; [|exact D].
 apply (I_eq schematic G (TU B) (VThunk m) (VThunk p) (VThunk n) (VThunk q)); split; constructor; assumption.
Qed.

Lemma eliminate G B m n : proves G [] [] (PEqC B m n) ->
 exists p q, component G B m p /\ component G B n q /\
 hG schematic G ⨾ [] ⨾ [] ⊩ PEqC (hC schematic B) (comp schematic p) (comp schematic q).
Proof. rewrite context_form. apply certificate. Qed.

Lemma component_typed G B m p : component G B m p ->
 hG schematic G ⊢PLc comp schematic p : hC schematic B.
Proof. intros [H T]. exact (proj2 abstract_typed _ _ _ _ T (proj2 (lowered_ordinary _) _ _ H (basic_ordinary G)) _ basic_pl). Qed.

Lemma unary_arg G D H A B f x y : G ⊢PLc f : TArr A B ->
 G ⊢PLv x : A -> G ⨾ D ⨾ H ⊩ PEq A x y ->
 G ⨾ D ⨾ H ⊩ PEqC B (App f x) (App f y).
Proof.
 intros F X E.
 assert (W : A::G ⊢PLc ren_cm id id shift f : TArr A B).
 { pose proof (weakenV _ A _ _ (T_Thunk _ _ _ _ _ F)) as T. now inversion T. }
 assert (S : forall z, subst_cm var_vty var_cty (scons z var_vl) (ren_cm id id shift f) = f).
 { intro z. pose proof (subst_vl_shift (VThunk f) z) as Q. now injection Q. }
 pose (k := VThunk (App (ren_cm id id shift f) (var_vl 0))).
 assert (K : A::G ⊢PLv k : TU B) by (apply T_Thunk; eapply T_App; [exact W|constructor;reflexivity]).
 assert (S' : forall z, subst_vl var_vty var_cty (scons z var_vl) k = VThunk (App f z)).
 { intro z. unfold k;cbn;now rewrite S. }
 unfold PEqC. rewrite <- (S' x), <- (S' y).
 eapply eq_cong; [exact K|rewrite S';apply T_Thunk;eapply T_App;eassumption|exact E].
Qed.

Definition allocate G A B p := generate (allocator (compiler_env G)) (convertV A) (convertC B) p.
Lemma allocation_component G A B m p : component (TCase A :: G) B m p ->
 component G B (New A m) (allocate G A B p).
Proof. intros [H T];split;[constructor;exact H|apply generate_typed;[apply (proj1 (backend_ok G))|exact T]]. Qed.

Theorem new_congruence G A B r s : proves (TCase A::G) [] [] (PEqC B r s) ->
 proves G [] [] (PEqC B (New A r) (New A s)).
Proof.
 intro D. destruct (eliminate _ _ _ _ D) as (p & q & P & Q & E).
 eapply introduce; [exact (allocation_component _ _ _ _ _ P)|exact (allocation_component _ _ _ _ _ Q)|].
 pose (op := TAppC (TAppV (Force (allocator (compiler_env G))) (convertV A)) (convertC B)).
 assert (F : [] ∣ backend G ⊢FPLc op : TArr (TU (TArr (convertV (TCase A)) (convertC B))) (convertC B)).
 { unfold op. rewrite <-(FTy_inst (convertV (TCase A)) (convertC B)). apply T_TAppC;[exact I|].
   change ([] ∣ backend G ⊢FPLc TAppV (Force (allocator (compiler_env G))) (convertV A) : FTy (methods (convertV A))).
   rewrite <-gen_inst. apply T_TAppV;[exact I|apply T_Force, (proj1 (backend_ok G))]. }
 pose proof (proj2 abstract_typed _ _ _ _ F I _ basic_pl) as T.
 eapply unary_arg;[exact T|apply T_Thunk,T_Lam; [apply goodV,basic_pl|exact (component_typed _ _ _ _ P)]|].
 apply D_XiLam;[constructor;apply T_Thunk; first [exact (component_typed _ _ _ _ P)|exact (component_typed _ _ _ _ Q)]|exact E].
Qed.
Print Assumptions new_congruence.
