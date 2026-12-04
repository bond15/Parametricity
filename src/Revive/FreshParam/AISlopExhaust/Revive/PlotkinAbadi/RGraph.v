(* Reflexive graphs (after Fresh-Parametricity/src/ReflexiveGraphs.agda).
   Vertices V, edges E, source and target ∂₀, ∂₁ : E → V, and identity edges I : V → E
   with ∂₀ (I A) = A and ∂₁ (I A) = A.
   A homomorphism maps vertices and edges and commutes with ∂₀, ∂₁ and I. *)

Record RGraph := {
  V   : Type;                         (* vertices *)
  E   : Type;                         (* edges *)
  src : E -> V;                       (* ∂₀ *)
  tgt : E -> V;                       (* ∂₁ *)
  Id  : V -> E;                       (* I *)
  src_Id : forall A, src (Id A) = A;
  tgt_Id : forall A, tgt (Id A) = A
}.

Arguments src {G} r : rename.
Arguments tgt {G} r : rename.
Arguments Id {G} A : rename.

Notation "∂₀" := src.
Notation "∂₁" := tgt.

(* homomorphisms ("relators") *)
Record RHom (G H : RGraph) := {
  Fv : V G -> V H;
  Fe : E G -> E H;
  F0 : forall r, ∂₀ (Fe r) = Fv (∂₀ r);
  F1 : forall r, ∂₁ (Fe r) = Fv (∂₁ r);
  Fi : forall A, Fe (Id A) = Id (Fv A)      (* identity extension *)
}.

Arguments Fv {G H} f A : rename.
Arguments Fe {G H} f r : rename.
Arguments F0 {G H} f r : rename.
Arguments F1 {G H} f r : rename.
Arguments Fi {G H} f A : rename.

Definition RHom_id (G : RGraph) : RHom G G := {|
  Fv := fun A => A;
  Fe := fun r => r;
  F0 := fun r => eq_refl;
  F1 := fun r => eq_refl;
  Fi := fun A => eq_refl
|}.

Definition RHom_comp {G H K : RGraph} (f : RHom G H) (g : RHom H K) : RHom G K := {|
  Fv := fun A => Fv g (Fv f A);
  Fe := fun r => Fe g (Fe f r);
  F0 := fun r => eq_trans (F0 g (Fe f r)) (f_equal (Fv g) (F0 f r));
  F1 := fun r => eq_trans (F1 g (Fe f r)) (f_equal (Fv g) (F1 f r));
  Fi := fun A => eq_trans (f_equal (Fe g) (Fi f A)) (Fi g (Fv f A))
|}.

(* products (RG×): everything pairwise *)
Definition RG_prod (G H : RGraph) : RGraph := {|
  V := V G * V H;
  E := E G * E H;
  src := fun r => (∂₀ (fst r), ∂₀ (snd r));
  tgt := fun r => (∂₁ (fst r), ∂₁ (snd r));
  Id := fun A => (Id (fst A), Id (snd A));
  src_Id := fun A => match A with (a, b) => f_equal2 pair (src_Id G a) (src_Id H b) end;
  tgt_Id := fun A => match A with (a, b) => f_equal2 pair (tgt_Id G a) (tgt_Id H b) end
|}.

(* the reflexive graph of types and relations (set): an edge is a pair of types with a
   predicate between them; identity edges are equality *)
Definition SetRG : RGraph := {|
  V := Type;
  E := { AB : Type * Type & fst AB -> snd AB -> Prop };
  src := fun r => fst (projT1 r);
  tgt := fun r => snd (projT1 r);
  Id := fun A => existT (fun AB : Type * Type => fst AB -> snd AB -> Prop) (A, A) (@eq A);
  src_Id := fun A => eq_refl;
  tgt_Id := fun A => eq_refl
|}.
