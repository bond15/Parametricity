# Computation relations for a compositional translation

The binary translation interprets source equality at type A as a relation H(A) on translated FPL values. Logical and program variables range over arguments respecting these relations. Application, abstraction, implication and quantification all translate rule by rule. This is the archived translation's idea. The question here is which computation relations the target logic may quantify over.

At a Church type F X, a source derivation may use its answer computation relation R at a pair of callbacks. A fresh native implementation can give those callbacks a freshly allocated key. The proof needs a law taking a proof of R for callbacks at the fresh key to a proof of R for the allocating computations. Ordinary fixpoint admissibility alone does not provide this law.

## Native representation independence

Let V(X) be any FPL value type with a free representation variable X. A package exposes this Church existential.

    ∃X.V(X) = ∀Q.U(∀X.Case X → V(X) → Q) → Q
    packν(A,v) = ΛQ.λk.(fresh_app (force k) A) v

Here `fresh_app f A` allocates a new case c and calls f[A] c. A client supplies k. The package chooses the representation A, the fields v, and a fresh key for this invocation.

`Existential.representation_independence` says that packages at two potentially different representation types are contextually equivalent provided their fields satisfy the same interface relation. In each direction, consider any pair of related closing environments for Γ. Supply an Iris relation R between the two representations under which the closed field values are related at V(R). R may depend on the environments. The proof instantiates the client's polymorphic eliminator at R, registers the two fresh keys together at R, and supplies the related fields. Native relational adequacy gives equivalence in every ordinary typed FPL context. The statement covers open packages, higher-order fields, and fields using native FPL features. It uses no source program or PL proof.

`Existential.boolean_and_pair` instantiates V(X) with X × U(X → Obs). One package stores true and a method that reports its argument. The other stores (true, false) and a method that reports its argument's first component. The representation relation identifies b with (b, padding).

`ExistentialControl.old_keys_distinguish` changes the packagers so they pass keys obtained earlier. A typed client allocates d : Case Bool and e : Case (Bool × Bool), packs true with d, and tests the supplied case against the result. It returns true for the Boolean representation and false for the pair representation. With the original fresh packagers the same client returns false on both runs. All native clients agree on the two fresh packages by the general theorem.

## Native allocation exchange

`AllocationExchange.allocation_exchange` checks the usual exchange of adjacent new binders for arbitrary open FPL computations.

    new_A a.new_B b.m  ≅ctx  new_B b.new_A a.m

The actual de Bruijn terms on the right exchange the two bound variables. The two executions allocate physical indices in opposite orders. The proof extends a finite partial bijection by matching the first new name on either side with the second new name on the other side, then simulates the rest of execution. Typed contexts preserve the comparison, including those that duplicate the subject.

## The rule

Call a relation on a tuple of computations admissible if it contains every tuple satisfying all its valid stack observations. An observation chooses two coordinates and tests each with a separately selected stack. The two coordinates may coincide. Validity quantifies over future heaps. A stack forces its subject once and may perform ordinary application, type application, or the fresh type application of the translation. Additional arguments it supplies are chosen independently of its subject.

Admissible.v checks substitution of coordinates, precomposition by these stacks, intersection and persistent guards. It also proves closure under native execution prefixes, including allocating prefixes, and under native fixpoints. FreshTests.v proves the operational interchange needed when both the stack and the tested program allocate. The proof permutes the block of fresh names for the stack with the block for the program. SemAction.v checks that every term accepted by the target rule's syntactic guard realizes one such stack under substitution.

At this point we obtain a target rule for the same admissible relation R:

    Adm(R)       c : Case A ⊢ R(M,N)
    ────────────────────────────────
      R(new_A c.M, new_A c.N)

Church.v checks the corresponding native case for the wrapped fresh-key generator, and rejects the once/twice relation that gave the archive's counterexample. GoodImport.v.in proves the exact internal formula H(F X)(wrapped newF Bool, wrapped newF Bool), with X instantiated at Case Bool and equality on names. The internal proof uses this rule on the restricted answer relation supplied by H. PullRules.v.in states the rule in full with formation and typing premises.

The choice of coordinates is necessary. The binary relation Q(f,g) saying that f true and g false have the same observations is closed under ordinary two-sided stack tests. Its diagonal pullback (f,g) ↦ Q(f,f) is not. Diagonal.v proves this counterexample in native FPL. Allowing both tests to examine f solves precisely this problem. Each test remains linear in the computation it examines.

## Exactly which derivations are translated

TypedSource.translate_typed_current translates the current source rule tree with the ordinary requirement that each sequent have a PL term context and a well-formed conclusion. It constructs an FPL derivation of the guarded relational formula. The theorem formed_raw erases the formation proofs. The script source_bridge.py builds these two presentations directly from the current PL declarations and checks that their shared definition/formation prefix agrees with the archived one. A raw source proof may contain malformed intermediate formulas. Recovering a formed proof from an arbitrary raw proof of a well-formed conclusion is a separate regularity question.

The target judgment starts from the frozen binary calculus. The build removes target identity extension, relational allocation, computation-relation closure, the logical existence-of-a-name rule and all unary admissibility constructors. It replaces left/right diagonal and binary precomposition with one pullback rule. The binary congruence, guarded intersection/quantifier rules, ordinary equality and fixpoint rules remain. Its FPL syntax includes the archive's extra relation-former for case names. The internal theorem constructs an actual proof tree in this modified target calculus. Kernel closure of that proof alone does not establish the calculus's operational soundness.

## Ordinary equality at positive interfaces

`OpenLogical.open_positive_transfer` constructs a target derivation of the literal wrapped equation. Let the value inputs `S`, computation inputs `T`, and results `B` have the grammar

    S ::= X | Bool | U T
    T ::= Q | Obs | S → T
    B ::= Q | Obs | S → B | ∀X.B | ∀Q.B

Every member of Γ may be any `S`. Function arguments may themselves take higher-order functions. The result includes arbitrary interleavings of value and computation universals, including the Church type `F X = ∀Q.U(X → Q) → Q`.

    Γ ⊢PL m, n : B       formed PL derivation of Γ ⊢ thunk m = thunk n
    ─────────────────────────────────────────────────────────────────────
    tr Γ ⊢FPL thunk(WG Γ B (trc m)) = thunk(WG Γ B (trc n)) : U(trC B)

`SimpleEquality.simple_collapses` proves that H at `S` and `T` coincides with primitive target equality for arbitrary typed native inhabitants. At a universal in the result, `Positive.positive_reflection` specializes the relation to equality and continues at the body. `OpenLogical.open_instance` applies the translated derivation, for any formula, to an arbitrary list of H-self-related native arguments. At the displayed interface, the original `WG` supplies exactly such arguments. `WrapperActions.wrappers_subst` accounts for actions on the annotations of a fixed wrapper. Rebuilding a wrapper from the shape of a substituted type is a different operation.

## A true native principle missing from the guarded object theory

Let `U₀ = ∀Q.Obs`. Let `G` be the closed target assertion “for every `f : U U₀`, the computation `Wc U₀ (force f)` is H-related to itself at `U₀` in the equality environment.” `CodeModel.generic` gives its fully expanded definition via `Hc`, `appC`, and the original `Wc`.

`MarkerRules.generic_implies_observation_collapse` constructs from any target proof of `G` a target proof of `halt false = halt true`. This is a metatheorem about proof trees. `MarkerRules.no_generic_import` concludes `¬ derivable(G)` under the hypothesis that target equalities at `Obs` preserve the observation “halts false.” A complete model for the target calculus is still needed to drop this hypothesis.

The proof interprets the target syntax in the very same calculus. A computation universal translates as `∀Q.Bool → B*`, and type application supplies a Boolean tag. Logical computation-type quantification likewise introduces a Boolean value quantifier. Every inference is preserved, including allocation, the strict-stack guard on admissible pullbacks, and fixpoint induction. Applying the interpreted `G` to `thunk(ΛQ. λb. halt b)` and specializing at distinct tags proves the collapsed equation. `MarkerRules.preserves` checks this for every inference of the trimmed target theory.

Actual native type application has no such tag. `TypeIrrelevance.native_generic` proves contextual equivalence of `(Wc U₀ (force f))[C]` and `(Wc U₀ (force f))[D]`, for every well-typed native `f` and all native computation types `C,D`. A bisimulation in `TypeIrrelevance.v` changes arbitrary type annotations while matching each instruction and fresh index. This proves the required observable behavior at this interface directly against ordinary FPL.

## Two semantic principles for native imports

The base calculus omits type-annotation irrelevance. Its marker argument applies to exactly that calculus. The `--erasure` calculus adds one equality rule. If Γ types both computations at B, and their instruction trees differ only in type annotations, infer their primitive equality at B. `TypeIrrelevance.irrelevance` proves this rule valid for contextual equivalence at every native type. The bisimulation preserves the actual fresh-name indices.

`ErasedInterfaces.generic_in_extended_target` derives the very formula `CodeModel.generic` refuted by the marker interpretation of the base calculus. More generally, a phantom computation universal preserves coincidence of H with equality. A phantom value universal receives a genuine fresh case on either side of its relational test. H-self-relatedness of the body suffices for the native function's self-relatedness because the two allocating test programs differ only in annotations. This is the argument of `InputTypes.keyed_self`, built from `KeyedInputs.v.in`.

Write `∀X.T↑` or `∀Q.T↑` to indicate that the bound variable has no occurrence in T. The following grammar gives sufficient native inputs and ordinary reflected outputs in the erasure extension.

    S ::= X | Bool | U T
    T ::= Q | Obs | S → T | ∀Q.T↑
    G ::= T | S → G | ∀X.G↑ | ∀Q.G↑
    I ::= X | Bool | U G
    B ::= Q | Obs | I → B | ∀X.B | ∀Q.B

Each context entry may have any type I. The positive universals in B may use their bound variable arbitrarily within the displayed grammar. In particular `ErasedInterfaces.imported_keyed_transfer` allows a native input inhabiting the explicitly keyed translation `U(∀X.Case X → Obs)`.

There is a further free theorem where the argument type genuinely depends on X. `GenericPayload.dependent_native_calls_TT` takes a typed native implementation

    f : ∀X. Case X → V(X) → B(X)

and two closing substitutions related at Γ. Choose any two instantiation types, any Iris payload relation R, and any pair x,y related at V(R). Applying f on both sides with newly allocated case names and then x,y yields computations related at B(R). This holds for arbitrary argument and result types V,B. The two fresh names are registered at the common chosen relation. The ordinary raw target fundamental theorem then relates f's actions on the names and the arguments. `dependent_native_calls` proves the same elimination principle for the native terminal relation.

Take V(X) = X, fix B independently of X, and choose the total payload relation. `GenericPayload.payload_independence` concludes

    Γ ⊢ f : ∀X. Case X → X → B       Γ ⊢ v : A       Γ ⊢ w : C
    ──────────────────────────────────────────────────────────────
    Γ ⊢ (fresh_app f A) v ≅ctx (fresh_app f C) w : B

This is a theorem of the actual native operational model for every result B. The values may differ in their entire instruction trees. The interpretations of logical types and predicates of the deep target calculus do not occur in its proof.

`DeepPayload.payload_contexts` proves an implication about object proof trees. If the target has the displayed equality as an inference, the grammar for G gains `∀X.X → G↑`, with arbitrary nesting inside the previous constructors. The proof uses the native equality only after H has introduced both fresh cases and the two abstract arguments. Self-relatedness of the result changes the native equality into the required H conclusion. The ordinary wrapped open source equation follows for every context and output of the enlarged grammar. The optional `--payload` build registers just this extra typed equality and checks `all_native_payload_contexts` without a rule hypothesis. This precisely identifies the additional inference. The kernel checks its object proof separately from the native proof for its contextual interpretation.

## An allocation law for the abstract generator

`GeneratorLaws.weakening_does_not_imply_allocated_hit` applies to the alternative pure-PL dictionary interpretation. A fully polymorphic closed PL allocator always returns the pair `(thunk error, thunk error)`. Discarding that pair reduces to the supplied continuation at every type and heap, so this allocator satisfies the ordinary garbage law. The exact compiled program for `new c. match c (inj c true) {x. halt true | halt false}` signals error, while the native program returns true. Thus garbage and the complete original PL proof system cannot by themselves derive even this single generated-key hit. Whether all native hit laws can consistently be added with an allocation guard is a separate question.

## Remaining obligations

- Interpret every target inference in native FPL, including higher-order predicates, primitive equality at every type, and admissibility of that equality. The stack proofs give operational laws for admissibility and a concrete Church witness.
- Derive H-self-relatedness of every wrapped native import and reflect the translated relation to ordinary equality at every PL type. The marker obstruction applies to the base calculus. Typed erasure and the explicit native payload rule cover the two larger grammars above. Products and general higher-order negative universals remain outside the wrapped equality proof. For example a native consumer of an arbitrary callback whose result mentions the bound type requires a premise relating those callback results at an object predicate. The native TT elimination theorem applies at semantic R. A general interpretation connecting the quantifiers over object predicates to these semantic relations is open.

## Reproduction

From the repository root run

    python3 -B src/Revive/FreshParam/Codexv2/Research/Target/check_native.py
    python3 -B src/Revive/FreshParam/Codexv2/Research/Target/check_binary.py --kernel-check
    python3 -B src/Revive/FreshParam/Codexv2/Research/Target/check_binary.py --erasure --kernel-check

The optional target adds the native payload rule.

    python3 -B src/Revive/FreshParam/Codexv2/Research/Target/check_binary.py --payload --kernel-check

Each command creates a temporary source tree. The binary script also accepts `--build-dir /path/to/empty-directory` to retain sources, modules and its generated Makefile. Kernel checking includes the full dependency closures of the endpoints. The binary build uses the user's FROZENSTORAGE/fresh-param-binary, the corresponding fresh-param-steps1-7 archive, and Autosubst as in the original audit. Set FROZENSTORAGE, AUTOSUBST or JOBS to override those defaults.

## First-hour review, 15:46 UTC

The full syntactic derivation translation, its Church obstruction and the repaired Church import are checked independently. The heterogeneous allocation law in FreshBinders.v now allows distinct fresh case names of different payload types to be reasoned about in one extended heap. PolymorphicBoundary.v.in proves primitive FPL equality of the original wrappers for all closed source equations at ∀X.X→Obs. It instantiates relational parametricity at equality and then applies both functions to the same abstract argument. This uses no script and no target identity extension. The positive spine work generalizes that induction over the source type. The outstanding negative universal is the obligation to relate an arbitrary native polymorphic input.

The current direction is still structural. Each of arrow application, value-type application and computation-type application has a single independently checked closure lemma. Expanding substitutions in a product wrapper has been slow. The next proof uses the wrapper's naturality with explicit substitution equations so that normalization time does not drive design decisions.

## Second-hour review, 16:46 UTC

The open positive transfer and the marker interpretation have completed clean independent builds and a full `rocq check -o` together. Rocq listed no axioms. The marker construction tested the whole proposed target theory against its claimed endpoint, yielding a single missing inference at `∀Q.Obs`. Direct execution with the actual FPL rules establishes that inference's intended observation for every native input, through the general annotation bisimulation. This identifies a precise extension worth testing. The next investigation derives the blocked import inside a separately built theory with typed annotation irrelevance and checks which negative inputs that same general law handles.

The pure allocator experiment established that every unused allocation can reduce correctly while an immediately used dictionary still fails its own dispatch. Strengthening the allocator's garbage law does not solve the fresh dispatch problem. Quantified properties of arbitrary method pairs and laws restricted to returned dictionaries require different hypotheses.
