# Research checkpoints, November 23, 2026

Toronto times. The three-hour run started at 09:46:48. The requested review cadence changed from hourly to every 30 minutes at about 10:26. The checkpoints after that change are anchored to the beginning of the run.

## First checkpoint, reported at 10:26

**Question.** Can a compositional proof translation account for a client that supplies its own implementation at a polymorphic interface?

**Checked.** The ordinary higher-order logical rules translate under untagged logical quantification. A single closed PL term refutes the proposed conjunction that all bare translations satisfy a unary predicate and that every term satisfying it equals its wrap. At a Church type the source logic yields a concrete elimination law. The fresh native key generator fails its proposed interpretation with answer relations constrained only by error and finite approximation. It satisfies the corresponding law with answers closed under suitable elimination-stack tests.

**Decision.** Continue with two independent constructions. Use type-indexed retractions for the interface, and use relations preserved by allocation and recursion for computations. Each construction addresses a specific derived law or counterexample. A complete native interpretation of PL identity extension and arbitrary FPL imports is still open. A ten-minute strategy reset was not needed at this checkpoint.

## 10:46, one hour

**What changed.** The user allowed an alternative to a globally defined wrapper. The locally scoped introduction Λᵛ X(c).m compiles to ΛX.new_X c.m at the ordinary native universal. Local.v checks native beta and eta and identifies a one-binder conversion from the explicitly keyed type with the paper's fresh application. LocalSubstitution.v checks the substitution square by syntactic equality. LocalExamples.v tests a body that actually uses its key. The old conservativity theorem gives the contextual transfer consequence at these ordinary interfaces. The source-only joint build of LocalTransfer.vo completed. The separate local compiler across the paper's explicitly keyed interfaces proves agreement with its original wrapper at every PL type.

**Decision.** Keep the local interface and address identity extension directly. It keeps the fresh case private even for unknown clients; it also makes ordinary type application an elimination that preserves the proposed computation algebras. The distinction is experimentally testable, and the substitution and beta/eta laws are checked. Continuing this direction is principled. A ten-minute strategy reset was not needed. The old operational proof is still present in the contextual corollary. No full new proof translation or sound semantics of the repaired target calculus is claimed.

## 11:16, ninety minutes

**Checked result.** FreshLogic.proof_translation carries every well-formed sequent and unrestricted PL derivation to the alternative local public interface. FreshLogic.native_equality_sound proves that any typed equation certified in its assertion logic is preserved by every native FPL context. Native programs keep their original operational semantics. The target initially normalized the native weakening equation for allocation and then treated the allocator as an abstract polymorphic operation.

**Failed test.** Under c : Case Bool, the body (λx.halt true) c equals halt true. Both our symbolic and native calculi prove this. Placing them underneath new_Bool gives two natively equivalent programs. The normalizer sees c in the left body, keeps that allocation and removes the right one. The abstract allocator is allowed to raise an error. NormalizedCounter.no_native_new_rule proves that the symbolic calculus therefore lacks congruence under native allocation. Adding another local simplification for β would address only this example.

**Strategy review, 11:16–11:26.** This was the point to stop adding normalization rules. The good part of the syntactic drop construction is a standalone, verified native normalization theorem. The failure belongs to using its chosen normal form as the sole possible implementation of a logical assertion. The prelim requires congruence under the native operations and emphasizes genuine fresh generation. The new design should therefore pass both an open congruence test and a test where a native implementation actually uses its key.

A candidate keeps two pieces of information with each program expression in a logical proof. It has its native term, and a chosen representative proved equal using the native computation rules. Logical application, quantification and cut share explicitly typed representatives. At an allocation node one can allocate in the representative as well, irrespective of whether an optimization would have removed it. For source code the representative is structurally induced by the local abstraction rule. This design needs an independent soundness theorem after linking with the actual allocator. A remaining distinction is the interpretation of higher predicates at the represented interface versus arbitrary predicates on all native observations.

**Decision after review.** Prioritize the proof with explicit representatives. UniformContexts.new_congruence already verifies the required allocation rule for the underlying abstract algebra. Presentation.proof_translation and Presentation.cut isolate how the choice of representative is shared across sequents. The remaining test is to instantiate this construction with native equality evidence, prove its equational adequacy and exhibit the allocation rule at the displayed native terms. The deterministic normalizer stays as an independently checked counterexample to using a single representative for all purposes. For the second test, specialize the fresh binder to the prelim's captured-tag program and seek contextual equivalence to the constant-false polymorphic function at its whole interface.

## 11:46, two hours

**What the review changed.** The typed target now records the native computation rule justifying each chosen representative. All four quantifier introductions and eliminations have actual substitution constructions. All typed native program contexts preserve certified equality, including new. Main.proof_translation and Main.native_soundness compile in the joint tree. Paper.wrapped_transfer retains the exact keyed wrapper at the observational endpoint. Its two boundary witnesses come from the earlier type-world fundamental theorem.

**Live-key test.** Nominal.captured_key derives that the prelim's captured-tag test, sealed at its ordinary universal interface, is the constant-false polymorphic function under a free saved key in arbitrary FPL contexts. A general native rule underlies the derivation: a fresh key cannot match a previously obtained open sum. No script is used for this law.

**Decision.** The failure identified at ninety minutes is repaired at the level where it occurred. Continue with the distinction between represented higher-order predicates and fully native predicates, and with the explicitly keyed interface. No further normalization cases are needed.

## 12:16, two and a half hours

**Decision.** Put fresh allocation at the point where native code asks for a case symbol. At an ordinary universal, source terms and assertions can be included literally. Importing a keyed implementation discharges its argument with a freshly allocated symbol on each instantiation. BoundaryOnly.plug_keyed checks this operation throughout an open sequent, including hypotheses containing the imported variable.

**Why this is a different construction.** A sequent can use the raw native formula itself as its cut formula. Different choices of implicit compiler type annotations give the same erased operands and logical types. RawLogic.any_reading and RawLogic.cut check that those choices can be discarded. This proof does not choose natively equal implementations for occurrences of a value. In the earlier calculus with such choices, Incoherence.reflexivity_marks distinguishes two presentations even of reflexive equality. RawLogic.translate and RawLogic.sound compile at this checkpoint.

**Native test.** An arbitrary open keyed consumer at ∀X.Case X → X → B, with X absent from B, observes the same behavior at every pair of types and typed payloads when instantiated freshly. GenericPayload.payload_independence checks this directly in native FPL. The native proof uses no script. The remaining issue for the complete raw logic is validity of native generation laws for its abstract allocator. A general native model connecting all higher-order hypotheses to the prelim's FPL logic remains open. Continue with that precise distinction and source-only reproduction.

## 12:46, three hours

**Checked.** ExistentialCoherence.source_representation_independence starts with a derivation equating ordinary PL Church packages. It concludes contextual equivalence of packages that allocate exactly when passing their hidden type to a native client. Existential.representation_independence gives an independent native proof from a relation on the fields. ExistentialControl.old_keys_distinguish separates the same Boolean and pair implementations when the packages pass saved keys. Kernel replay of all 146 research modules in this snapshot reported no axioms, unsafe recursion or unchecked positivity. The 253 source and reference files inherited from Codex agree byte for byte with the original.

**Decision.** The local fresh interface has an equational retraction, a native representation-independence proof, and a separating client when freshness is omitted. Keep it. The user removed the three-hour limit. Continue investigating an actual native logical derivation at this interface, including which rules it needs and whether native higher-order substitution can be sound. One obstacle is already known: the archived target's unrestricted admissibility and fixpoint induction together derive halt true = halt false. An embedding into that whole theory alone cannot establish observational soundness.

## November 23, 15:56 Toronto, thirty minutes after resuming

**Result.** Every well-formed source sequent now has a native FPL derivation after linking. PublicSequents.public_sequent also transports a whole sequent to the public context tr Γ by reading the inputs through the graph of the actual adapter. At equations, Publication.open_export checks the object equation and ordinary contextual equivalence of the same two public terms. ModuleBoundary.paper compares each term separately with the prelim's exact wrapped translation, at every open interface. Packages.representation_independence gives native object equality of the concrete fresh packages.

**Rule check.** The proof still goes through after deleting all the nominal program laws and the auxiliary unary admissibility rules from the archived calculus. The single-binder retraction uses Drop when an imported module ignores its new case. The archive as a whole equates halt true with halt false, even without names. SourceSeparation checks that the current PL logic distinguishes these outcomes. The flaw belongs to the archived recursion rules.

**Strategy review.** The proof now derives the public terms from one ordinary module argument. Its agreement with the prelim follows from β reduction, substitution through the input and output adapters, and the existing theorem at the native boundary. These steps address the stated theorem at arbitrary types and contexts. The counterexamples to proposed native models have identified a separate obligation. Direct observational soundness of identity extension requires relations compatible both with the allocation of a private related name and with higher-order uses of that name. Finite-level equality of stored relations has an independently checked failure at a function type. Retain the checked private-allocation and strict-observation results. Further counterexamples to this same finite-level construction would not advance the proof.

**Verification.** The 253 source and reference files common to Codex and its copy still agree byte for byte. The original three-part reproduction now includes the shared-rule target and the independent unmodified unary-archive audit. A fresh build is running on the latest source snapshot.

## November 23, 16:17 Toronto, final verification

Rocq rebuilt and kernel-checked the final 239-module development, including the proof translation in both target calculi, public modus ponens, and the Boolean-versus-pair package theorem. The kernel reported no axioms or unsafe fixpoints. The full reproduction also finished with exit status 0 on the preceding 238-module snapshot, including both binary archive builds and the independent unary counterexample. Reproduce from the repository root with `JOBS=4 src/Revive/FreshParam/Codexv2/Research/check.sh --kernel-check`.

The source derivation gives two conclusions. Its rule-by-rule image gives an FPL deduction. Its independent interpretation gives contextual equivalence at the prelim's wrapped endpoints. A direct native model validating higher-order identity extension at every type remains open. The general observational proof uses finite scripts.
