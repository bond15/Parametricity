# From a PL equality proof to wrapped FPL contextual equivalence

Let `Γ ⊢ M,N : B` in PL, with PL types throughout the interface. Write `W(M)` for the project's `WG Γ B (trc M)`. The theorem in [Main.v](Main.v) is

```text
Γ ; [] ; [] ⊢PL PEqC B M N
─────────────────────────────────────────
tr Γ ⊢FPL W(M) ≅ctx W(N) : tr B .
```

The conclusion quantifies over every well-typed closing FPL context. The observations are true, false and error. The source judgment, translation, wrapper, target reduction and contextual equivalence all come from the parent project. [Roadmap.v](Roadmap.v) states the theorem using only those definitions.

## The two lemmas

Fix an interface Γ ⊢ B. Write |P| for the erasure of a PL term P in the source model. Each closing FPL context C at the translated interface determines a predicate O(C,p,o) on a source realizer p and an outcome o.

1. **Adequacy.** C[W(P)] ⇓ o iff O(C,|P|,o). Here ⇓ is ordinary FPL execution from the empty store. [observer_adequacy](ObserverModel.v)
2. **Extensionality.** If the source model relates p and q at Γ ⊢ B, then O(C,p,o) iff O(C,q,o). This applies to arbitrary related realizers. [observer_extensional](ObserverModel.v)

Given a PL derivation of M=N, source soundness relates |M| and |N|. Fix C and o. The proof is the chain below. [Source soundness](ScriptReplay/Soundness.v), [model_pair](ScriptReplay/LiteralTransfer.v) and [the transfer proof](Main.v)

```text
C[W(M)] ⇓ o   ⇔   O(C,|M|,o)   ⇔   O(C,|N|,o)   ⇔   C[W(N)] ⇓ o .
```

## How the predicate is constructed

First move the wrapper into the observer. Each C gives a single closing **FPL** context K at the original interface Γ ⊢ B. For every well-typed P, K[P] has the same outcomes as C[W(P)]. The construction accounts for the binders around the hole of C. [client_observations](ObserverModel.v) and [reopened_client](Bridge/OpenCharacterization.v)

Now interpret K by structural recursion as a function H on realizers. The plugging lemma gives emit(K[P]) = H(emit(P)). On source programs emit(P) = |P|. FPL allocation, injection and matching are interpreted by typed methods using control and binary choice. O(C,p,o) holds when some certified finite record resolves these choices so that H(p) returns o. Each fixed record already respects relatedness of inputs p and q. [Context interpretation and plugging](ScriptReplay/LiteralTransfer.v), [term interpretation](ScriptReplay/Emission.v) and [experiment_extensional](ObserverModel.v)

The operational work is proving both directions at ground type. Every native observation yields a certified record, and each accepting execution with a certified record yields a native observation. The two simulations share one interaction relation. Each transition specifies a successor and a condition authorizing the step. The public history contains exactly enough information to check that condition. [Ground characterization](ObserverModel.v), [interaction relation](Logic/Pull/Bidirectional.v) and [public_authorization](Abstraction/Conservativity/TwinCommands.v)

## Why these choices matter

- **Moving the wrapper.** The PL β-law equates (ΛX. halt true)[Bool] with halt true. Its wrapped left side allocates an unused key. On the empty record the left requests an allocation command and the right already returns true. Thus the tempting direct proof that the two wrapped codes agree on every fixed record fails even at Bool observation. [Checked β-example](Abstraction/Conservativity/Allocation.v)
- **Using the source model.** There is a fixed FPL client and a pair of source programs that agree in every ordinary PL context. The client returns different Booleans on their wrapped translations. Even a family of ordinary PL contexts with an existential choice of accepting test cannot represent this client's true observation. Semantic tests give the extra expressive power, and PL soundness ensures that they still respect derivable equations. [dictionary_observer_has_no_PL_tests](Boundary.v)

## Check it

From the repository root, with the project's Rocq, Iris and stdpp available, run

```sh
python3 -B src/Revive/FreshParam/codexClean/check.py
```

This compiles the development in a temporary directory and runs the independent Rocq kernel checker. Append `Main` to check just the dependency closure of the theorem. [Example.v](Abstraction/Conservativity/Example.v) applies it to two packages implementing the same abstract interface with different representations.
