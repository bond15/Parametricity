# Equality under changes of world

In relational parametricity, instantiating an abstract type independently in two executions permits a heterogeneous relation between them. Identity extension also requires equality when comparing an execution with itself. In FPL these executions may have allocated different names. A comparison that identifies name 0 on the left with name 1 on the right cannot be reused to identify two names on the left. Rocq verifies this failure using the native Iris heap invariant and a permutation of two allocated Boolean keys. [Diagonal.v](Diagonal.v)

## A direct native identity-extension result

Let `B = ∀X. X → Obs` and take any two FPL computations `m,n : B` in the empty term context. Then

$$m ≅_{ctx} n  ⇔  (qC(B,m,n) ∧ qC(B,n,m)).$$

Here each occurrence of `qC` is the existing native Iris logical relation, asserted in every ghost instance. It tests all of its original related arguments, including raw probes. Both programs may allocate and inspect tags internally. [NativeProbe.v](NativeProbe.v)

To prove the forward direction, instantiate native self-relatedness at the total relation on the abstract argument. This relates a call on any raw value to the single typed probe `m[Bool] true`. Contextual equivalence compares the typed probes of `m` and `n`. Applying self-relatedness of `n` in the other direction yields observational inclusion for the original raw argument. Changing the pure right-side termination witness of Iris `OE` reconstructs `qC`. Native soundness supplies the reverse direction. The generalization to arbitrary higher-order pure types and the proof rule for formulas are open. [NativeProbe.v](NativeProbe.v) · [NativeEquality.v](NativeEquality.v)

## Worlds and reindexing

A world for a set of executions $I$ records a sequence of allocations. A cell gives the optional payload type at each execution and a saved payload relation. At finite rank $n+1$, the saved relation may inspect a rank-$n$ world. A function $f : J → I$ chooses, repeats, or forgets executions. Pullback along $f$ acts on the entire allocation history, including the saved relations. It preserves identities and composition and commutes with fresh allocation. [Runs.v](Runs.v)

A relation at $I$ assigns a predicate to every $f : J → I$, rank, and $J$-world. It is natural under further changes of coordinates, persistent under heap extension, and downward closed in rank. Duplicating coordinate $j$ gives its *endpoint relation*. A span additionally permits replacing each component of a related tuple by an endpoint-related component. Endpoint relations are partial equivalence relations. Mixed relations may be asymmetric or nontransitive. An ordinary heterogeneous relation between two PERs has exactly the prescribed mixed edge and endpoint diagonals. [Endpoint.v](Endpoint.v) · [Edges.v](Edges.v)

The interpretations of all native value and computation types preserve spans and commute with reindexing. This includes free type variables, both universal binders, and dynamically tagged sums whose payload may have higher-order type. These are structural theorems. A term fundamental theorem also needs a choice of ground observations and computation relations compatible with evaluation. [Reindex.v](Reindex.v) · [Dynamic.v](Dynamic.v) · [Spans.v](Spans.v)

## Native observations

At every open FPL interface, two typed computations are contextually equivalent exactly when every typed closing observation context proves the existing native Iris relation `OE` in both directions. More generally each endpoint may have its own interface, closing context, initial heap, and tester. Reify each tester as a closed FPL observation. The two observed runs agree exactly when Iris proves `OE` between their reifications in both directions. At closed `Obs`, one direction of `OE` is equivalent to inclusion of the three ordinary FPL observations. [NativeEquality.v](NativeEquality.v)

Ordinary open FPL contextual equivalence is equivalent to agreement under all typed heap tests. A test first closes the open interface with a native context, then uses a typed Boolean/error observer with access to already allocated names. The proof constructs a closing program that recreates the entire finite heap by fresh allocations. On an arbitrary pair of typed interfaces, a family of paired heap tests determines a relation closed under independent native contextual equivalence at either endpoint. At a single interface the orthogonal of its equality-preserving tests is exactly contextual equivalence. [HeapAbstraction.v](HeapAbstraction.v) · [Observation.v](Observation.v) · [AnswerRelations.v](AnswerRelations.v)

## Why a limit alone does not give identity extension

1. At rank $n$, two tagged values may agree through $n$ inspections and return different Booleans after $n+1$. There is a typed native inspector for each $n$. If each finite rank uses full ground observations, a single closed native function, taking a Boolean key and a dynamic sum and trying the key, fails its own arrow relation at every rank. [FiniteDepth.v](FiniteDepth.v) · [FunctionDepth.v](FunctionDepth.v)
2. A complete world is a family of finite worlds consistent under truncation. At a complete world, if the arguments of a native tag comparison are related at all ranks, every execution agrees on success or failure. On success the payloads satisfy the key's relation at all ranks. [Towers.v](Towers.v)
3. Rebuilding the function space using only *complete* arguments gives another precise obstruction. Consider two native functions at `Case Bool → Obs` in a heap with one saved key. One always answers true. The other returns false exactly when its argument is the saved key. If the key's relation agrees with the Boolean relation up to rank $d$ and is empty thereafter, the functions agree on every admissible argument in every future heap. When the key carries the actual Boolean relation, the two programs disagree. The first worlds agree with that last world to arbitrarily large finite rank. Consequently **no** predicates $P_n(w_n)$ represent this complete arrow by $∀ n.\, P_n(w_n)$. The cutoff relations are permitted by the stated span axioms and all have empty intersection across ranks. Requiring a canonical presentation of each complete payload relation would change this hypothesis. This example also arises at the pure shape `X → Obs` when `X` ranges over native types. [NegativeLimits.v](NegativeLimits.v)
4. Bounding the observed run and allowing the other run unlimited time yields ordinary observational equality when quantified over all budgets. This symmetric comparison is nontransitive at every positive finite budget. More generally, a transitive finite comparison which validates heap-independent native reductions and identifies all pairs lacking an affordable outcome equates immediate true and immediate false. [Budgets.v](Budgets.v)

The open obligation is to extend reflection from typed heterogeneous observations to the relational interpretation of every pure type at identity, including type variables. The current native logical relation `qC` quantifies over arbitrary spines and substitutions satisfying its semantic predicates. Using the reflection result above at those quantifiers requires a typed realization of their probes, or a model that validates typing and the higher-order logical rules with typed probes throughout. The counterexamples identify assumptions that cannot be combined inside the particular finite-world construction. The wrapped transfer theorem has a separate proof.

## Reproduce

From the repository root run

```sh
python3 src/Revive/FreshParam/Codexv2/Research/Worlds/check.py --kernel-check
```

The command copies the original sources to a temporary directory, builds the necessary dependencies, and invokes the Rocq kernel checker on all modules in this directory. It accepts `JOBS` as the parallel build limit.
