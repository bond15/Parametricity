# Native predicates and admissibility

## A counterexample in the exact unary archive

The steps 1–7 FPL calculus derives the closed assertion

```
∀B̲. ∀u,v : U B̲. u = v.
```

At `Obs`, take the thunks of `halt true` and `halt false`. The empty FPL program context observes different Booleans. The current PL logic rejects this same equation by its original adequacy theorem. [Archived derivation](UnaryArchive.v.in) · [Source nonderivability](SourceSeparation.v)

Fix computations $m,n$. The archived rule `F_AdmUEq` declares the constant predicate $P(x)=(m=n)$ admissible. The archive encodes this as admissibility of $R(x,y)=P(x)∧x=y$. A pair of identical constant functions $f,g$ preserves $R$ since its premise already contains $m=n$. Then `F_FixInd` gives $R(\mathrm{fix}\,f,\mathrm{fix}\,g)$, whose first conjunct is $m=n$. Taking $m,n$ to be the forces of arbitrary thunk variables gives the displayed theorem.

The contradiction concerns the target archive's equational semantics. The derivation lies entirely in the allocation-free program fragment. To rebuild it, the checker copies the original `fresh-param-steps1-7/FPLLogic.v`, `FPLRules.v`, `PLRules.v`, and `FP.sig` into an empty directory, uses the current repository's `PLLogic.v` and operational semantics, and runs the standalone Rocq kernel. The checked `FPLLogic.v` had SHA256 `239659f7d1e63ec60ab95a89efad97e33609c556e2389b9b440dee60b462d90f`.

```bash
python3 src/Revive/FreshParam/Codexv2/Research/Fibres/check_unary.py
```

## An exact repair for two rules

Write $m_i→m$ if, for every typed native closing context $C$ and each terminal observation $o$, $C[m]$ reaches $o$ iff some $C[m_i]$ reaches $o$. The observations are true, false, and error. Tests that already hold names give the same limits. Write $⊥_B$ for the divergent computation at $B$. A binary relation is admissible when it contains the two bottoms and is closed under paired limits. A computation relation must also relate the two errors and respect contextual equivalence. [Definitions](Admissibility.v) · [Tests at arbitrary heaps](HeapLimits.v) · [Computation relations](RelationFormers.v)

For native terms $m[x],n[x]$ of the same computation type, let $P(x)$ mean $m[x]≃n[x]$. Write $\mathrm{Adm}_u(P)$ for admissibility of the archive’s diagonal $P(x)∧x≃y$. At arbitrary open interfaces,

```
Admᵤ(P)   ⇔   m[⊥] ≃ n[⊥].
```

Every native term context preserves these limits. Its two images therefore give a limit-closed equality predicate. More generally, if $P$ is limit-closed, $\mathrm{Adm}_u(P∘k)⇔P(k(⊥))$ for any native computation template $k$. Strictness of $k$ suffices when $P$ is admissible. The equivalence also covers constant maps into $P$. [Equalizer theorem](Equalizers.v) · [Unary composition theorem](UnaryPredicates.v)

Let $P(f)$ say that $f(\mathrm{true})≃f(\mathrm{false})$. This is admissible because each side diverges at the bottom function. Let $k$ discard its input and return `λb. halt b`. Now $P(k(⊥))$ fails on the empty context. This refutes the archive’s unrestricted `F_AdmComp` even when its premise meets the corrected equality criterion. [Checked example](UnaryPredicates.v)

The source-style equality-admissibility and fixpoint-induction schemas hold for this native interpretation. Equality here is the existing contextual equivalence of thunk values through Church return. Forcing induces an isomorphism with native computations, proved for arbitrary open types and contexts. The fixpoint proof uses finite approximants of the native evaluator. [Thunk isomorphism](ThunkSort.v) · [Fixpoint induction](FixClosed.v)

An equivalent repair preserves unrestricted precomposition. Define admissibility to mean closure under limits and put the base case $R(⊥,⊥)$ directly on the fixpoint-induction rule. For every extensional, limit-closed $R$ on two native thunk types, its full `FixClosed(R)` conclusion holds iff $R(⊥,⊥)$. For necessity, instantiate the conclusion with the two identity functions. Both fixed points diverge. For sufficiency, apply finite-approximation induction with the supplied base. [Exact induction criterion](InductionCriterion.v)

## Admissibility and the Church quantifier

There is a second obstruction even with these two corrections. At the Church type of a returned fresh key, let $P(m)$ assert that running $m$ once and comparing the key with itself has the same observation as running $m$ twice and comparing the two keys. The diagonal relation $P(m)∧m≃n$ is a genuine computation relation. It respects contextual equality, relates the two errors and bottoms, and is closed under observational limits, in every starting heap on the carrier of native programs initially typable at the empty store. The result holds for the literal equality predicate expressed in the archived syntax. [Admissibility and the closed program carrier](ChurchEqualizer.v) · [Native formula](../NativeObligation/Unary.v)

A continuation returning its input key passes both tests on every related input. The freshly allocating Church producer gives true in the one-run test and false in the two-run test. Consequently the producer fails the polymorphic instance that quantifies over this relation, even with freshly supplied keys. A native computation-relation class for that instance must impose compatibility with allocation in addition to its limit and bottom properties. [Joint counterexample](ChurchEqualizer.v) · [Two evaluations](../Parametric/ChurchTest.v)

## The boundary and its limits

* The native import and export of the paper's public interface preserve observational limits. For public and ordinary binary predicates agreeing on represented pairs, admissibility on either side is equivalent. This supplies an interpretation of the higher-order operations `PAdm` and pointing in any prior predicate environment. [Boundary comparison](Admissibility.v) · [Higher-order predicate](AdmissibilityPredicate.v)
* Paired typed native observers present proper, limit-closed relations. Such a relation is a computation relation exactly when its observers agree on the two divergent programs and on the two errors. Ordinary contextual equivalence is fixed by this double-orthogonal closure. [Native test theorem](HeapLimits.v)
* A substitution-closed collection of type codes validates the positive and negative type-quantifier comparison, introduction, and elimination laws. The closed native types form such a collection, including `Case` and `OSum`. [Type quantifiers](TypeQuantifiers.v) · [Closed native indices](ClosedIndices.v)
* Restricting a polymorphic relation to PL-definable type arguments and providers loses a native Church-dictionary observation, for every choice of its binary relation labels. At `∀x:X`, restricting native values to the empty store loses freshly allocated inhabitants. Extending the store while quantifying over free type expressions still loses closing type substitutions. Every closed native positive type has a value after a finite allocation. [Definability obstruction](Definability.v) · [Empty store](EmptyInput.v) · [Free index](OpenIndex.v) · [Inhabitation](FutureTypes.v)

These results validate operational admissibility and rule out specific interpretations of quantifiers. The full comparison of the recursive relational interpretation with public equality at polymorphic types remains open in this development. The checked formation theorem for computation relations is independent of identity extension. [Formation](ComputationRelations.v)

Rebuild the native proofs from their original transitive source dependencies and run the standalone kernel with

```bash
python3 src/Revive/FreshParam/Codexv2/Research/Fibres/check_native.py --kernel-check
```
