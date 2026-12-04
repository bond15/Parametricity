# E. The nominal realizer model at T3

**Go at T3.** Every closed FPL term at the stated T3 passes the extensional realizer test. In C's example the successful match recovers exactly the thunk that was sealed. Applying the callback makes the program hand that same callback back to its argument. Finite PL unfoldings suffice for every finite observation. The argument extends to all closed T3 terms because the only value they send across the typed interface is a thunk, and its parameter has rigid type `X`. T1, T2, and A's Boolean-order test also pass. Unrestricted (P) remains open.

## The judgment and the two sanity checks

Fix nominal value PERs `P,Q` and any allowed, saturated relation `S` between their domains. Write `O` for the observation PER. Write `k·v` for `(force k) v`. At T3 the two argument relations are

```
K_S(k,k′)  iff  for every x S x′,       O(k·x, k′·x′)
H_S(h,h′)  iff  for every k K_S k′,     O(h·k, h′·k′).
```

Each quantifier includes the two endpoint-domain premises of `arrR`, and a value of thunk type is a thunk. For example, an argument to `H_S` must also satisfy `K_P(k,k)` and `K_Q(k′,k′)`. The T3 goal is `O(f h, f h′)` for every such pair of endpoint inhabitants related by `H_S`. Type applications erase. These are full extensional quantifiers over realizers, including ones without FPL typings. The base model takes `O = TT(Lift obs_rel)`. Its tests observe the two Boolean halts and error. We use its nominal counterpart with the same tests and fresh allocation up to renaming. The added primitives allocate atoms, tag values, and match by atom equality. As in CBPV, a thunk exposes its body only by being forced. [Model.v](../../Model.v#L346) · [arrow and quantifier clauses](../../Model.v#L431) · [logic/model agreement](../../LogicModel.v#L941) · [stack observations](../../Unwind.v#L191)

**T1, `∀X. X → X → Obs`.** Evaluate the source applied to two distinct variables of rigid type `X`. Neither can head a Boolean test, a force, a name comparison, or an observable halt. Unsealing can give back one of these variables, still at type `X`. Thus the open computation reaches a fixed Boolean halt or error, or runs forever internally. Substituting any two realizer values for the variables preserves this behavior. Fresh choices can avoid the finite support of both substitutions and of the observing stack. The same ground behavior on both sides gives `O`, for any two input pairs in `S`. [Value and computation typing](../../Typing.v#L21) · [operational rules](../../OpSem.v#L14)

**T2, `∀X. U(X→Obs) → Obs`.** Leave the argument `g` free. A first external call at result type `Obs` would have to be `g·v` with `v : X`. In the residual context containing just `g` there is no such value. Inversion of value typing at rigid `X` leaves only a variable of that type. This remains true after any sequence of private allocations, matches, and substitutions, by preservation. Thus the closed T2 test cannot even make its first call. It has the same ground behavior for arbitrary related realizer arguments. [Preservation and canonical forms](../../Safety.v#L297)

The briefs also use a polymorphic T2 variant, written in CBPV as `∀C̲. U(∀Y. Y → C̲) → C̲`. Here the first external head *can* be `(force g)[T] v`. Instantiate the hypothesis on `g,g′` at the total PER on erased values on each side and the total relation between them. It contains the two erased arguments even when `T` is private. The hypothesis gives the required relation at `C̲`. For a prefix containing allocations, apply this reasoning under each pair of stable tests, choosing fresh atoms outside their supports. Finite reduction then preserves each observation. The same argument at each endpoint gives the domain premises for relative test closure. Internal error and divergence use pointedness. [Callback-free variant](C-bisimulation.md#5-t1-and-t2) · [relative closure](../../TT.v#L86)

## The self-application in C

Here is the source program, with local definitions expanded by substitution. There is no `fix` in it. [C's T3 term](C-bisimulation.md#5-t1-and-t2)

```
f = ΛX. λh. new a : Case(U(OSum → X → Obs)).
      let w = thunk(λo. λx. match o with a
                               { g ⇒ h·(thunk(λy. (g·o) y)) | ℧ })
          t = inj_a w
          k = thunk(λx. (w·t) x)
      in h·k
```

After allocation, `t` has tag `a` and payload `w`. This is the only input on which this code matches. For **every raw value** `v`, the actual reduction is

```
k·v  →*  match t with a { g ⇒ h·(thunk(λy. (g·t) y)) | ℧ }
     →   h·(thunk(λy. (w·t) y))
      =α h·k .
```

The last line uses the *value* `t` already in the closure. Renaming the bound variable `y` to `x` gives the original thunk literally. The argument `v` has disappeared. Forcing `k` without applying it produces a lambda. An additional argument frame beyond `v` stays on the stack across this reduction.

**Closing the apparent circle.** Let `Ω` have no finite observation. For each supplied `h`, form the ordinary PL callback expressions

```
q₀(h)     = thunk(λx. Ω)
qₙ₊₁(h)   = thunk(λx. h·qₙ(h)).
```

Induction on `n` gives `K_S(qₙ(h),qₙ(h′))` and both endpoint-domain facts. At zero all applications diverge. At a successor the argument is ignored and `H_S(h,h′)` applies to the preceding pair. For the two domain facts use the respective endpoint assumptions on `h` and `h′` in the same induction. In particular `O(h·qₙ(h), h′·qₙ(h′))` for every `n`.

Fix **one** raw `h` and one raw observing stack. A run of `h·k` reaching a designated observation has made finitely many applications of copies of the displayed callback. Choose `n` larger than that number. Substituting the finite unfoldings gives the same observation. To see the converse, mark the callback supplied to `h`. Duplicating or storing it duplicates or stores its mark. Forcing a marked thunk exposes a lambda in either run. Applying that lambda exposes `h` with the next marked callback after the private reductions above. A successful run with a finite unfolding cannot have demanded the cut `Ω`. Replacing every used unfolding by `k` therefore reproduces the run. All other reductions belong to the identical raw code or stack. They can copy a thunk or test its outer constructor, but cannot inspect its body. Fresh choices can be renamed to avoid the private `a` throughout the experiment.

Now take any test pair for `O`. A left observation occurs at some finite unfolding, transfers to the right at that **same** `n`, and hence occurs with the full right callback. The reverse implication follows by starting on the right. This proves the required relation, including agreement on the absence of an observation. The numerical bound is on unfoldings in a single finite experiment. The relation supplied to `h,h′` at every use is the full `K_S`.

## Why the argument covers an arbitrary closed T3 term

**Private invariant.** Run the source with `X` rigid in a context consisting of one variable `H : U(U(X→Obs)→Obs)` and zero or more variables `xᵢ : X` received on calls. In this open source program a value of type `Case A` is an atom allocated at `A`. A value of type `OSum` is `inj_a v`, where `v` has the allocation type of `a` in that same context. A successful match restores that typing. On substituting arbitrary raw values for the `xᵢ`, any occurrences of those values retain their opaque positions in the source. At the boundary a private case or tagged payload can occur inside an exported thunk. The operations available to the receiver give it access to the thunk by forcing it.

The typing facts follow separately in each run from inversion and preservation. Finite support and equivariance justify moving fresh atoms away from the receiver and the stack. They supply no behavioral relation on a payload. What makes the unary typing invariant sufficient is the following classification of the *entire* T3 interface. [Typing of seals and matches](../../Typing.v#L33) · [preservation and progress](../../Safety.v#L297)

1. **At `Obs`**, run the open program to its head. It halts with a Boolean, errors, runs forever internally, or reaches `H·q`. In the last case `q : U(X→Obs)` is syntactically a thunk. No variable in the context has that type.
2. **At `X→Obs`**, run the body of the exported thunk to its head. It errors, runs forever internally, or produces `λx.M`. An external head is impossible. Before its argument, `force H` has type `U(X→Obs)→Obs`. After its argument it has type `Obs`. Both differ from `X→Obs` at rigid `X`. If a lambda is exposed, continue at `M : Obs` with one more opaque `x : X`.

For these head claims, inspect a blocked evaluation spine. The only frames are term or type application. A value at a Boolean, product, case, or open-sum elimination has its required outer constructor by typing in this context. A blocked force can only have head `H`, and its type fixes its spine as above. No rule can inspect an `xᵢ`. These arguments also show that the internal reductions commute with *every* raw substitution for the opaque inputs. Erasing type applications preserves the exposed heads. A sequence consisting entirely of erased type-β contractions is finite because each removes a term-level type application and type substitution creates none. [Evaluation frames and head rules](../../OpSem.v#L14)

**Finite PL terms.** These two clauses read a single path of public calls from the open source. At an observation emit its Boolean halt or error. At an external head emit `H·(thunk B)`. For the body `B`, preserve whether forcing errors, diverges, or produces a lambda. In the lambda case emit `λx.M′` and continue reading at the next ground head. To obtain a finite PL term `Aₙ(H)`, allow at most `n` external heads along the path and at most `n` source steps in each head search. At a cutoff emit `Ω` at the current computation type. This definition requires no decision about divergence. In particular it preserves the distinction between `thunk ℧` and `thunk(λx. ℧)` whenever the respective heads have been exposed. That distinction matters for raw tests.

**Finite observation lemma.** For every raw thunk `h`, raw stack `s`, and designated outcome `b`,

```
s[f h] reaches b    iff    some n satisfies s[Aₙ(h)] reaches b.
```

Mark each exported thunk by its position on the path, retaining its actual private atoms and substitutions for earlier `xᵢ` in the source run. While raw code has control, substituting the marked thunk by its finite PL counterpart commutes with every reduction other than forcing that thunk. Copies keep the position of the original. Upon forcing, clause 2 gives the same head in both executions whenever the search was long enough. A lambda with no argument stays a lambda. With an argument, extend the source substitution by the *actual raw value* and use clause 1 for its body. Any extra frames stay in place. An erroneous destructor on a thunk sees the same outer constructor on either side. If the realizer carrier includes open syntax, substitutions avoid capture and a blocked free head yields no designated observation on either side. Allocation during an internal segment can be hidden because the segment exports just the indicated head or thunk. For a finite trace, choose all further fresh atoms away from the support of the other execution and keep the names visible to raw code in correspondence.

In a successful full run, only finitely many positions and finite head searches have been demanded. A single `n` exceeds their maximum depth and maximum search length. This works even if the receiver saves an earlier thunk and forces it again. Conversely, in a successful finite-prefix run no demanded computation was a cutoff. Expand each demanded head by its finite source reductions. This reconstructs the observation for the original term. The proof compares two executions with the **same** raw receiver and stack. It never assumes that an environment function accepts a partially related argument.

Finally, `H` is the only possible free term variable of the generated PL code. The construction emits no occurrence of an opaque input `xᵢ`. Induction on this code gives `O(Aₙ(h),Aₙ(h′))`. Leaves are identical halts, error, or divergence. At a lambda, the induction hypothesis for the body holds for every pair of inputs. At an external call, the arrow hypothesis applies to the resulting pair of thunks. The same induction at each endpoint supplies the thunk-domain premises. For a stable pair of stacks, transfer a finite observation at the witnessing `n` exactly as in the displayed example. This proves T3 for arbitrary closed source code and every allowed `S`. The open-head technique is familiar from work on typed normal forms. The classification and finite-observation argument here use the particular FPL interface and its nominal erasure. [Lassen and Levy, *Typed Normal Form Bisimulation*](https://pblevy.github.io/papers/LassenLevy2007tnfb-4.pdf)

## A's Boolean-order test

**Pass.** Take the Boolean PER on both sides and `S = {(tt,tt),(ff,tt),(ff,ff)}`. This relation has empty support and is saturated. Put `h = thunk(λg. g·tt)` and `h′ = thunk(λg. g·ff)`. Each is in its own endpoint domain by the diagonal Boolean argument. Given *any* full `K_S(g,g′)`, the three pairs in `S`, in order, give

```
g·tt   O   g′·tt   O   g·ff   O   g′·ff .
```

The middle edge uses symmetry of `O`. Transitivity gives precisely `O(h·g,h′·g′)` after β-reduction. Thus `H_S(h,h′)` holds at this non-difunctional relation. The induction for T3 accepts this pair without any extra condition on how the two function bodies use their arguments. [A-Counterexample.v, h_L2](A-Counterexample.v#L55)

## Scope of the verdict

A compositional interpretation of an *arbitrary* internal `OSum` argument would face a different obligation. Let `D` relate open sums and let `Iₐ,ₐ′(p,p′)` mean that their payloads are accepted at a corresponding pair of tags. For the allocation type of C's example the match rule would need

```
Iₐ,ₐ′(p,p′)  ⇒  ∀ o D o′. ∀ x S x′. O((p·o) x, (p′·o′) x′).
```

The injection rule must put appropriately related payloads back into `D` at those tags. Thus the per-atom specification would mention `D` negatively while helping to define `D`. Mere tag agreement admits, for example, two correctly shaped payloads returning opposite Booleans even on identical arguments. Equivariance cannot exclude that pair. [B's proposed clauses](B-nonstepindexed.md#31-why-worlds-must-be-syntactic) · [settled mixed-variance obstruction](../DECISIONS.md#2026-12-02--other-attempts-at-p-that-hit-the-same-wall)

At T3 the private typing invariant and the public heads above account for every observable use. They dispense with both a semantic relation stored at an atom and projections on `OSum`. At an interface where a polymorphic receiver can receive a private value directly at a type of its own quantifier and later return it to client code, the head classification used in this proof no longer applies. The abstraction theorem over **all** PL types remains undecided. This result was checked on paper only.
