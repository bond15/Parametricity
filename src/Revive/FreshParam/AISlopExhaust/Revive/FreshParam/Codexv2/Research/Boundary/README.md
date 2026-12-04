# Higher-order reasoning at the fresh boundary

Write (e) for export to the public interface and (r) for import to the ordinary interface. At each PL type, Rocq proves the following two equations for arbitrary well-typed **FPL** computations, with all free variables accounted for.

```text
r(e(m)) = m
e(r(p)) = W(p)
```

Both equations are derivations in the native equational calculus, whose soundness theorem uses the repository's FPL contextual equivalence. The second equation uses the original wrapper. [Split equations](Retraction.v) · [Soundness](Kernel.v)

## Which predicates transfer?

At an open computation sort `Γ ⊢ B`, write `p ≡ q` when `W(p)` and `W(q)` are FPL contextually equivalent. A public predicate is a predicate on public implementations such that `p ≡ q` implies `P(p) ↔ P(q)`. Rocq proves that `p ≡ q` holds precisely when every such predicate agrees on the two implementations. Thus the condition on predicates is determined by the observable equality of this interface. A typed FPL context can inspect a raw implementation and distinguish it from its own wrapper. Its observation fails the condition. [Open computations](ProgramPredicates.v) · [Separating context](InvariantExample.v)

For a positive type `A`, let `G(z,x)` say that returning the native import of `z` is contextually equivalent to returning `x`. A predicate `F` on public closed values corresponds to an extensional ordinary predicate along `G` if and only if `F` is constant on each equivalence class of imported values. This covers products as well as thunks. [Native value graph](GraphModel.v) · [Predicate characterization](PublicPredicates.v)

Function spaces now give the higher-order case. Each public predicate takes its public argument directly. Its formation requires that it preserve the interface's equality. Application, abstraction, equality, implication and universal quantification then preserve agreement with their ordinary interpretations. [Finite-type calculus](KeylessHOL.v)

## What is proved about proofs?

The finite-type calculus has ordinary natural deduction. A source ground equation can carry a PL proof of equality between two thunked programs. The public rule accepts contextual equivalence between their original wrapped translations. The proof translation preserves every logical rule and uses the established wrapped transfer theorem at a PL equation leaf. The public deduction rules have a separate soundness proof by induction. [Deduction](KeylessDeduction.v) · [Substitution inside arbitrary higher-order formulas](KeylessPaper.v)

This comparison covers finite higher-order logical sorts over fixed program interfaces. An internal interpretation of the prelim's polymorphic type binders and its `Adm` predicate in this semantics remains open. Ordinary program sorts here consist of all well-typed FPL programs at an ordinary interface.

## Connection to the represented assertion calculus

A separate theorem starts with **any well-formed PL derivation** and produces an actual `Native.sequent`. Its displayed formula introduces an ordinary argument and a public representative at each value or predicate universal. The graph relates the pair. The quantified body retains the ordinary coordinate. The construction recurses through implication and through both type binders. Equality, predicate application and admissibility are atomic for this guarded expansion. [Guarded derivation](GuardedProofs.v) · [Value quantification](ProductQuantification.v) · [Higher-order quantification](PointwiseQuantification.v)

Run the clean source build from the repository root.

```sh
bash src/Revive/FreshParam/Codexv2/Research/Boundary/check.sh
```

Adding `--kernel-check` also asks Rocq to replay the compiled developments and their dependencies.
