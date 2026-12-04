# Soundness of the FPL proof rules

**The repaired logic also proves a false closed equation.** After replacing the printed ground clause with equality, value identity extension at two higher-order types still yields `halt true = halt false` with empty contexts. A reader captures a Boolean key and a generator supplies a fresh key to a callback. [Closed derivation, proof walkthrough and reproduction commands](Repaired/README.md)

The prelim's printed FPL logic has a closed assertion that is false under the ordinary program observations. The counterexample uses the common PL/FPL fragment. It needs neither fresh names nor the archived rules for admissibility and recursion.

## The counterexample

The Identity Extension Principle of §4 applies to every value type, including $U\,\mathrm{Obs}$. The same section's figure *Relational Interpretation of Types* defines

$$
\mathcal C[\mathrm{Obs}](m,n)
= \exists b,c:\mathrm{Bool}.\;
    m=\mathrm{halt}\,b \land n=\mathrm{halt}\,c \land b=c .
$$

Let $\Omega=\mathrm{fix}_{\mathrm{Obs}}(\mathrm{thunk}(\lambda x.\mathrm{force}\,x))$. Reflexivity gives $\mathrm{thunk}\,\Omega=\mathrm{thunk}\,\Omega$. The right-to-left implication of identity extension gives $\mathcal C[\mathrm{Obs}](\mathrm{force}(\mathrm{thunk}\,\Omega),\mathrm{force}(\mathrm{thunk}\,\Omega))$. Thus the logic asserts that this computation equals a Boolean halt. In ordinary FPL it alternates between the fixed point and its unfolding. The empty context distinguishes it from every Boolean halt. The same argument works with error alone in the repository language. [Proof and operational refutation](PrintedObs.v) · [Prelim source, §4](</home/ericbond/dev/umich/research/Fresh-Parametricity/notes/Fresh Parametricity/fresh-param.tex:1113>)

Boolean induction gives the explicit closed disjunction $\Omega=\mathrm{halt}\,\mathrm{true}\ \lor\ \Omega=\mathrm{halt}\,\mathrm{false}$, writing $\Omega$ for its forced thunk by $\beta$. The empty FPL context falsifies each disjunct. This formulation only uses the ordinary meaning of disjunction and needs no semantic witness-extraction property for existential propositions. [Closed derivation and both operational refutations](PrintedObs.v)

There is also a counterexample ending in a specific *equation*. Let $H$ say that $\Omega$ is unequal to every Boolean halt. The empty context validates $H$. Existential elimination using the assertion above gives a contradiction under $H$, hence the closed theorem

$$H\Longrightarrow\mathrm{halt}\,\mathrm{true}=\mathrm{halt}\,\mathrm{false}.$$

The programs in the conclusion give different observations. This refutes soundness of arbitrary sequents, including sequents ending in program equality. Whether this ground clause alone yields an inequivalent *pair* as a closed equation with no logical assumptions is a stronger question. Two Boolean algebras individually validate ground totality and jointly distinguish all four operational outcomes. Extending them to models of all FPL rules would require a separate proof. [Conditional equation](PrintedObs.v) · [Ground algebras and all closing contexts](Model/TwoObservations.v)

On native closed program carriers the impossibility theorem permits arbitrary interpretations of equality on thunks, computations, and Booleans. It uses only reflexivity on typed thunks and the soundness direction “if a computation equals $\mathrm{halt}\,b$, it halts with $b$.” These two properties and the printed identity-extension instance at $U\,\mathrm{Obs}$ are jointly contradictory. [Impossibility theorem](SoundnessObstruction.v)

**How the printed rule is checked.** The current Rocq code already uses a different relation at $\mathrm{Obs}$. The proof therefore supplies the paper's single expanded instance at $U\,\mathrm{Obs}$ as an explicit object-language hypothesis, then specializes it using ordinary typed proof rules. In the paper that instance is an axiom. The driver repeats the same proof using the FPL deduction judgment in a restricted archive with the extra fixpoint and admissibility rules removed. The cyclic program uses the operational unfolding of a fixed point. [Current PL ground clause](../PLLogic.v) · [Native proof check](Names/check_payload.py)

The current PL model falsifies this printed instance at every well-formed semantic assignment. Its existing soundness theorem therefore proves that the current PL calculus cannot derive the instance. The previously proved wrapped transfer theorem starts from this current PL calculus. [Model refutation and nonderivability](Paper/SourceRejects.v)

## A checked repair at the observation type

Write $p\Downarrow o$ for execution with finite answer $o$, where $o$ is a Boolean halt or error. For any two closed, well-typed native programs at $\mathrm{Obs}$,

$$
p\simeq_{\rm ctx}q
\quad\Longleftrightarrow\quad
\forall o.\;(p\Downarrow o\iff q\Downarrow o).
$$

The forward implication uses the empty context. The reverse implication uses the native Iris fundamental theorem and soundness to obtain agreement in every FPL context, including contexts using allocation. If both programs diverge, each has no finite answer. A formulation inside the assertion language replaces each $p\Downarrow o$ with $p=_{\rm Obs}o$. Equality to each answer has exactly the indicated operational meaning. This ground interpretation uses no scripts and needs no decision procedure for termination. [Ground identity extension, answer equations, and proof](GroundRepair.v)

## Beyond the ground case

* At $\forall X.\,U(X\to\mathrm{Obs})\to\mathrm{Obs}$ the expanded higher-order relational formula with the repaired ground case characterizes native contextual equivalence. The theorem also covers products of Boolean fields and callbacks that require an $X$. [Statement and proof](Model/README.md)
* The strict computation-relation formation rules displayed in the prelim admit an interpretation closed under tests by typed evaluation stacks. In that interpretation the unwrapped Church-encoded allocator respects every such formed answer relation. The test comparing one invocation with two does not belong to this class. [Strict relations and the allocator](Paper/README.md)
* A case relation must track the relation on its payload. Reusing a Boolean key at the total payload relation would permit a client to equate opposite Boolean answers. For the open-sum miss rule, two free key variables can alias under a closing substitution. [Object derivations and native tests](Names/README.md)

A full rule-soundness proof for a corrected FPL would have to interpret the higher-order assertions and their substitutions, give the primitive relations at $\mathrm{Case}$ and $\mathrm{OSum}$ their intended world-dependent meanings, and validate identity extension at arbitrary types and open sequents. The ground repair and the families above establish particular instances. This investigation changes no rules in the existing PL or FPL developments.

## Reproduction

From the repository root, run

~~~sh
JOBS=4 python3 -B src/Revive/FreshParam/CodexSound/check.py
~~~

The driver rebuilds the local source dependency closure in a temporary tree and runs the independent Rocq kernel checker. It then checks the native FPL proof instance and the case-payload theorems against a restricted version of the steps 1–7 archive. See the [archive driver](Names/check_payload.py) for the archive and Autosubst paths.

On 2026-11-23 the final run rebuilt nine modules from 71 local Rocq sources and passed the separate four-target archive check. Both kernel reports listed no axioms and no unsafe fixpoints. The research run started at 16:24 Toronto time and finished at 16:49, before the first scheduled half-hour check-in.
