# ClaudeLiteral: decision log

## 2026-12-02 — goal fixed

Literal conservativity: if the PL logic derives M = N, then Γ ⊢FPL M ≅ N : B. There is no
translation and no wrapper. The two statements are equivalent for PL terms
(`codexClean/Bridge/OpenCharacterization.wrapped_iff_literal`), and the literal one is simpler.

## 2026-12-02 — plan v1 (PLAN.md): Pitts-style model with equality = FPL ≅

Every rule except identity extension (IEP) reduces to CIU and extensionality of FPL ≅. IEP
reduces to:

> **(P)** Reynolds' abstraction theorem for arbitrary FPL code at PL types, with respect to
> relations that are not step-indexed.

User decision: IEP / (P) is the essence of the problem and must be solved. Leaving it as a
hypothesis is not acceptable.

## 2026-12-02 — route R-a (bridge from ClaudeTT's step-indexed relation) fails at function arguments

ClaudeTT has a step-indexed Kripke ⊤⊤ relation R1 for all of FPL, with fundamental lemma,
adequacy and completeness. Lift a relation S (not step-indexed) to R1 by renaming along the
world bijection.

- Direction R1∞ ⇒ logic works covariantly.
- At `A → B`, it needs logic-related arguments to be R1-related **at every finite level j**.
  R1's arrow clause supplies arguments related only up to level j, while the logic only
  knows fully related arguments.
- This already fails at `∀X. U(X → Obs) → Obs`.
- At the identity environment the problem disappears, because R1∞ = ≅ there (adequacy +
  completeness through CIU). That trick needs the right-hand term to be ≅ to something
  self-related, which fails for a heterogeneous S.

## 2026-12-02 — other attempts at (P) that hit the same wall

- **Making R1 free of step indices:** type-world circularity. Each name stores 𝒱⟦A⟧ρ, which
  depends on worlds, and `Case A` exists for higher-order A.
- **A Knaster–Tarski pair (a, b) for the mixed-variance equation:** this gives a ⊇ b, but
  the λ and variable compatibility lemmas need a = b, i.e. minimal invariance. OSum has no
  definable projections.
- **Skeleton simulation** (f's code is shared by both sides; only environment data differs),
  by induction on run length: a black-box call into an environment function needs its
  arguments fully related. That is circular, with no decreasing measure.
- **Evaluation-based (applicative) relation:** same circularity, through higher-order
  callbacks between f and its environment.

## 2026-12-03 — replay route rejected

Proving literal directly from codexClean's replay model is possible: ground characterization
plus compositional interpretation of contexts plus `model_pair`, with no Bridge and no
wrapper. User rejected it: it just copies the original proof, and the replay model is ad hoc
and unmotivated.

**Criterion going forward:** the proof must be intuitive, easy to explain, and use or adapt
existing methods.

## 2026-12-03 — agent swarm on IEP / (P)

The brief is in the session workspace (swarm/BRIEF.md). Angles:

- **(A)** step-indexed relation ↔ logic without step indices (LSLR / Iris / ReLoC); settle
  whether R1's limit is extensional;
- **(B)** a ⊤⊤ relation without step indices (Pitts–Stark plus syntactic minimal
  invariance, as in Crary–Harper and Birkedal–Harper);
- **(C)** bisimulations (Sumii–Pierce environmental, Hur–Dreyer parametric);
- **(D)** denotational and nominal models, and how the literature gets from step-indexed
  relations to free theorems.

Findings are summarized below as they arrive.

## 2026-12-03 — swarm results (full reports in `swarm/`)

| angle | verdict | key finding |
|---|---|---|
| A, step-indexed bridge | **fails, with a counterexample** | Let S = ≤ on 𝔹. Then h = λg. g tt and h' = λg. g ff are related by the logic's extensional relation at U(U(X→Obs)→Obs), but by no step-indexed level ≥ 4. Witness g = λx. if x then halt true else Ω and g' = λy. if y then halt true else halt false. Any relation that looks only finitely far ahead fails this way, symmetric or not. The bridge does work when an argument's own function arguments are data (T1, T2). A Rocq model of the counterexample: `swarm/A/Counterexample.v`. |
| B, ⊤⊤ without step indices | **fails for full FPL** | Storing syntactic data in the worlds removes the type-world circularity, but leaves a mixed-variance recursive type through OSum. Minimal invariance needs projections on OSum. These are not definable in FPL. Instrumented versions break parametricity and are finer than FPL ≅. Works only when every ∀ is positive. |
| C, bisimulation | **fails for general (P); proves a callback-free case** | Environmental bisimulations, relation transition systems and normal-form bisimulations draw function arguments from "knowledge", not from the extensional relation, so bridging to the logic is (P) again. The loop: f's thunk is passed to an environment function, which calls it back. Test type T3 = ∀X. U(U(X→Obs)→Obs)→Obs, built with self-application through OSum and no fix. Proves P_cf for callback-free types: lockstep run, a combined store, the least relation for the environment's ∀. No counterexample to (P) was found; believed true. |
| D, literature and models | **no ready solution** | NJA, NDR, AJSW, TLT and Devriese et al. all stop at the fundamental lemma of a step-indexed relation, then pick step-free relations by hand for specific free theorems. None proves identity extension. No parametricity logic for sealing exists. Bohr: identity extension only for references at closed types. BST: extensional, but no operational adequacy and lockstep allocation. Recommended: uniform relations indexed by approximation depth, with approximate seals (BST-style); 2–4 weeks on paper and 4–6 months in Rocq; the risks are OSum minimal invariance and existence of the relation. |

**Consensus**

- IEP / (P) for FPL ≅ at PL types is **open**: it is not solved in the literature and not reachable by adapting an off-the-shelf method.
- Every route breaks at the same place: **callbacks at third order** (T3). An argument that is itself a function receives f's own thunks.
- Every route works for first- and second-order interfaces (T1, T2).

**Issues raised for any approach**

1. The logic's extensional relation at non-difunctional relations (such as ≤) relates functions that behave differently: (h, h') above. Any approximation-based relation rejects them.
2. Agent B: if the logic is interpreted over a single store, its third-order quantifiers range over "mixed" values that hold private names from both sides of a two-sided run. How to lift one-sided relations to two-sided worlds is unsettled there.
3. Agent D: the replay proof is morally an instance of approximate back-translation (Devriese–Patrignani–Piessens, Jacobs–Timany–Devriese): it emulates FPL contexts inside PL extended with effects. That is an existing method, and the current proof could be **reframed** in those terms instead of replaced.

## 2026-12-03 — correction: the replay proof is not an instance of approximate back-translation

It has the back-translation shape: emulate the FPL context on the PL side, then reason in a
parametric model of PL. But it differs on three points:

- **Target of the emulation:** realizers extended with control and choice, not PL contexts.
- **Faithfulness:** exact, up to an existentially quantified certified script, rather than
  step-approximate.
- **What is preserved:** equalities provable in the PL logic, not contextual equivalence.

The nearest known method is universal-embedding back-translation (New–Bowman–Ahmed, ICFP'16).
There the target is embedded into the source through a universal type. PL has none, and the
replay proof uses an oracle effect instead. That substitution looks new.

So presenting the replay proof as approximate back-translation would be relabelling, not
adapting an existing method. Agent D in fact recommended against this route.
