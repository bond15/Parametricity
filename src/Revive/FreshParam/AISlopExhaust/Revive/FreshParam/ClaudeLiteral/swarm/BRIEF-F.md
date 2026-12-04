# Brief F: a richer realizer model for literal conservativity

Read first: `ClaudeLiteral/PLAN.md`, `ClaudeLiteral/DECISIONS.md` (the swarm table and
issues 1–3), `swarm/B-nonstepindexed.md`, `swarm/C-bisimulation.md`, and the PL realizer
model (`FreshParam/Realizers.v`, `Model.v`, `TT.v`, `LogicModel.v`, `Soundness.v`,
`Adequacy.v`). Do not retry routes DECISIONS.md rules out.

The user's criterion: the proof must be intuitive, explainable, and adapt existing methods.

## Goal

`literal`: if the PL logic derives Γ ⊢ M = N : B̲, then Γ ⊢FPL M ≅ N : B̲.

## The approach

PL's model is built over untyped realizers, and it does not care what the realizer
language contains: PERs are only needed at PL types. So the realizer language can be
extended freely, as long as it **stays a model of PL**.

Aim: make the realizer language as rich as is useful, so that translating an FPL context
into a realizer is **as direct as possible**, ideally close to erasure, without breaking
the fact that PL is sound and adequate in the model.

The proof then has the shape:

1. PL soundness in the extended model: derivable M = N ⇒ |M| and |N| related.
2. Translated FPL contexts respect the model's relations at the interfaces they use.
3. Adequacy: the two plugged programs have the same outcome.

## Possible extensions (a menu, not a requirement)

Pick any subset, or something not listed. For each one you consider, say what it makes
simpler in translating FPL contexts, and what it puts at risk for the model.

- **Case names and a store**, with native `new`. Allocation translates directly.
- **Native `inj` and `rec_OSum`.** OSum translates directly.
- **A ground type of keys or naturals with equality.** Cases compare by equality.
- **Types as data** (a name's type recorded in the store, inspectable by realizers).
  May make projections on OSum definable (see below).
- **Mutable references, exceptions, choice, control** — only if they simplify something.
- **Anything that lets the translation of FPL be a homomorphism**, construct by construct.

## What must be preserved

- **PL is still a model:** soundness of all 46 rules, identity extension, admissibility,
  and adequacy for PL. PL terms never use the new constructs; check that their presence in
  the realizer language does not break the model's closure conditions (⊤⊤, admissibility)
  or identity extension.
- **Translated contexts respect the model.** This is the real obligation. Note that only
  the **identity environment** is needed for FPL code: PL soundness already relates M and N
  at any environment, including ones that send type variables to PERs of FPL types. So FPL
  code never needs to be parametric for arbitrary relations — this is weaker than (P).
  At the identity environment, a name's relation is fixed by its type.

## Known difficulties to keep in view (not blockers to assume)

- **OSum is recursive with mixed variance** (a case can have type U(OSum → F OSum)).
  Swarm B: minimal invariance needs projections on OSum, which FPL cannot define. A richer
  realizer language might define them (e.g. dispatching on stored types). Swarm B also
  warned that instrumented projections make the model finer than FPL ≅; argue whether that
  matters here (only model-related ⇒ FPL ≅ is needed).
- **State.** With a store, two related runs may allocate different names. Computation
  relations may need to be store-relative, up to renaming names (nominal / Pitts–Stark).
  Check identity extension and the (h, h′) example at S = ≤ (DECISIONS issue 1).
- **Third-order callbacks.** Test the design at T1, T2, then T3 =
  ∀X. U(U(X→Obs)→Obs)→Obs with self-application through OSum and no fix, at the identity
  environment. Every earlier route broke at T3; say precisely what happens here.

If one extension makes a difficulty disappear and another makes it worse, prefer the
simpler overall story and say why.

## Process

1. Paper design: the chosen extensions, the translation of FPL contexts, the PERs, and the
   argument for "still a model of PL". Report trade-offs and anything that looks like a
   dead end, with the reason.
2. The T1/T2/T3 test at the identity environment.
3. Stop for the user's approval before any Rocq. Rocq goes in a new directory
   `ClaudeLiteral/Realizers2/`, salvaging from `FreshParam/` as needed.

## Deliverable

`ClaudeLiteral/swarm/F-realizers.md`: the design, the trade-offs considered, the T3
argument, and an honest verdict. Add a dated entry to DECISIONS.md.
