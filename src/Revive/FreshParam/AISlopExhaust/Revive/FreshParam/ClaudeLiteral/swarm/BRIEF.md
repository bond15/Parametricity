# Swarm brief: identity extension for PL logic when equality is FPL contextual equivalence

You are one agent in a small swarm. Each agent explores one angle. Write your findings to
the report file named in your task. Be precise and honest: a clean "this route fails
because ⟨concrete reason⟩" is as valuable as a success.

## The user's criteria

The goal is not just *a* proof. It must be **intuitive, easy to explain, and use or adapt
existing methods from the literature**. An ad hoc construction that happens to work is not
acceptable. (Example: the existing machine-checked proof simulates FPL's name generation by
replaying scripts of nondeterministic choices inside an untyped realizer model. It is
correct, but it was rejected as ad hoc and unmotivated. Do not propose it.)

## The languages (Rocq sources are in /mnt/user-data/uploads/Parametricity/src/Revive/FreshParam)

**FPL** (`Syntax.v`, `Typing.v`, `OpSem.v`) is a call-by-push-value calculus.

- Value types: `X`, `𝔹`, `A × A`, `U B̲`, `Case A`, `OSum`.
- Computation types: `X̲`, `Obs`, `A → B̲`, `∀X. B̲`, `∀X̲. B̲`. There is no F type: returners
  are Church-encoded.
- Computations: `force V`, `λx.M`, `M V`, `ΛX.M`, `M[A]`, `ΛX̲.M`, `M[B̲]`, `rec_𝔹`, `rec_×`,
  `halt V` (only at Obs), `℧` (error), `fix x.M`, and:
  - `new_A σ. M` allocates a fresh case name of type `Case A`;
  - `rec_OSum V, σ {x.M | N}` unseals.
- Values include names `σ_n : Case A` and `inj_σ V : OSum`. `OSum` is an extensible sum
  (a dynamic type): a value of any type A can be sealed with a case `σ : Case A`, and
  unsealing with the same case gives it back.
- Operational semantics: configurations ⟨Σ ∣ M⟩. The store Σ is a list of types, one per
  allocated name. Evaluation contexts are only application frames (`[·]V`, `[·][A]`,
  `[·][B̲]`).
- Observations: `halt true`, `halt false`, `℧`, or divergence.
- **Contextual equivalence** `Γ ⊢FPL M ≅ N : B̲` (`CtxEquiv.v`): every typed closing context
  C into Obs gives the same outcome.

**PL** is the fragment without `Case`, `OSum`, `new`, `inj` and `rec_OSum`, i.e. polymorphic
CBPV with error and general recursion. FPL's non-parametricity comes **only** from case
names: there is no typecase. A term can compare names, and seal and unseal with names it
holds.

## The PL logic (`PLLogic.v`, 46 rules)

A Plotkin–Abadi-style higher-order logic over PL terms:

- equality `V =_A W` and `M =_B̲ N`;
- `⇒` and `∀` over values, logical terms, value types, computation types, and relations
  `Rel A A'` = `A → A' → Prop`;
- a primitive `PAdm B B' R` (admissible).

The syntactic relational interpretation `relV A ρ` / `relC B̲ ρ` is defined by recursion on
the type:

- at `A → B̲`: `∀v w. relV A v w ⇒ relC B̲ (f v) (g w)`. **No ⊤⊤ closure.**
- at `∀X. B̲`: `∀Y Z (R : Rel Y Z). relC B̲[X↦(Y,Z,R)] (f[Y]) (g[Z])`.

Key rules:

- **D_IdExtV / D_IdExtC (identity extension):** `relV A eqEnv V W ⟺ V =_A W`, for PL-typed V, W.
- **D_Subst:** Leibniz substitution of equals.
- β, η, ξ (congruence under binders), Fix, ErrApp.
- **D_AdmEq, D_FixInd, D_CompRel:** relations at computation types are pointed and admissible.

## The goal

```
literal_conservativity: Γ ⨾ [] ⨾ [] ⊩ M =_B̲ N   (M, N PL terms, Γ, B̲ PL types)
                         ⟹  Γ ⊢FPL M ≅ N : B̲
```

The PL logic proves M = N, so FPL contexts cannot distinguish M and N. The intended route is
a model of the logic in which **equality means FPL contextual equivalence** (or CIU
equivalence at every name store). Then:

- β, η, ξ, Cong and D_Subst are easy, given CIU and extensionality of ≅;
- the hard rule is **identity extension**, which reduces to:

**(P) Reynolds' abstraction theorem for FPL at PL types.** Take any closed FPL value f at a
PL type ∀X.B̲, and any relation S (not step-indexed, ≅-closed, monotone under store
extension, invariant under name renaming) between closed FPL types A_L and A_R. Then
`f[A_L]` and `f[A_R]` are related by the relational interpretation of B̲ with X ↦ S. f may
allocate names, seal, and unseal internally, at **any** types (including higher-order ones
such as `Case (U(X → Obs))`).

Test types:

- **T1** = `∀X. X → X → Obs` (no function arguments);
- **T2** = `∀X. U(X → Obs) → Obs`, or `∀X. (∀Y. Y → X) → X` (a function argument: the real
  test).

## What exists and what failed so far

- **ClaudeTT** (`/mnt/user-data/uploads/.../ClaudeTT/{Worlds,TopTop,LogRel,SemSubst,Compat,CIU,Soundness}.v`):
  a step-indexed Kripke ⊤⊤ binary logical relation R1 for **all** of FPL, in the style of
  Ahmed / Neis–Dreyer–Rossberg type-worlds.
  - Worlds are two stores, a partial bijection between left and right names, and a
    stratified stored relation per name pair. OSum payloads are related "later".
  - Proved: the fundamental lemma; and adequacy + completeness, i.e. ≅ coincides with
    "related at every level in both directions" **at the identity environment**.
  - ∀X in R1 ranges over all monotone step-indexed relations (URels).
- **The obstruction to using R1 for (P).** Lift a relation S that is not step-indexed to
  R1's environment by renaming along the world's bijection.
  - Direction R1∞ ⇒ logic (R1∞ = related at every level) is fine at covariant positions.
  - At a function type, it needs the converse for the *arguments*: logic-related ⇒ R1-related
    **at each finite level j**. R1's function clause hands over arguments related only up to
    level j, while the logic only knows about fully related arguments.
  - So the limit R1∞ is not known to be extensional at a non-identity environment. The
    bridge breaks at T2 already.
- **Making R1 itself free of step indices** hits the "type-world" circularity: the world
  stores, per name, the relation 𝒱⟦A⟧ρ, which depends on worlds. FPL has `Case A` at
  higher-order A, so the circularity is genuine (Pitts–Stark's ν-calculus avoids it because
  its names have ground type).
- **Ideas that fail** at the same point:
  - a "skeleton" simulation (f's internals are syntactically equal on both sides; only the
    environment's data differs), by induction on run length: a black-box call to an
    environment function needs its arguments fully related, and no measure decreases;
  - a ⊤⊤ closure without step indices, with tests being all FPL stacks: (P) for the test
    stacks themselves is needed.

## Other material

- The prelim (motivation, related work): `/mnt/user-data/uploads/Fresh-Parametricity/notes/Fresh Parametricity/fresh-param.tex`.
- Related work cited there:
  - Neis–Dreyer–Rossberg, *Non-Parametric Parametricity* (ICFP'09, JFP'11);
  - New–Jamner–Ahmed, *Graduality and Parametricity: Together Again for the First Time*
    (POPL'20), whose target CBPV_OSum is essentially FPL;
  - Ahmed–Jamner–Siek–Wadler, *Theorems for Free for Free* (ICFP'17);
  - Devriese–Patrignani–Piessens, *Parametricity versus the Universal Type* (POPL'18) and
    *Two Parametricities versus Three Universal Types* (TOPLAS'22);
  - Toro–Labrada–Tanter.
- The ClaudeLiteral plan: `/home/claude/claudeliteral/PLAN.md`.
- Rocq 9.3 is installed at `/opt/rocq/bin`, with Stdlib at `/opt/src/stdlib/theories`.
  - Build tree with the base files: `/home/claude/lit` (`-Q src/Revive Revive -Q /opt/src/stdlib/theories Stdlib`).
  - Small Rocq experiments are welcome but not required. Put them under `/home/claude/swarm/<yourname>/`.
- Web search is available. Cite papers with URLs.

## Report format (markdown, written to your report file)

1. **Verdict (first lines):** promising / partially / fails, with a one-paragraph reason.
2. **The approach:** which existing method, and why it is the natural one here.
3. **Precise construction:** definitions of the relation, worlds, observation, environment.
4. **Proof of (P)** (or of identity extension directly) as a sequence of named lemmas, each
   with a proof sketch. Mark each lemma as standard (cite) or new.
5. **T1 and T2** worked through.
6. **Where it could break,** honestly, and what would need checking first.
7. **Soundness of the remaining PL rules in this model,** especially D_Subst / transitivity
   and D_CompRel / admissibility.
8. **Estimated formalization effort in Rocq,** and what could be salvaged from ClaudeTT.
9. **References,** with URLs.

Do not write anything outside `/home/claude/swarm/`. Do not modify the user's files.
