# Agent D: literature and models for (P) / identity extension

## 1. Verdict

**Partially.** The literature does not contain a ready-made proof of (P) or of identity
extension for a PL-like logic over a language with higher-order dynamic sealing.

- Every work that handles type generation or sealing at higher types does the same thing.
  This covers Neis–Dreyer–Rossberg, Ahmed–Jamner–Siek–Wadler, New–Jamner–Ahmed,
  Toro–Labrada–Tanter, and the type-world relation of Devriese–Patrignani–Piessens.
  - They state parametricity as the fundamental property of a **step-indexed** Kripke
    type-world logical relation.
  - They prove it sound for contextual approximation.
  - They get each free theorem by instantiating that relation with a hand-picked relation
    that does not depend on the step index, and concrete arguments.
  - None proves identity extension. None relates its relation to a step-free logic at a
    non-identity environment. So the gap ClaudeTT hit is open in the literature, not an
    oversight on our side.
- Step-free parametricity with identity extension exists in three settings, and none of
  them covers FPL:
  - pure languages: Pitts 2000; LAPL; Møgelberg–Simpson's parametric models of effects;
  - references of **closed** types: Bohr's thesis, which proves an identity extension lemma
    in FM-domains with no step indices;
  - denotationally, for general references, in Birkedal–Støvring–Thamsborg (BST). Its
    relations are full, extensional "complete uniform" relations over a universal domain,
    and the world circularity is solved with ultrametric spaces. But BST has no
    operational adequacy, needs allocation in lockstep, and has no identity extension
    w.r.t. contextual equivalence.

**Recommended route.** Use the standard cure for exactly this obstruction: replace
step-indexing by **approximation-indexing with genuine approximants**. In domain theory
these are uniform relations with projections π_n (Amadio, Abadi–Plotkin, BST). In an
operational setting they come from syntactic minimal invariance (Birkedal–Harper 1999,
Crary–Harper 2007).

For FPL the only source of recursive type structure is `OSum`, so the approximants only
need to cut **unsealing depth**, not evaluation steps. The design has four parts:

- a Pitts ⊤⊤ Kripke relation over worlds of case names, not step-indexed;
- `OSum` treated as a recursive type through "approximate seals" (BST's approximate
  locations `(l, n)`, recast operationally);
- equality is contextual equivalence;
- identity extension proved as in Pitts' Theorem 4.15.

Every ingredient is a cited, standard method. The combination is new, and it is real work:
several months in Rocq, and two lemmas carry the risk (§6). It is the only route I found
that is (a) explainable in a paragraph by citation and (b) attacks the actual cause of the
failure. The cause is that step-indexed relations have no approximants, so their limit is
neither extensional nor transitive.

Three side results that can go straight into the paper's framing:

- **The circularity comes only from `OSum`, because it erases the payload type.**
  Sumii–Pierce's logical relation for encryption uses typed ciphertexts `bits[τ]` and keys
  `key[τ]`. It is defined by plain induction on types, with no step indices.
- **The Devriese et al. counterexample cannot be derived in the PL logic.** This follows
  from the kernel-checked literal theorem together with the FPL sealing implementation of
  `Univ`. The reason is that DPP's proof that `Univ` is degenerate must evaluate `x'[Unit]`
  to a value and analyse that value twice. PL's Church-encoded F is effect-agnostic and
  never commits to "every F-computation is `ret V`, `℧` or `Ω`". In FPL that statement is
  false, because `x'[Unit]` allocates.
- **FPL is PL plus the Key monad.** `new` is `newKey`, `OSum` is `Box`, `rec_OSum` is
  `unlock`. van der Ploeg–Claessen–Buiras leave open whether the Key monad preserves any
  form of parametricity, and conjecture only a variant. The literal theorem answers a
  version of that question.

---

## 2. The approach

### 2.1 Part 1: what the closest works actually do

#### New, Jamner, Ahmed, *Graduality and Parametricity: Together Again for the First Time* (POPL'20)

- **What I could and could not read.** The fetchable PDFs are truncated before §6, where
  the logical relation is defined. Below I separate what I verified from what I recall.
- **Verified from the paper.**
  - The target CBPV_OSum is CBPV with an open sum `OSum`, case allocation, and pattern
    matching on cases. This is essentially FPL.
  - The paper states a Kripke parametricity principle in §2.3. For `M : ∀X.A → B` and any
    `R ∈ Rel[B1,B2]`: if `(w,V1,V2) ∈ V⟦A⟧ρ[X↦R]` then
    `(w, M[B1]V1, M[B2]V2) ∈ E⟦B⟧ρ[X↦R]`. Here w is a world giving store invariants.
  - The abstract says "the parametricity theorem follows as a direct corollary of a
    relational interpretation of the graduality property". Parametricity is the diagonal of
    the graduality relation (`M ⊑ M`).
  - Toro et al. (GSF, arXiv 1807.04596) describe NJA's relation for CBPV_OSum as "very
    close to the standard presentation used in static parametric languages".
- **Recalled, consistent with the verified parts.** I could not check these against §6.
  - The relation is step-indexed, with separate left- and right-counting variants (≺/≻).
  - A world holds two case stores and a set of triples `(σ1, σ2, R)` with R a step-indexed
    relation.
  - `inj_σ1 V1 ~ inj_σ2 V2` at `OSum` iff the triple is in the world and the payloads are
    related **later** (▷).
- **Identity extension.** None is stated. Soundness (relation ⇒ contextual approximation)
  is proved. Completeness is not.
- **Free theorems.** These come from the fundamental property at hand-picked relations, for
  example for `∀νX.X → X`. The dissertation has a section "Parametricity and Free Theorems"
  (§10.7), which I could not read. Nothing there is stated w.r.t. an arbitrary step-free
  relation given extensionally.
- **For us.** ClaudeTT's R1 is already NJA's relation, strengthened with completeness at
  the identity environment. NJA does not go further.

#### Neis, Dreyer, Rossberg, *Non-Parametric Parametricity* (ICFP'09 / JFP'11)

- **Their relation.**
  - It is a step-indexed Kripke relation with worlds `w = (σ1, σ2, η, ρ)`. η is a partial
    bijection on concrete type names. ρ maps semantic names to `(τ1, τ2, R)`.
  - The step goes down only at ∀ and ∃.
  - All non-parametricity is isolated in `T⟦Ω⟧w`, the relation on types as data.
- **Wrapping.** `W⁺` and `W⁻` are type-directed deep η-expansions that insert `new` at
  ∃-introductions and at ∀-instantiations respectively.
- **Wrapping Theorem 6.1** bridges a *parametric* relation `≼◦` with the G relation `≼`:
  - `⊢ e1 ≼◦ e2 : τ ⇒ ⊢ W⁺(e1) ≼ W⁺(e2)`;
  - `⊢ e1 ≼ e2 ⇒ ⊢ W⁻(e1) ≼◦ W⁻(e2)`.
- **The parametric relation is still step-indexed.** In `≼◦`, `T◦` lets ∀/∃ range over
  arbitrary relations, but these are the same step-indexed, world-indexed relations.
- **Polarized variant (§8).** `T⁺` is parametric, `T⁻` is not, and the polarity flips at
  function arguments and ∀.
- **Free theorems.** Their free theorem: `Wr⁻(g)` for `g : ∀α.α→α` either always diverges
  or returns its argument. The proof is the fundamental property, then the wrapping
  theorem, then adequacy.
- **Completeness and full abstraction.** The relation is explicitly incomplete. Full
  abstraction of the wrapping embedding of F^µ into G^µ is *conjectured*: "not aware of any
  suitable technique to prove it". Devriese et al. later refuted it.
- **For us.** The wrapping theorem is a translation between two step-indexed relations.
  It is not a bridge to a step-free logic. It is the template for the prelim's `W`, not a
  proof of (P).

#### Ahmed, Jamner, Siek, Wadler, *Theorems for Free for Free* (ICFP'17)

- The relation for λB is step-indexed Kripke. Worlds `W = (j, Σ1, Σ2, κ)` map generated
  type names to concrete types and relations.
- "The step-indexing is required to make the logical relation well defined in the case for
  the dynamic type."
- Theorem 4.1 is the fundamental property, which they call parametricity. Soundness w.r.t.
  contextual equivalence is proved.
- Two free theorems are derived by instantiation. There is no identity extension and no
  completeness.
- Same pattern as NDR.

#### Devriese, Patrignani, Piessens, *Parametricity versus the Universal Type* (POPL'18) and *Two Parametricities versus Three Universal Types* (TOPLAS'22)

- **The "two parametricities".**
  - (i) Reynolds' **lexically scoped** relation (RLR). Its environment ρ fixes the
    relation of each type variable in scope.
  - (ii) The **type-world** relation (TWLR). It is Kripke: worlds carry
    `type name ↦ (type, relation)`, and instantiation extends the world.
- **They do not prove a step-indexed TWLR related to System F parametricity.** Their
  type-world definitions are explicitly cyclic and "not actually well-defined". They point
  to step-indexing (AJSW) as the fix and choose not to use it.
- **Main content.**
  - A universal type `Univ = ∃Y.∀X.(X→Y)×(Y→X)` is degenerate under the RLR (Lemma 4.2),
    but not under a TWLR.
  - Hence `tu = λx:Univ. unpack … x''.2 (x''.1 unit)` and `tω = λx:Univ. ω` are System F
    equivalent but distinguished in any language with a universal type.
  - Three such languages: Sumii–Pierce's λσ, NDR's G, where `∀Z.Z` is universal, and
    gradual `★`.
  - This refutes Sumii–Pierce's full-abstraction conjecture and NDR's conjecture. It also
    flags polymorphic blame calculi.
- **For us, two lessons.**
  - (a) Any parametric model of FPL **must** be type-world style (a stored relation per
    name). `OSum` cannot live in a lexically scoped, purely parametric model.
  - (b) The PL logic must not derive RLR-only consequences. It does not: see §1 and §5.
    This is the consistency of the user's claim "only PL-provable equations transfer".

#### Jacobs, Timany, Devriese, *Fully Abstract from Static to Gradual* (POPL'21)

- They show that STLC_µ embeds into GTLC_µ fully abstractly, by **approximate
  back-translation** (Devriese et al., LMCS'17) with a step-indexed cross-language
  relation. The proof is mechanised.
- There is no polymorphism and no sealing.
- **Lesson.** It is the standard way to turn step-indexed facts into exact
  contextual-equivalence results: a distinguishing run is finite, so n-precision suffices.
- **For us.** It would need an approximate emulation of names and `OSum` (with abstract
  payloads) inside PL. That is essentially the rejected "simulate name generation" proof in
  another form. Not recommended.

#### Parametricity *logics* for dynamic sealing or type generation

I found none. The closest are all step-indexed internally (▷), and none has identity
extension:

- LADR (Dreyer–Neis–Rossberg–Birkedal POPL'10);
- LSLR (Dreyer–Ahmed–Birkedal LMCS'11);
- ReLoC/Iris-style relational logics;
- the topos-of-trees logic of Birkedal–Møgelberg–Schwinghammer–Støvring (LMCS'12, a model
  of F^{µ,ref}).

Sumii–Pierce's *Logical Relations for Encryption* (CSFW'01 / JCS'03) has no step indices,
for three reasons:

- it uses typed ciphertexts `bits[τ]` and keys `key[τ]`;
- the relation is by induction on types;
- secret keys map to **arbitrary** relations φ(k), and public keys are related only to
  themselves.

It has no recursion and is incomplete. It is the cleanest precedent for FPL's names; the
one thing it lacks is `OSum`.

#### Plotkin–Abadi-style logics with effects or names

- **Møgelberg–Simpson** (LICS'07 / LMCS'09).
  - Their calculus is polymorphic CBPV with ∀X and ∀X̲, `! B = ∀X̲.(B → X̲) → X̲`. It is the
    closest relative of the PL logic.
  - Identity extension is a lemma about the relational interpretation (Lemma 4.4).
  - "Every monad on C yields a parametric model" (Prop. 3.5).
  - Algebraic operations are exactly the parametric elements of `∀X̲.X̲ⁿ → X̲` (Thm 7.1).
  - They do not cover names or local state. More importantly, by DPP a universal type
    cannot be an object of such a parametric model. So FPL's `OSum` cannot be modelled as
    "a monad inside a parametric model" without type-worlds.
- **LAPL** (Birkedal–Møgelberg–Petersen LMCS'06; TCS'07). Domain-theoretic, with recursion
  and identity extension via parametric completion. Pure. The source of PL's `PAdm`.

### 2.2 Part 2: denotational, nominal and translation routes

#### Benton–Leperchey (TLCA'05)

- FM-cpo model with local parameters.
- Ground references only, so there is no circularity. Pitts–Stark is the same situation
  operationally.

#### Bohr–Birkedal (APLAS'06) and Bohr's thesis

- APLAS'06 covers recursive types and *general* references, in FM-domains. The relation is
  proved to exist without step indices, via Pitts–Shinwell minimal invariance. There is no
  polymorphism.
- Thesis paper 3 adds polymorphism, but **only references of closed types**. With that
  restriction they prove an **identity extension lemma**. The restriction is what lets
  parameters stay syntactic, so the relations in a world do not depend on ρ.
- They hope to lift the restriction "in the future". FPL needs `Case X` under `ΛX`, so the
  restriction is exactly what FPL violates.

#### BST, *Realizability Semantics of Parametric Polymorphism, General References, and Recursive Types* (FoSSaCS'09, MSCS'10)

- **Relations.** Types are world-indexed families of **complete uniform relations** on a
  universal predomain V: closed under the projections π_n and under limits of chains.
- **Function space.** The relational arrow is the standard extensional one, "for all
  `(a,a′) ∈ R`, `(f a, f a′) ∈ S`".
- **Worlds.** They solve `𝒲 = ℕ ⇀fin 𝒯` and `𝒯 = 𝒲 →mon CURel(V)` in complete
  ultrametric spaces (America–Rutten). The metric is `d(R,S) = 2^-max{n | π_n ∈ R→S ∧
  π_n ∈ S→R}`. Contractiveness comes from **approximate locations `(l, n)`**.
- **Why this matters for us.** The numbers n here measure *agreement on approximants*, not
  steps. The relations themselves are full sets, so the limit problem of R1 never arises.
- **Limitations stated in the paper.**
  - No operational semantics or adequacy proof in the article.
  - It "does not validate standard equivalences involving local state".
  - Allocation must be in lockstep.
- **Consequence for us.** Lockstep allocation kills the ⊇ half of identity extension: FPL's
  Drop rule `new σ. M ≅ M` is not validated. So BST *as is* fails our criterion. The fix is
  Pitts' ⊤⊤ closure under ≅.

#### Sterling–Gratzer–Birkedal, *Denotational Semantics of General Store and Polymorphism* (2022/23)

- Synthetic guarded domain theory. Relations are internally guarded, so this is
  step-indexing again.
- No identity extension w.r.t. contextual equivalence.
- Too heavy to formalise in Rocq by the deadline.

#### Levy, *Possible World Semantics for General Storage in CBV* (CSL'02)

- Solves exactly FPL's equation `OSum(w) = Σ_{σ∈w} ⟦A_σ⟧(w)` for higher-order cells, by
  bilimit in a functor category.
- Not relational. A good *explanation* that `Case`/`OSum` is "store of typed cells".

#### Translation route

- Weeks' universal type via local references turns FPL into PL plus general references:
  - `Case A` becomes a private cell of type `Ref(Maybe A)`;
  - `inj_σ v` becomes the thunk `σ := Some v`;
  - `rec_OSum` clears the cell, forces the thunk, and reads the cell.
- This *removes* nothing. It lands in System F plus general references, whose parametric
  models are all step-indexed, metric or guarded.
- FPL is also PL plus the Key monad, whose parametricity is open (§1).
- Neither route gives a ready-made model. Both are good framing.

#### Coinductive and trace methods

- **RTS** (Hur–Dreyer–Neis–Vafeiadis POPL'12). No step indices, so it composes
  transitively. But it explicitly does **not** validate η for functions and ∀. That rules
  out PL's η rules and identity extension. Its only free theorem is the trivial "a term of
  type `∀α.α` diverges".
- **Environmental bisimulations** (Sumii–Pierce POPL'04 for sealing, JACM'07 for
  ∀/∃/µ). Sound and complete. But they give no parametricity theorem for arbitrary terms:
  each equivalence needs a hand-built bisimulation.
- **Nominal trace or game semantics** (Jaber–Tzevelekos LICS'16; FoSSaCS'18). Polymorphic
  values are abstracted as names. FoSSaCS'18 *derives Reynolds relational parametricity
  (arbitrary relations) from a trace model*, for System F.
  - This is the most *intuitive story* for (P): f's trace is independent of A because X
    values are opaque symbols, and f's names are private.
  - But a sound trace model for FPL, with its composition theorem, is a large standalone
    project.

### 2.3 Why the recommended method is the natural one

The obstruction in the brief is that R1's limit R1∞ is not extensional at a non-identity
environment, because the arrow clause supplies arguments related only up to level j. The
same root cause also blocks a step-indexed interpretation of the logic, because step-indexed
PERs are not transitive. This was already found earlier; see the project notes.

The cause is that step-indexed relations have **no approximants**. A value related at
level j is not the image of a fully related value. Domain-theoretic uniform relations
(Amadio, Abadi–Plotkin PER models, Birkedal–Harper, BST) have exactly what is missing:
`(d,e) ∈ R ⇒ (π_n d, π_n e) ∈ R`, with R closed under limits. Levels are then just
agreement on approximants, the relations are full sets, and arrows are extensional.

Operationally, approximants come from *syntactic minimal invariance*. This requires
definable copy functions. Birkedal–Bizjak–Schwinghammer (LMCS'13) observe that step-indexing
is what people reach for when the unwindings are not definable. For FPL the copy at `OSum`
is not FPL-definable: it must read the payload type of σ from the store. That plausibly
explains why NDR, AJSW and NJA all step-index.

The remedy is to instrument the semantics with BST's approximate seals.

---

## 3. Precise construction (design sketch; marked where new)

### 3.1 FPL^≈: FPL with approximate seals (new, modelled on BST's approximate locations)

- **Values.** `inj^κ_σ V` with `κ ∈ ℕ ∪ {∞}`. FPL's `inj_σ V` is `inj^∞_σ V`.
- **Copy operators** `⌊·⌋^A_k` for closed A over Σ, defined by recursion on A:
  - at `𝔹` and `Case A`: identity;
  - at ×: componentwise;
  - at `U B̲`: `thunk M ↦ thunk ⌊M⌋^{B̲}_k`;
  - at `A→B̲`: `λx. ⌊M ⌊x⌋^A_k⌋^{B̲}_k`;
  - at `∀X.B̲`: `ΛX. ⌊M[X]⌋^{B̲}_k`, copied after instantiation; likewise `∀X̲`;
  - at `Obs`: identity;
  - at `OSum`, **lazily**: `inj^κ_σ V ↦ inj^{min(κ,k)}_σ V`.

  So copies are η-expansions everywhere except the fuel cap at `OSum`. At closed PL types
  instantiated at PL types, `⌊·⌋_k ≅ id`.
- **Unsealing.**
  - `rec_OSum (inj^∞_σ V), σ {x.M | N} → M[V/x]`;
  - fuel `k+1`: `→ M[⌊V⌋^{Σ(σ)}_k / x]`. This reads the store type, the one non-FPL
    feature;
  - fuel `0`: `→ Ω`;
  - name mismatch: `→ N`.
- **Equality.** `≅^≈` is CIU / contextual equivalence for FPL^≈ at every store. FPL
  contexts are FPL^≈ contexts, so `≅^≈ ⊆ ≅` on FPL terms trivially. That is all the
  literal theorem needs. Conservativity in the other direction is not required.

### 3.2 Relations (standard: Pitts ⊤⊤ plus BST uniformity)

A relation `R ∈ URel(A_L, A_R)` at a world is a set of pairs of FPL^≈ values typed over the
world's stores. It must be:

- Kripke-monotone;
- `≅^≈`-closed (⊤⊤-closed at computation types);
- equivariant for names not in the current stores;
- **uniform**: `(v,w) ∈ R ⇒ (⌊v⌋_k, ⌊w⌋_k) ∈ R`.

Completeness (if every approximant pair is related, so is the pair) then follows from
⊤⊤-closure and the unwinding Lemma L3.

### 3.3 Worlds (standard: NDR/NJA type-worlds, solved as in BST)

`W = (Σ_L, Σ_R, β, Φ)`:

- β is a partial bijection on names. Unpaired names are allowed, which is what validates
  Drop.
- `Φ(σ_L, σ_R)` is a world-indexed uniform relation between `Σ_L(σ_L)` and `Σ_R(σ_R)`.

The equation `𝒲 ≅ Names² ⇀ (𝒲 →mon URel)` is solved as in BST: the metric is agreement on
k-approximants. In Rocq, use the explicit stratification of ClaudeTT's `Worlds.v`, with
`World k` and `SRel k`. Re-read level k as "agreement on k-approximants" instead of "k
steps".

### 3.4 Value and computation relations (step-free)

`𝒱⟦A⟧ρ(W)` and `𝒞⟦B̲⟧ρ(W)` are defined for **all** FPL types:

- `𝔹`, ×, `U`: standard.
- `A → B̲` and `∀X.B̲`: Pitts' ⊤⊤ clauses. ∀X ranges over closed FPL^≈ types A_L, A_R and
  **all** uniform relations.
- `Case A`: `(σ_L,σ_R) ∈ β_W` and `Φ(σ_L,σ_R) = 𝒱⟦A⟧ρ` (as families on future worlds).
- `OSum`: `(inj^κ σ_L v, inj^κ′ σ_R w)` are related iff `(σ_L,σ_R) ∈ β_W` and, for every
  `k < min(κ,κ′)`, `(⌊v⌋_k, ⌊w⌋_k) ∈ Φ(σ_L,σ_R)(W)`. When `κ = κ′ = ∞`, this is
  equivalent by completeness to `(v,w) ∈ Φ(σ_L,σ_R)(W)`. The approximation is what makes
  the world equation contractive.
- **Computations.** ⊤⊤ closure. Tests are typed FPL^≈ stacks related at `W′ ⊒ W`.
  Observation means the same outcome (true, false, ℧, divergence) at W′'s stores. This
  observation does not depend on the world, which is what keeps world-forgetting harmless
  (§6, item 5).

### 3.5 Interpreting the PL logic

- Formulas are interpreted Kripke over stores, or over worlds with diagonal stores.
- `V =_A W` means `V ≅^≈_A W`.
- `Rel A A′` means uniform relations. `PAdm` means ⊤⊤-closed.
- `relV`/`relC` mean `𝒱`/`𝒞`. Relations are moved between the logic's single store and a
  world's store pair by renaming along β, as in ClaudeTT's lifting.

---

## 4. Proof of identity extension, and of (P), as named lemmas

1. **L1. ⊤⊤ algebra.** Standard: Pitts 2000 §4; Pitts–Stark 1998. Salvage: `TopTop.v`.
   Galois connection, closure, Kripke monotonicity.
2. **L2. Fix admissibility and unwinding for `fix`.** Standard: Pitts 2000. ⊤⊤-closed
   relations are admissible.
3. **L3. Seal unwinding, or minimal invariance for `OSum`.** New, in the style of
   Birkedal–Harper 1999.
   - Statement: for a closed FPL^≈ configuration P, `P ⇓ o ⟺ ∃k. P^{(k)} ⇓ o`, where
     `P^{(k)}` caps all fuels at k.
   - Corollaries: `⌊·⌋_k ⊑ id`, `⊔_k ⌊·⌋_k = id`, and idempotence
     `⌊⌊v⌋_k⌋_j = ⌊v⌋_{min(j,k)}` up to `≅^≈`.
   - Proof: a terminating run performs finitely many unseals. Use a simulation between a
     capped configuration and the original that tracks "fuel ≥ remaining unseal depth". Caps
     only add divergence, which gives the converse.
4. **L4. Existence of worlds and of 𝒱/𝒞.** New combination: BST's contractiveness
   argument, operationally.
   - `OSum` uses Φ only on approximants, so the world functor is contractive.
   - Mixed variance in → is handled because the relations are uniform; Pitts' existence and
     uniqueness argument for minimal invariance goes through with L3.
5. **L5. Kripke monotonicity, world extension for `new`, irrelevance.** Standard: NDR
   §4.3.1 (irrelevance, restriction); ClaudeTT `LogRel.v`. Unpaired allocations are
   allowed, so `new σ. M ~ M`.
6. **L6. Fundamental lemma.** Every FPL^≈ term is related to itself at every ρ.
   - Standard cases: Compat-style, as in ClaudeTT `Compat.v`.
   - New cases:
     - `new`: extend β and set Φ to `𝒱⟦A⟧ρ`;
     - `inj` and `rec_OSum`: unfold the `OSum` clause, using uniformity for finite fuel;
     - the copy operators: uniformity.
7. **L7. Identity extension, `𝒱⟦A⟧_id = ≅^≈_A`.** Standard proof: Pitts 2000,
   Theorem 4.15; ClaudeLiteral PLAN §4.
   - ⊆: L6 for test stacks plus adequacy at `Obs`.
   - ⊇: L6 for the term plus `≅^≈`-closure. This needs CIU for FPL^≈ (salvage: `CIU.v`).
8. **L8. Match lemma.** The syntactic `relV`/`relC` of `PLLogic.v` coincide with `𝒱`/`𝒞`
   at PL types, under the lifting of logic relations along β. Standard: Pitts'
   extensionality.
   - Because `𝒱` is extensional and has **no levels at PL types**, the induction goes
     through in both directions at negative positions. This is exactly where R1 failed.
9. **(P)** is L6 followed by L8. **Identity extension in the logic** (`D_IdExtV/C`) is L7
   followed by L8.

---

## 5. T1 and T2

- **T1 = `∀X. X → X → Obs`.**
  - L6 at the identity environment, then unfold ∀ with `X ↦ (A_L, A_R, S)`.
  - For `(a,a′), (b,b′) ∈ S`, `f[A_L] a b` and `f[A_R] a′ b′` give the same observation.
  - Internally f may run `new_X σ` and seal or unseal a and b. The `new` case of L6 stores
    `Φ(σ_L,σ_R) = S`, so unsealing returns S-related payloads. No step bookkeeping. R1
    already handled this.
- **T2 = `∀X. U(X → Obs) → Obs`.**
  - L6 gives: for every uniform S and every `(k,k′) ∈ 𝒱⟦U(X→Obs)⟧[X↦S]`, `f[A_L] k` and
    `f[A_R] k′` give the same observation.
  - By L8, `(k,k′) ∈ 𝒱⟦U(X→Obs)⟧` is literally the logic's hypothesis "S-related arguments
    give equal observations". There is no level j at which the arguments are only partly
    related.
- **T2′ = `∀X. (∀Y. Y → X) → X`.** This is the real test.
  - f may call `h[OSum](inj_σ x)` with its private σ.
  - In L6 this is ∀-elimination at Y ↦ `(OSum, OSum, 𝒱⟦OSum⟧ρ)`. That relation is uniform
    and `≅^≈`-closed, so it is a legitimate instance of h's hypothesis.
  - If the logic's `Rel` is store-indexed instead of world-indexed, take its image that
    forgets the world:
    `S′(Σ_L,Σ_R) = {(o,o′) | ∃W′ ⊒ W_now with those stores. (o,o′) ∈ 𝒱⟦OSum⟧(W′)}`.
    This is sound because f's continuation is related at every `W′ ⊒ W_now` (Kripke) and
    observations do not depend on the world.
  - Fuel matters only inside 𝒱⟦OSum⟧, never at the PL interface.
- **Sanity check against DPP.** The FPL `Univ` package
  `ΛX. new_X σ. ret(inj_σ, rec_OSum · σ)` is related to itself by L6. The PL logic cannot
  combine the X↦Id and X↦∅ analyses of one evaluation of `x′[Unit]` into a proof that `tu`
  diverges. The model therefore does not validate `tu = tω`, as it must not.

---

## 6. Where it could break (check these first, in this order)

1. **L3 for FPL^≈.**
   - Copies at `∀X`/`∀X̲` are applied after instantiation.
   - Lazy `OSum` copying re-enters at unseal through `Σ(σ)`.
   - Is capping monotone with respect to new names allocated *during* the run? Names are
     created with `new`; fuel attaches to `inj`, so it should be.
   - Prototype L3 on a toy first: untyped-ish λ with `new`/`OSum`, no polymorphism.
2. **Uniformity of the external relations.** The logic quantifies only over uniform
   relations; that is the model's choice and is legitimate. But under `X ↦ (A_L, A_R, S)`,
   copies at the *closed* type A_L cap fuel inside S-related values. So S must be closed
   under approximants. That is part of the definition, so it holds, but check that
   `eqEnv`'s `≅^≈` is uniform. It is if `⌊·⌋_k` is a term former respecting `≅^≈`.
3. **Asymmetric fuel in the `OSum` clause**, `inj^κ` against `inj^κ′` with κ ≠ κ′. BST
   handle `(l,n)` against `(l,m)` with care. Copy their treatment.
4. **Existence (L4) with mixed variance and Kripke quantification together.** Pitts'
   operational minimal-invariance argument has, as far as I know, not been done with a
   recursive world space. This is the most "new" lemma, and an expert should review it.
5. **Lifting logic relations along β and world irrelevance at PL types.** ClaudeTT found
   the covariant direction fine. With an extensional 𝒱 the contravariant direction should
   be symmetric. Check equivariance (support = current names) carefully.
6. **Fallback if L3/L4 resist.** The same design works denotationally, as BST plus ⊤⊤
   closure plus an adequacy proof. That is worse for Rocq and for "easy to explain".

---

## 7. Soundness of the remaining PL rules in this model

- **β, η, ξ, Cong.** Equality is `≅^≈`, a congruence containing reduction. η and ξ hold by
  CIU extensionality. Copy operators are η-expansions, so η is untouched. This is unlike
  RTS.
- **D_Subst, symmetry, transitivity.** `≅^≈` is an equivalence. Every 𝒱/𝒞 and every
  uniform relation is `≅^≈`-closed, so all formulas respect Leibniz substitution. This is
  the decisive difference from step-indexed interpretations, where `=` at level n is not
  transitive.
- **D_CompRel, D_AdmEq, D_FixInd.** Computation relations are ⊤⊤-closed, hence pointed
  (`℧` and `Ω`) and admissible by L2. Equality at computation type is ⊤⊤-closed
  (Pitts 2000). `PAdm` is interpreted as ⊤⊤-closed.
- **Fix, ErrApp.** Operational facts that hold in `≅^≈`.
- **D_IdExtV/C.** L7 + L8.

---

## 8. Estimated Rocq effort and salvage from ClaudeTT

- **Paper-level design of L3/L4, with a toy check:** 2–4 weeks.
- **Rocq:**

  | piece | estimate |
  |---|---|
  | FPL^≈ syntax and semantics, typing of copies | ~2 weeks |
  | L3 | 3–5 weeks |
  | worlds and L4 | 4–6 weeks |
  | LR and L6 | 4–6 weeks |
  | CIU and L7 | 2–3 weeks |
  | L8 and logic soundness | 2–3 weeks |
  | **total** | **4–6 months** |

  This does **not** fit before ICFP (Feb 25) as a full mechanisation. It could be a paper
  proof, with the existing kernel-checked result as backup.
- **Salvage from ClaudeTT:**

  | ClaudeTT part | how it carries over |
  |---|---|
  | `TopTop.v` (⊤⊤ algebra) | mostly as is |
  | `Typed.v` | as is |
  | `CIU.v` | extend with fuel and copy constructs |
  | `Worlds.v` stratification | re-read k as approximation depth |
  | `Compat.v` | case structure reusable; step-count arithmetic must go |
  | `LogRel.v` | clause shapes reusable; the `j < k` argument quantification at → disappears |
  | `Soundness.v` adequacy/completeness | proof skeleton reusable |
  | step-indexed parts of `LogRel.v` (`agreeU`, "later" in `OSum`) | replaced by the approximant clause |

---

## 9. References

- New, Jamner, Ahmed. Graduality and Parametricity: Together Again for the First Time.
  POPL 2020. https://www.ccs.neu.edu/home/amal/papers/gradparam.pdf ; TR
  https://www.khoury.northeastern.edu/home/amal/papers/gradparam-tr.pdf ; New's
  dissertation, ch. 10: https://maxsnew.com/docs/dissertation.pdf
- Neis, Dreyer, Rossberg. Non-Parametric Parametricity. ICFP'09; JFP 21(4–5) 2011.
  https://people.mpi-sws.org/~dreyer/papers/npp/jfp.pdf ;
  https://people.mpi-sws.org/~rossberg/papers/Neis,%20Dreyer,%20Rossberg%20-%20Non-Parametric%20Parametricity.pdf
- Ahmed, Jamner, Siek, Wadler. Theorems for Free for Free. ICFP 2017.
  http://www.ccs.neu.edu/home/amal/papers/thmfreefree.pdf
- Matthews, Ahmed. Parametric Polymorphism through Run-Time Sealing. ESOP 2008.
  https://www.ccs.neu.edu/home/amal/papers/paramseal-tr.pdf
- Devriese, Patrignani, Piessens. Parametricity versus the Universal Type. POPL 2018;
  Two Parametricities versus Three Universal Types. TOPLAS 2022.
  https://squera.github.io/pdf/poly-seal-no-j.pdf
- Toro, Labrada, Tanter. Gradual Parametricity, Revisited. POPL 2019.
  https://arxiv.org/abs/1807.04596
- Jacobs, Timany, Devriese. Fully Abstract from Static to Gradual. POPL 2021.
  https://tildeweb.au.dk/au571806/publications/files/2021_POPL_gradual_full_abs.pdf ;
  Devriese et al. Approximate back-translation. LMCS 2017. https://arxiv.org/abs/1703.09988
- Sumii, Pierce. Logical Relations for Encryption. CSFW'01 / JCS 2003.
  https://www.kb.ecei.tohoku.ac.jp/~sumii/pub/infohide2.pdf ; A Bisimulation for Type
  Abstraction and Recursion. JACM 2007. https://www.kb.ecei.tohoku.ac.jp/~sumii/pub/infohide5.pdf
- Hur, Dreyer, Neis, Vafeiadis. The Marriage of Bisimulations and Kripke Logical Relations.
  POPL 2012. https://people.mpi-sws.org/~viktor/papers/popl2012-rts.pdf
- Birkedal, Støvring, Thamsborg. Realizability Semantics of Parametric Polymorphism,
  General References, and Recursive Types. FoSSaCS'09 / MSCS 2010.
  https://en.itu.dk/-/media/EN/Research/About-ITU-Research/Technical-Reports/2010/ITU-TR-2010-124-pdf.pdf
- Bohr, Birkedal. Relational Reasoning for Recursive Types and References. APLAS 2006;
  Bohr's PhD thesis (paper 3: parametricity with references of closed types, identity
  extension). https://cs.au.dk/~birke/phd-students/NinaBohr-thesis.pdf
- Benton, Leperchey. Relational Reasoning in a Nominal Semantics for Storage. TLCA 2005.
  https://doi.org/10.1007/11417170_8
- Birkedal, Harper. Relational Interpretations of Recursive Types in an Operational
  Setting. I&C 155, 1999. Crary, Harper. Syntactic Logical Relations for Polymorphic and
  Recursive Types. ENTCS 172, 2007. https://doi.org/10.1016/j.entcs.2007.02.010
- Pitts. Parametric Polymorphism and Operational Equivalence. MSCS 2000.
  https://www.cl.cam.ac.uk/~amp12/papers/parpoe/parpoe.pdf ; Step-Indexed Biorthogonality:
  a Tutorial Example. 2010. https://www.cl.cam.ac.uk/users/ap/papers/steibt/steibt.pdf
- Birkedal, Bizjak, Schwinghammer. Step-Indexed Relational Reasoning for Countable
  Nondeterminism. LMCS 2013, on when syntactic minimal invariance is unavailable.
  https://ar5iv.arxiv.org/html/1310.2031
- Dreyer, Ahmed, Birkedal. Logical Step-Indexed Logical Relations. LMCS 2011.
  https://arxiv.org/pdf/1103.0510
- Birkedal, Møgelberg, Petersen. Linear Abadi & Plotkin Logic. LMCS 2006.
  https://www.arxiv.org/pdf/cs/0611004
- Møgelberg, Simpson. Relational Parametricity for Computational Effects. LMCS 2009.
  https://arxiv.org/pdf/0906.5488
- Sterling, Gratzer, Birkedal. Denotational Semantics of General Store and Polymorphism.
  https://arxiv.org/abs/2210.02169
- Jaber, Tzevelekos. Trace Semantics for Polymorphic References. LICS 2016.
  https://arxiv.org/abs/1602.08406 ; A Trace Semantics for System F Parametric
  Polymorphism. FoSSaCS 2018. https://link.springer.com/chapter/10.1007/978-3-319-89366-2_2
- van der Ploeg, Claessen, Buiras. The Key Monad: Type-Safe Unconstrained Dynamic Typing.
  Haskell 2016. https://people.kth.se/~buiras/publications/KeyMonadHaskell2016.pdf
- Levy. Possible World Semantics for General Storage in Call-By-Value. CSL 2002.
