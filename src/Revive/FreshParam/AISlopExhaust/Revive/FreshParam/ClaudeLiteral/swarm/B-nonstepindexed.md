# Agent B: a non-step-indexed logical relation for all of FPL via syntactic minimal invariance

## 1. Verdict

**Fails for full FPL. A partial result holds for a restricted class of PL types, but it misses T2b and does not meet the "intuitive, established methods" criterion.**

The type-world circularity can be removed by making worlds syntactic: each name pair stores a *relational type*, meaning an FPL type whose free variables are bound to fixed "base" relations. After that, two recursions are left:

- (i) OSum unfolds into the stored payload types. This is a mixed-variance recursive type.
- (ii) ∀ must now quantify over syntactic relational types, which is impredicative.

Both are of the kind syntactic minimal invariance is designed for (Pitts 1996; Birkedal–Harper 1999; Crary–Harper 2007). Existence and uniqueness can even be set up by an approximation index plus a limit, as in Pitts 1996.

The method breaks at **(b), the projections π_n**. The approximations of the identity that cut OSum (and ∀) recursion have three problems:

1. **They are not FPL-definable.** Cutting the depth of `inj_σ V` needs the runtime type of σ and must work for names allocated *later*, by code the projection has never seen.
2. **Any instrumented version is non-parametric.** It reads runtime types, so (P) is *false* for instrumented terms (§6.1). To stay sound it must treat externally related positions as opaque. That requires type markers placed at instantiation time, and markers are invisible to the FPL run.
3. **The minimal-invariance argument still needs every *environment* value to be related on approximants.** "Environment" here means arguments of f supplied by the logic, e.g. `g : ∀Y. Y → F X` in T2b. The logic only constrains environment values on FPL values. The fact needed, "g is parametric with respect to a relation between an approximant and a real value", is itself an instance of (P) in the extended language. So the argument is circular.

This is exactly the step-indexed obstruction in another form. Where ClaudeTT's R1 needs environment functions to be related on *level-j* arguments, this construction needs them related on *approximant* arguments. Crary–Harper avoid this only because their π_n are terms of the language.

**Positive residue.** If every ∀ in B occurs positively (no polymorphic environment functions), the construction goes through. This covers **T1 and T2 (`∀X. U(X → Obs) → Obs`)**, but **not T2b (`∀X. (∀Y. Y → X) → X`)**. Even for that fragment it needs four non-standard devices:

- an instrumented semantics;
- opaque type markers;
- a ∀-depth index;
- an OSum bottom value.

So it is not the intuitive, literature-backed proof the user asked for.

## 2. The approach and why it is the natural candidate

The template is Pitts' operational parametricity (PPOE 2000) with these ingredients:

- ⊤⊤/observational closure at Obs, plus fix handled by unwinding;
- Kripke worlds with name bijections (Pitts–Stark 1998);
- recursive types handled without step indices by **syntactic minimal invariance** (Birkedal–Harper 1999; Crary–Harper 2007; the domain-theoretic original is Pitts 1996).

The idea: OSum behaves like a recursive sum `μα. Σ_{σ allocated} C_σ[α]` whose summands grow as names are allocated. If the relation at OSum could be characterised as the unique fixed point of a mixed-variance operator, the relation would be:

- **exact**, with no levels, and **extensional**: related functions map *fully* related arguments to fully related results.

This is precisely what ClaudeTT's step-indexed R1 lacks for the bridge at T2. (P) would then be the fundamental lemma.

The closest precedent is Bohr–Birkedal, APLAS 2006: recursive types plus *general references*, no polymorphism. There worlds can store syntactic types, and the parameterised relation is shown to exist via minimal-invariance-style arguments.

As I understand it, the polymorphic extension (impredicative ∀ + general references + μ, Birkedal–Støvring–Thamsborg TLDI 2009 / MSCS 2010) needed *ultrametric spaces*, i.e. step-indexing in categorical form, to solve the type-world circularity. FPL's `Case A` at higher-order A is the analogue of `ref A` at higher type. The analysis below explains concretely why minimal invariance alone does not reach the polymorphic case for FPL.

## 3. Precise construction, as far as it goes

### 3.1 Why worlds must be syntactic

NDR- or ClaudeTT-style worlds store, per name pair, a semantic relation `World → P(Val²)`. That is a size circularity (`World ≅ Fin(Name² ⇀ (World → P(Val²)))`), not a recursive-type equation inside a fixed lattice.

Minimal invariance solves `R = Φ(R⁻, R⁺)` *within* a fixed complete lattice of relations over a fixed index set of worlds. It cannot build the index set. Therefore:

**Worlds.** A world is `w = (Σ_L, Σ_R, β, τ)` where:

- `Σ_L`, `Σ_R` are (annotated, see §3.3) stores;
- `β` is a partial bijection between left and right names;
- `τ` assigns to each `(l, r) ∈ β` a **relational type**: an FPL type `D` whose free variables are base relation *constants* `S ∈ 𝔅`;
- consistency holds: `Σ_L(l) = D[⌈S_L⌉]` and `Σ_R(r) = D[⌈S_R⌉]` (markers ⌈·⌉ are explained in §3.3).

**Base class 𝔅.** 𝔅 is a fixed set of relations indexed only by the *skeleton* `(Σ_L, Σ_R, β)`. They must not depend on τ, so no circularity arises. For (P), the base relations come from the logic: a one-sided, store-indexed relation S is lifted to `S^♯(w) := {(x, x') | (ι_L x, ι_R x') ∈ S(Σ ⊎ L_w ⊎ R_w)}`. This is the merged store, with left-private and right-private names kept apart.

**Case and OSum.**

- `(σ_l, σ_r) ∈ 𝓥⟦Case D⟧(w)` iff `(l, r) ∈ β` and `τ(l, r) = D`. Relational types are compared syntactically, with base relations as constants.
- `(inj_l U, inj_r U') ∈ 𝓥⟦OSum⟧(w)` iff `(l, r) ∈ β` and `(U, U') ∈ 𝓥⟦τ(l, r)⟧(w)`. Also `(⊥, ⊥)` belongs here; see §3.3.

**Computation types.** Everything is negative because there is no F, so no ⊤⊤ is needed beyond Obs:

- `Obs`: same observation from the stores of w.
- `A → B`: Kripke over `w' ⊒ w` with related arguments.
- `∀X.B`: see dilemma (D1).
- `X̲`: base relations, which are pointed and admissible (the logic's ∀X̲ guard).

### 3.2 Dilemma (D1): what ∀ ranges over

**Option (a): ∀ ranges over semantic relations** (Girard/Reynolds candidates). Then `new_Y σ` with `Y ↦ R` must store R in the world, and the circularity returns.

**Option (b): ∀ ranges over the pre-given 𝔅 only.** Then the type-application compatibility `M[A]` fails whenever `𝓥⟦A⟧` depends on stored data (A contains OSum or Case), because `𝓥⟦A⟧ ∉ 𝔅`.

**Option (c): ∀ ranges over relational types** `(D, ρ)` with ρ into 𝔅. The class is closed under instantiation, and new at an abstract type stores `(D, ρ)` syntactically. But `𝓥⟦∀Y.B⟧ = ⋂_D 𝓥⟦B[D/Y]⟧` is impredicative and not well-founded. The definition needs an approximation index that also decreases at ∀-elimination:

- `R_n` is defined by well-founded recursion on (n, type).
- n decreases at OSum unsealing (payload at `R_{n-1}(τ(l, r))`) and at ∀ (`R_n(∀Y.B) = ⋂_{(D,ρ')} R_{n-1}(B[D/Y])`).
- Other constructors recurse on smaller types at the same n.
- Base positions are `S^♯`, with no level.
- Then `R := {(v, v') | ∀n. (π_n v, π_n v') ∈ R_n}`.

This is Pitts' 1996 existence-by-approximants pattern, so (c) is the only coherent choice. It needs projections π_n that cut both OSum depth and ∀-instantiation depth.

### 3.3 The projections (answer to question (b))

**No FPL term can be π_n.** A closed FPL term can only unseal names it syntactically holds. For a name it does not hold, its behaviour on `inj_σ V` is independent of V: by renaming invariance it can only pass the value along or diverge uniformly. So it cannot cut the depth of payloads sealed with names allocated after it was formed.

This matters even relative to a fixed world w. One can define a world-relative FPL projection `π^w_n` that unseals with the finitely many names of w. But the wrapper on a thunk keeps running at future worlds. There, either:

- it is the identity on new names, and the relational action needs `a ⊆ b` at those names (the goal itself); or
- it is Ω on them, and `⊔_n π^w_n ≠ id`, so unwinding fails.

**The instrumented language FPL⁺** adds:

- type markers ⌈A⌉, typed as A and erased by the FPL semantics;
- a value `⊥_OSum` whose every unseal diverges;
- `Prj_n^B M` with type-directed rules:
  - `(Prj^{A→B} M) V ↦ Prj^B (M (π^A V))`;
  - `(Prj^{∀Y.B} M)[E] ↦ Prj_{n-1}^{B[E/Y]}(M[E])`, and to Ω when n = 0;
  - `Prj^Obs M ↦ M`.
- value-level π:
  - `π^{OSum}_n (inj_σ V) = inj_σ (π_{n-1}^{Σ^ann(σ)} V)`, with `π_0 = ⊥`;
  - `π^{UB}(thunk M) = thunk(Prj^B M)`;
  - π is the identity at ⌈·⌉ and at 𝔹 and Case.

Here `Σ^ann(σ)` is the annotated store type: π reads runtime types.

**Lemma U (unwinding; new, easy).** For FPL⁺ programs P[v], `P[v] ⇓ r ⟺ ∃n. P[π_n v] ⇓ r`.

- (⇐) Erasure is a forward simulation, since π only adds administrative steps or divergence.
- (⇒) A run of length m performs at most m nested unseals and m instantiations, so with n > m no cut fires (backward simulation).
- This is the analogue of Pitts' fix unwinding.

**Lemma A (relational action; new, standard shape).** If `(v, v') ∈ R_k(D)(w)` then:

- (upward) `(π_n v, π_n v') ∈ R_m(D)(w)` for m ≥ n;
- (downward) `(π_n v, π_n v') ∈ R_n(D)(w)` for n ≤ k.

Proof: induction on (n, type), using `π_m ∘ π_n ≈ π_{min(m,n)}` (a simulation) and closure of `R_n` under CIU at computation types. Two points matter:

- At ∀, `π_n N [E] = π_{n-1}(N[E])`, so the ∀-case is a shift in n, as in the OSum case.
- At base positions π is the identity, so any base relation is preserved. **This requires the markers.** Without them, π projects inside `A_L` (§6.1).

**Lemma E (the limit satisfies the exact clauses; new, following Pitts 1996).**

- `R(A → B) = {(N, N') | ∀(V, V') ∈ R(A). (NV, N'V') ∈ R(B)}`.
  - (⊆) uses `(π_{m+1} N)(π_m V) = π_m(N(π_m V))`, then `R_m`-relatedness for all m, then admissibility at Obs (Lemma U) in the inner index.
  - (⊇) uses Lemma A: a pair related at `R_n` has *fully* related projections. This is the step that step-indexing lacks.
- `R(∀Y.B) = ⋂_D R(B[D/Y])` by swapping ∀n with ∀D.
- `R(OSum)` is the inj-sum over β with payloads in `R(τ(l, r))`.

**Lemma F (fundamental lemma for FPL terms).** Pitts-style, by induction on typing, for substitutions R-related on FPL⁺ values:

- `new_C σ. M`: extend w with `(|Σ_L|, |Σ_R|) ↦ (C, ρ)`, consistent with the annotations because the instantiated annotation is literally `C[⌈ρ_L⌉]`.
- `inj`: by the OSum clause.
- `rec_OSum`: β is a bijection, so the left matches iff the right matches. On a match the stored type is C, so the payloads are in `R(C)`. `(⊥, ⊥)` diverges on both sides.
- `fix`: `R(B)` at computation types is pointed and closed under fix-approximant limits (unwinding at Obs).
- `M[A]`: instantiate with the relational type `(A[ρ], ρ_base)`.

Within FPL⁺ with marked instantiation, I believe Lemmas U, A, E and F hold. All of the trouble is in getting from this relation to the logic.

## 4. Proof of (P): where it goes through and where it fails

**Target.** `relC B[X ↦ S] (f[A_L]) (f[A_R])` in the logic, with the logic modelled one-sidedly: `=` is FPL ≅/CIU, and relations are store-indexed and ≅-closed. Identity extension is then Pitts-style:

- (⇒) is extensionality of ≅ at → and ∀ (CIU; ClaudeTT already proves adequacy + completeness at the identity environment);
- (⇐) is exactly (P), plus Leibniz.

**Chain.**

1. Lemma F gives `(f[⌈A_L⌉], f[⌈A_R⌉]) ∈ R(B)[X ↦ S^♯](w_Σ)`.
2. **Bridge, logic ⇒ R, for each argument the logic supplies.** For an environment value e of type A, we need `(e, e') ∈ R(A)`. By Lemma E (⊇), this requires e to be extensional on **all R-related arguments, which include FPL⁺ approximants** wherever A has a transparent (non-base) position.
3. Bridge, R ⇒ logic, at Obs: same observation. Markers are erased because FPL ignores them.

**Where step 2 is harmless.** In a PL type, the only transparent positions are those of type variables bound by an *inner* ∀ and instantiated by f. PL type structure contains no OSum, and the outer X is base. With no negative inner ∀, π is the identity on every argument position the environment sees, so no approximant ever reaches an environment value, and the bridge needs only FPL arguments.

**Where step 2 fails.** At a negative inner ∀ (T2b and every higher-rank PL type), f may call `g[E] y` with E chosen internally and higher-order, e.g. a closure over f's private names. The wrapper hands g `π_n y`, which is not an FPL value. Lemma E (⊇) needs `g[E](π_n y) ~ g'[E](π_n y')` *exactly, for every n*. The logic gives nothing about non-FPL arguments.

Semantically the needed fact is true: g treats y at an abstract type and cannot probe it. But it is a parametricity statement about g with respect to the relation `{(π_n y, y)}`, which mixes FPL⁺ and FPL values. That is (P) for g in the extended language, i.e. what we are trying to prove. This is circular.

**Named lemma list**

| Lemma | Status |
|---|---|
| U: unwinding | New, easy (simulation) |
| A: relational action / upward–downward | New in this setting; standard shape (Pitts 1996, Birkedal–Harper 1999) |
| E: exact clauses for the limit | New; adapts Pitts 1996 |
| F: fundamental lemma | Standard shape (Pitts 2000; Pitts–Stark 1998), new cases for new/inj/rec_OSum |
| Bridge for negative-∀-free PL types | New, via merged stores |
| Bridge at negative inner ∀ | **Fails** (circular) |

## 5. T1 and T2

**T1 = `∀X. X → X → Obs`.** The arguments x, y sit at base X, so π is the identity on them and they are only ever FPL values. f's internals (new at X, at `U(X→Obs)`, at OSum, nested sealing, fix) are covered by Lemma F. Lemma F at `w_Σ` gives `f[⌈A_L⌉] x y ≈ f[⌈A_R⌉] x' y'`; erasing the markers gives (P). **Works, given §3.**

**T2 = `∀X. U(X → Obs) → Obs`.**

- Bridge for k: R requires `k x ≈ k' x'` for all two-sided futures w' and `(x, x') ∈ S^♯(w')`.
- Merging stores gives `(ι_L x, ι_R x') ∈ S(merged(w'))`, and merged(w') extends Σ'.
- Logic-relatedness of k at that store gives the claim. k only mentions names of Σ', so the embedding does not change its behaviour.
- The argument positions of k are base, so no approximants occur.

**Works.** (By parametricity, f cannot actually call k with anything.)

**T2b = `∀X. U(∀Y. Y → F X) → F X`** (the brief's `∀X. (∀Y. Y → X) → X`, with F X Church-encoded). **Fails at the bridge for g**, as described in §4. A concrete trigger: `f = ΛX. λg. new_OSum σ. g[U(OSum → Obs)] (thunk(λo. rec_OSum σ o {…}))`.

## 6. Where it breaks, and what would need checking

### 6.1 Instrumented projections are non-parametric (why markers are forced)

Take

```
f = ΛX. λx. λk. new_X σ. prj_1 (inj_σ x) as _ in force k x  :  ∀X. X → U(X → Obs) → Obs
```

with S the full relation between OSum and 𝔹, `x = inj_τ (inj_τ' true)`, `x' = true`, and `k = k' = thunk(λ_. halt true)`. The left run diverges (depth cut) while the right run halts, so **(P) is false for FPL⁺**.

With `X := ⌈OSum⌉` the payload is not projected and both runs halt. So:

- a logic modelled over FPL⁺ is unsound for D_IdExt;
- R's ∀ must use marked instantiation;
- marked and unmarked instantiation differ in FPL⁺.

### 6.2 Instrumented equivalence is strictly finer than FPL ≅

Take

```
M = λk. new_OSum σ. new_𝔹 τ. force k (inj_σ (inj_τ true))
N = λk. new_𝔹 σ. force k (inj_σ true)
```

M ≅ N in FPL, but `k = thunk(λo. prj_1 o as _ in halt true)` separates them.

Consequently `R(id) ≠ ≅_FPL`: completeness fails. Completeness is not needed if R is only a tool for (P). But it shows the approximants carry information FPL cannot see, and that is the root of §4's circularity.

### 6.3 Answers to the four questions

- **(a) Can the circularity become a mixed-variance recursive-type problem?** Yes, but only for the OSum part, and only if ∀ ranges over syntactic relational types. That makes ∀ impredicative too.
  - Knaster–Tarski on `(R⁻, R⁺)` gives existence with `R⁺ ⊆ R⁻`. The fundamental lemma needs `R⁻ = R⁺`: the variable case needs ⊆ and the λ case ⊇. So it needs approximants.
- **(b) What plays the role of π_n?** Nothing FPL-definable. A budgeted machine with a *global* unseal budget is just step-indexing on unseals, with the same bridge obstruction. Per-value projections need the instrumentation of §3.3.
- **(c) Do the compatibility lemmas go through?** Yes inside FPL⁺: new, inj, rec_OSum, and fix by unwinding.
- **(d) T1, T2, T2b?** T1 and T2 yes; T2b no.

### 6.4 Approximation (one-sided) variant also fails

Projecting only the left side and using contextual *approximation* relations does absorb approximants passed to g: `g[E](π y) ⊑ g[E] y ~ g'[E] y'`. But it breaks the bridge at second-order argument types. From `k ≼_S k'`, one cannot build an *equivalence*-related pair sandwiching it to feed a logic-related `h : U(U(X → Obs) → Obs)`, because there is no transport along an arbitrary S.

### 6.5 An independent bridge concern (not specific to step-indexing)

The merged-store lift handles pure-left and pure-right values. In the R ⇒ logic direction at third-order types, the one-sided logic quantifies over "mixed" values in the merged store: left closures applied to values containing right-private names. These have no two-sided representative, because a phantom copy would break β's bijectivity, which rec_OSum compatibility needs.

I did not resolve this. Other angles using a one-sided logic model with two-sided relations should check it first.

## 7. Soundness of the remaining PL rules

This is independent of my angle, given the one-sided model (`=` is FPL ≅/CIU, relations store-indexed and ≅-closed):

- **D_Subst / transitivity:** trivial, since equality is ≅ and every relation in the class is ≅-closed by definition. There is no PER-transitivity problem; that problem is specific to step-indexed models.
- **β, η, ξ, Cong:** by CIU.
- **D_AdmEq, D_FixInd, D_CompRel:** Pitts' unwinding at Obs; `relC B ρ` is admissible when ρ's computation relations are pointed and admissible.

If one instead used R itself as the model (to avoid §4's leak), two things change:

- Leibniz still holds by the ⊤⊤ argument (Pitts 2000);
- but **comprehension fails**: formula-definable relations mention `=_D` for D containing OSum, which depends on stored data, so they cannot be in the pre-given 𝔅 that worlds store. Storing formulas instead would require projections acting on formula positions, which do not exist.

This is the third horn of the trilemma:

> **syntactic worlds / comprehension-closed relations / approximant-closed environments: you can have at most two.**

## 8. Formalization effort and salvage

**Effort for the partial result (negative-∀-free PL types).** Roughly 8–10k lines of Rocq and several months; **not recommended**.

| Component | Estimated lines |
|---|---|
| FPL⁺ syntax extension (markers, ⊥, Prj) and its typing | ~1.5k |
| Erasure simulation and unwinding (Lemma U) | ~1k |
| Relational types, worlds, `R_n` (well-founded recursion on (n, type)) | ~2k |
| Lemmas A and E | ~2k |
| Fundamental lemma | ~2k |
| Bridge | ~1k |

It would prove (P) only where simpler arguments probably also work.

**Salvageable from ClaudeTT:**

- the world skeleton (two stores plus a partial bijection), `Worlds.v`;
- the compatibility-lemma structure in `Compat.v`;
- `CIU.v` and adequacy/completeness at the identity environment, needed for the one-sided model's identity extension (⇒).

The stratified stored relation would be replaced by relational types.

**Recommendation.** A non-step-indexed treatment of impredicative polymorphism plus higher-order generative sealing is more plausibly reached by **coinductive "flat knowledge" methods**: Sumii–Pierce's bisimulations for dynamic sealing and for type abstraction (which encodes type abstraction *as* dynamic sealing, i.e. essentially FPL), or Hur–Dreyer–Neis–Vafeiadis relation transition systems. These avoid both the type-world circularity and minimal invariance. Whether they yield (P) for arbitrary logic relations S would need checking.

## 9. References

- A. M. Pitts, *Parametric Polymorphism and Operational Equivalence*, MSCS 10(3), 2000. https://www.cl.cam.ac.uk/~amp12/papers/parpoe/parpoe.pdf
- A. M. Pitts, I. Stark, *Operational Reasoning for Functions with Local State*, HOOTS 1998. https://homepages.inf.ed.ac.uk/stark/operfl.pdf
- K. Crary, R. Harper, *Syntactic Logical Relations for Polymorphic and Recursive Types*, ENTCS 172, 2007. https://doi.org/10.1016/j.entcs.2007.02.010
- L. Birkedal, R. Harper, *Constructing Interpretations of Recursive Types in an Operational Setting*, Inf. & Comp. 155, 1999. https://doi.org/10.1006/inco.1999.2828
- A. M. Pitts, *Relational Properties of Domains*, Inf. & Comp. 127, 1996. https://doi.org/10.1006/inco.1996.0052
- N. Bohr, L. Birkedal, *Relational Reasoning for Recursive Types and References*, APLAS 2006. https://doi.org/10.1007/11924661_5
- L. Birkedal, K. Støvring, J. Thamsborg, *Relational Parametricity for References and Recursive Types*, TLDI 2009. https://doi.org/10.1145/1481861.1481873 ; *Realisability semantics of parametric polymorphism, general references and recursive types*, MSCS 2010. https://www.cambridge.org/core/journals/mathematical-structures-in-computer-science/article/realisability-semantics-of-parametric-polymorphism-general-references-and-recursive-types/D6563FC5FBCB3A32A4A5A8EE972FACB7
- J. Thamsborg, PhD thesis (type-world circularity via metric spaces), ITU 2010. https://en.itu.dk/-/media/EN/Research/PhD-Programme/PhD-defences/2010/PhDThesisJakobThamsborgpdf.pdf
- A. Ahmed, *Step-Indexed Syntactic Logical Relations for Recursive and Quantified Types*, ESOP 2006. https://link.springer.com/doi/10.1007/11693024_6
- E. Sumii, B. C. Pierce, *A Bisimulation for Dynamic Sealing*, TCS 375, 2007. https://www.kb.ecei.tohoku.ac.jp/~sumii/pub/infohide4.pdf ; *A Bisimulation for Type Abstraction and Recursion*, JACM 54(5), 2007. https://www.kb.ecei.tohoku.ac.jp/~sumii/pub/infohide5.pdf
- C.-K. Hur, D. Dreyer, G. Neis, V. Vafeiadis, *The Marriage of Bisimulations and Kripke Logical Relations*, POPL 2012. https://doi.org/10.1145/2103656.2103666
