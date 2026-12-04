# Agent A: identity extension / (P) from a step-indexed Kripke logical relation

## 1. Verdict

**Fails.** The R1-limit bridge is not a gap that more work would fill: it is false. A small counterexample in pure PL shows this, with no names or FPL features.

- **The counterexample.** Take X ↦ S with S = "≤" on 𝔹 (ff ≤ tt), which the logic can define as λx y. (x = tt ⇒ y = tt). Then there is a pair (h, h′) at type `A2 = U(U(X → Obs) → Obs)` that is related in the extensional relation L used by the logic. But it is **not** R1-related at any level j ≥ 4.
- **Why that kills the route.** R1's function clause at `A2 → Obs` can never be applied to (h, h′). So "R1∞ ⇒ logic" cannot be proved, by type induction or by any other argument that uses R1∞ only as a black box, at
  `T3 = ∀X. U(U(X → Obs) → Obs) → Obs`.
- **It is not about how we count.** The same holds for a symmetric (two-directional) step-indexed relation. It also holds for any step count, for example counting only unseal steps. A finite-horizon relation cannot see the infinitary "zigzag" consistency that the extensional relation forces on arguments.
  - The LSLR paper states the converse is "not necessarily true" (Dreyer–Ahmed–Birkedal, §1). The counterexample here shows it really is false at non-identity relations.
- **Option 3 fails too** (interpreting the logic itself step-indexed, LSLR style):
  - Leibniz (D_Subst) forces equality to be transitive at every level.
  - Together with β and adequacy, that rules out a step-indexed equality.
  - With a level-constant equality (≅), step-indexed relation variables only make (P) harder.
- **What the route does give.** The bridge does go through for T1, T2, and in general for types whose function arguments take only data (or continuations into quantified computation variables).
- **What is needed instead.** A non-step-indexed relation at PL types: Pitts-style ⊤⊤ with an unwinding theorem, or a coinductive or bisimulation method (RTS / parametric bisimulations, Sumii–Pierce), for the store circularity.

The core counterexample is checked in Rocq, in an abstract behavioural model: `/home/claude/swarm/A/Counterexample.v` (compiles with Rocq 9.3, no axioms).

## 2. The approach examined

ClaudeTT's R1 (`LogRel.v`, `TopTop.v`) is an Ahmed / Neis–Dreyer–Rossberg step-indexed Kripke ⊤⊤ relation:

- stratified worlds that store a relation per name pair;
- OSum payloads related "later";
- `T⟦A → B̲⟧ρ k w` quantifies over all `j ≤ k`, future worlds `w′`, and arguments in `V⟦A⟧ρ j w′`;
- `T⟦∀X.B̲⟧` quantifies over all monotone URels.

The proved results are:

- the fundamental lemma;
- adequacy;
- completeness, `≅ ⇒ sem_c`, via CIU (`Soundness.v`). The proof uses the fundamental lemma on (M, M) and then rewrites the right side by ≅.

The natural plan:

1. Lift a non-step-indexed relation S to a constant URel Ŝ, renamed along the world bijection.
2. Use the fundamental lemma to get `(f[A_L], f[A_R]) ∈ V_k⟦B⟧[X ↦ Ŝ]` for all k (and the reverse with Ŝ^op).
3. Show the limit lies inside the logic's Tarskian interpretation L.

Step 3 is the only issue, and it is examined below.

## 3. Precise construction (the objects compared)

- **L⟦A⟧S.** The model's reading of the logic's `relV A ρ`: Tarskian, Kripke over store pairs up to renaming.
  - At X: S.
  - At `U(A → B̲)`: `∀(v,v′) ∈ L⟦A⟧. (f v, f′ v′) ∈ L⟦B̲⟧`.
  - At Obs: the same outcome (halt b, ℧, or divergence).
  - At ∀X: over all (≅-closed) relations.
  - At ∀X̲: over CompRel relations (pointed + PAdm).
- **V_j⟦A⟧Ŝ.** R1 at level j. One-directional: if the left reaches o within j steps, the right reaches o.
- **V∞.** `∩_j V_j`. "R1∞" in the brief is V∞ in both directions.
- **The bridge** is two families of statements, proved by mutual induction on types:
  - `Pos(B): V∞⟦B⟧Ŝ ∩ (V∞⟦B⟧Ŝ^op)^op ⊆ L⟦B⟧S`, which gives (P) at positive types.
  - `Neg(A): L⟦A⟧S ⊆ V_j⟦A⟧Ŝ` for every j, which is needed for every argument type A of B.

## 4. The key results (lemmas)

**Lemma 1 (new; refutes Neg at second order).**
Let `A1 = U(X → Obs)` and `A2 = U(A1 → Obs)`. Take `A_L = A_R = 𝔹` and `S = {(tt,tt), (ff,tt), (ff,ff)}`.

```
h  = thunk(λg. (force g) tt)          h′ = thunk(λg. (force g) ff)
g  = thunk(λx. rec_𝔹 x {halt true | Ω})      Ω = fix z. force z
g′ = thunk(λy. rec_𝔹 y {halt true | halt false})
```

- (a) `(h, h′) ∈ L⟦A2⟧S`.
  - *Proof.* Any L-related pair (k, k′) at A1 satisfies the three S-pairs. So `k tt ≈ k′ tt ≈ k ff ≈ k′ ff` (the zigzag through ff), using transitivity of ≈ on closed Obs computations.
  - Hence `h k ≈ k tt ≈ k′ ff ≈ h′ k′`.
- (b) `(g, g′) ∈ V_i⟦A1⟧Ŝ` for every i, at every world.
  - At (tt, tt) both halt true.
  - At the pairs whose left argument is ff, the left side diverges, so the condition holds vacuously.
- (c) `h g ↦* halt true` in 4 steps, while `h′ g′ ↦* halt false`.
  - The stack pair `([·](thunk g), [·](thunk g′))` is ⊤-related, by (b) and the shape of `compat_app`.
  - So `(h, h′) ∉ V_j⟦A2⟧Ŝ` for every j ≥ 4.
- **Symmetric variant.** Replace Ω by `delay_N(halt true)` in g, and `halt false` by `delay_N(halt false)` in g′, with N > j. Then (g, g′) is related at level j in both directions, and the same failure follows.

Rocq: `h_L2`, `h_not_V2`, `h_not_V2sym` in `A/Counterexample.v`.

**Corollary 2.**
- `V∞⟦A2⟧ ⊊ L⟦A2⟧`.
- The one-directional limit also fails Pos outright at `A2 → Obs`. Take `k = λh. h g` and `k′ = λh. h g′`. Then (k, k′) ∈ V∞⟦A2 → Obs⟧, but `k h = halt true` while `k′ h′ = halt false`.
- For the two-directional limit, Pos at `A2 → Obs` is not refuted. But it cannot be proved through V's function clause, because the needed instance is false. Any proof must use information about f beyond R1-relatedness. That is the "skeleton/simulation" route the brief already found blocked.

**Lemma 3 (new; it is not how steps are counted).**
Let W_j be any family that:

- depends only on behaviour within a horizon j (under any step count, including "unseal steps only");
- at Obs requires "left within j ⇒ right reaches".

Then W_j at A1 contains a pair like (g, g′), with slowness or unseal-count beyond j. So Neg fails at A2.

- *Consequence.* No re-indexing of R1 repairs the bridge.
- *Escape hatch.* The only escape is to intersect with L at PL types, which makes the fundamental lemma need (P) itself (circular).

**Lemma 4 (new, routine; what does work).**
- Neg holds at A whenever every function argument inside A is data (built from X, 𝔹, ×). This uses `V_i⟦data⟧ = S` (Ŝ constant) and `≈ ⇒ O_i`.
- At ∀Y in a negative position, R1 quantifies over URels and L only over constant relations. Fix this by **freezing**: use the constant relation `R_i` (or, for Y̲, the relation `tt(R̲)` taken at the current level and world).
  - The frozen Y̲-relation must be CompRel, which needs admissibility.
  - Admissibility at a fixed level needs a syntactic unwinding lemma for `fix`. This is standard (Pitts 2000; Pitts–Stark), but not in ClaudeTT.
- Pos then holds for B whose arguments satisfy Neg, provided two things hold:
  - positive X̲ occurrences are instantiated with relations that are ⊤⊤-closed in the exact (non-step-indexed) sense. Otherwise `∩_j tt(R̲)_j ⊋ R̲`, for example `{m1, m2, ℧, Ω}`-style relations at `𝔹 → Obs`;
  - the model's PAdm is therefore interpreted as exact ⊤⊤-closure.

So (P) follows for T1 and T2 (and for the brief's second form of T2, with F Church-encoded), and fails at T3.

## 5. T1, T2, T3

- **T1 = ∀X. X → X → Obs.** Neg(X) is immediate (Ŝ constant), and Pos at Obs follows from the two directions. ✓
- **T2 = ∀X. U(X → Obs) → Obs.**
  - The argument is first order: (g, g′) ∈ L means g a ≈ g′ a′ for S-related a, a′, which gives O_i at every level. ✓
  - The brief says the bridge "breaks at T2 already". By this analysis it does not, for a constant Ŝ that is closed under renaming.
- **T2′ = ∀X. U(∀Y. Y → F X) → F X.** ✓ by freezing, but it needs admissibility of frozen ⊤⊤ relations (an unwinding lemma). This is the first place ClaudeTT lacks something.
- **T3 = ∀X. U(U(X → Obs) → Obs) → Obs.** ✗
  - For `f = ΛX. λk. (force k)(thunk λx. halt true)`, (P) is trivially true.
  - But the R1 route cannot derive `f[𝔹] h ≈ f[𝔹] h′`, because (h, h′) ∉ V_j for every j ≥ 4 (Lemma 1).

## 6. Where this could break (checks on the negative result)

- **Does the logic really instantiate ∀R with S = ≤?** Yes. `L_LamV` forms logical λ-terms of type `Rel 𝔹 𝔹`, and `D_AllLE` instantiates ∀R with any typed logical term. So the model's ∀R must contain this non-difunctional relation.
  - If ∀R ranged over difunctional (zigzag-complete) relations only, as in Krishnaswami–Dreyer CSL'13, this witness would disappear. But comprehension forbids that restriction here.
  - I have not settled whether directionality causes failures at higher order for difunctional S.
- **Is the model's L really Tarskian (all L-related arguments)?** Yes. The logic's `relV` at `→` is literally the formula `∀v w. relV A v w ⇒ relC B̲ (f v) (g w)`, and ∀ and ⇒ are interpreted standardly.
- **The abstraction in the Rocq file.** It models first- and second-order values as behaviour maps. It is faithful for these terms because:
  - stacks at Obs are empty;
  - `A1 → Obs` tail-calls its argument;
  - no names occur.

  A version against ClaudeTT's actual `V`/`tt` would need typing derivations for g, g′, h, h′. That is roughly 150 lines; I did not write it.

## 7. Option 3: interpret the PL logic in a step-indexed Kripke model (LSLR-style)

**(3b) Step-indexed equality** (`V =_A W` at level k is a k-approximation `E_k`). This is unsound. The following are jointly inconsistent:

- **D_Refl + D_Subst.** With `φ(z) := U = z` and `φ(z) := z = V`, each `E_k` must be symmetric and transitive at every level.
- **β-rules.** `E_k` contains reduction, so `halt true =_k delay_{k+1}(halt true)`.
- **Finite horizon.** `delay_{k+1}(halt true) =_k Ω`.
- **Adequacy,** which `literal_conservativity` needs: `∀k. E_k(M, N) ⇒ M ≅ N` at Obs.

Together these give `halt true ≅ Ω`. The rule that breaks is **D_Subst** (equivalently, transitivity).

- This matches the literature. Ahmed (ESOP'06) recovers transitivity only in the limit and only at the identity environment, via CIU. ReLoC / Iris / CaReSL / LSLR never interpret a Leibniz term equality by step-indexed approximation. Their refinement judgments are not transitive internally; transitivity is recovered only for contextual refinement after adequacy.
- Hur et al. (POPL'12, the RTS paper) and Neis et al. (Pilsner, ICFP'15) leave step-indexing precisely to get transitivity.

**(3a) Equality ≅ (level-constant), relation variables as monotone URels, connectives Kripke over levels.**

- Sound rules:
  - **D_Subst:** every formula is ≅-closed, by induction.
  - **β/η/ξ/Cong:** ≅ is a congruence, and CIU gives η for → and ∀.
  - **D_IndB, D_TrueNeFalse, D_SurjPair:** sound.
  - **D_CompRel:** sound if PAdm is interpreted as exact ⊤⊤-closure (Pitts; the logical relation preserves ⊤⊤-closure at → and ∀).
  - **D_FixInd:** needs an unwinding theorem for FPL.
- **D_IdExt (⇐ at ∀)** now needs (P) for every step-indexed URel. With constant URels this is the Tarskian L, so 3a is at least as hard as (P).
  - Worse, with a genuinely step-indexed R the R1 route only yields O_i, never ≅.
  - The Lemma 1 witness still blocks the bridge.
- Verdict: no gain.

## 8. Formalization effort and what can be salvaged

- **Negative result.** Done abstractly (`A/Counterexample.v`, about 120 lines). The concrete instance against ClaudeTT is about 150 lines more.
- **Partial positive result** (bridge for types whose arguments are data, which covers T1, T2, T2′). Roughly 800–1200 lines of Rocq. This comprises:
  - the lifting Ŝ with renaming invariance;
  - Pos/Neg by type induction;
  - the freezing lemma;
  - an unwinding theorem for FPL `fix`, needed for admissibility of frozen relations.

  This is not recommended, because it cannot reach T3.
- **Salvageable from ClaudeTT** for any successor approach:
  - `TopTop.v`: determinism, counted runs, anti-reduction;
  - CIU (`CIU.v`) and `ctx_equiv_ciu`;
  - adequacy via `sem_cong`;
  - the completeness proof pattern (fundamental lemma on (M, M), then rewrite the right side by ≅). This is exactly the "≅-closure" that holds only at the identity environment.
  - R1 itself stays useful as a sound tool for proving individual FPL ≅ facts.

**Recommendation.** The outer relation at PL types must be exact, not step-indexed, because of Lemma 1. Natural candidates:

- Pitts's ⊤⊤-closed relations with an unwinding theorem: extensional by construction, and PAdm is exact ⊤⊤-closure. But the store/OSum circularity still needs a non-step-indexed treatment.
- The RTS / parametric-bisimulation line (Hur–Dreyer–Neis–Vafeiadis), which was designed to get transitivity where step-indexed Kripke logical relations cannot.
- Sumii–Pierce bisimulations for dynamic sealing, which are complete for exactly FPL-style sealing.

  Caveat: environmental bisimulations give "contextual" parametricity (uniform contexts). The full Tarskian L-quantification exercised by (h, h′) above must be checked separately.

## 9. References

- A. Ahmed. *Step-Indexed Syntactic Logical Relations for Recursive and Quantified Types.* ESOP 2006. https://doi.org/10.1007/11693024_6
- D. Dreyer, A. Ahmed, L. Birkedal. *Logical Step-Indexed Logical Relations.* LMCS 7(2:16), 2011. https://lmcs.episciences.org/698 (arXiv https://arxiv.org/abs/1103.0510). §1: infinitely related functions map infinitely related arguments to infinitely related results, but "the converse is not necessarily true".
- D. Frumin, R. Krebbers, L. Birkedal. *ReLoC Reloaded.* LMCS 17(3), 2021. https://arxiv.org/abs/2006.13635
- C.-K. Hur, D. Dreyer, G. Neis, V. Vafeiadis. *The Marriage of Bisimulations and Kripke Logical Relations.* POPL 2012. https://www.mpi-sws.org/~viktor/papers/popl2012-rts.pdf. The abstract notes that step-indexed Kripke logical relation proofs are not transitively composable. Also TR *The Transitive Composability of RTSs*: https://www.mpi-sws.org/tr/2012-002.pdf
- C.-K. Hur, G. Neis, D. Dreyer, V. Vafeiadis. *A Logical Step Forward in Parametric Bisimulations.* TR 2014. https://www.mpi-sws.org/tr/2014-003.pdf ; G. Neis's thesis: https://people.mpi-sws.org/~dreyer/papers/georg-neis/thesis.pdf
- A. M. Pitts. *Parametric Polymorphism and Operational Equivalence.* MSCS 10, 2000. https://www.cl.cam.ac.uk/~amp12/papers/parpoe/parpoe.pdf
- M. Abadi. *⊤⊤-closed relations and admissibility.* MSCS 10, 2000.
- E. Sumii, B. C. Pierce. *A Bisimulation for Dynamic Sealing.* POPL 2004 / TCS. https://www.kb.ecei.tohoku.ac.jp/~sumii/pub/infohide4.pdf ; *A Bisimulation for Type Abstraction and Recursion.* JACM 54(5), 2007. https://www.kb.ecei.tohoku.ac.jp/~sumii/pub/infohide5.pdf
- D. Vytiniotis, V. Koutavas. *Relating Step-Indexed Logical Relations and Bisimulations.* MSR-TR-2009-25. https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/bisim-logrel.pdf
- J. Sterling, D. Gratzer, L. Birkedal. *Denotational Semantics of General Store and Polymorphism.* arXiv 2210.02169. https://arxiv.org/abs/2210.02169. A guarded (step-indexed) denotational model of polymorphism with higher-order store; its relations live under ▷ and face the same finite-horizon issue externally.
- N. Krishnaswami, D. Dreyer. *Internalizing Relational Parametricity in the Extensional Calculus of Constructions.* CSL 2013. Zigzag-complete relations; relevant to the difunctional remark in §6.
