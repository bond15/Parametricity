# ClaudeLiteral: PL equality is FPL contextual equivalence (the literal theorem)

## Goal

One theorem, stated in `codexClean/Roadmap.v` as `literal_conservativity`:

```coq
Theorem literal Γ B M N :
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  Γ ⊢PLc M : B -> Γ ⊢PLc N : B ->
  Γ ⨾ [] ⨾ [] ⊩ PEqC B M N ->
  Γ ⊢FPL M ≅ N : B.
```

The PL logic proves M = N, so FPL contexts cannot tell M and N apart. There is no translation
and no wrapper. The wrapped statement follows from this one (it is equivalent, by
`codexClean/Bridge/OpenCharacterization.wrapped_iff_literal`), but that is not part of this
development.

This theorem is already kernel-checked through codexClean (`Main.literal`), but that proof goes
through the script-replay model. The aim here is a proof whose structure could go into the
paper: Pitts' ⊤⊤ method (*Parametric Polymorphism and Operational Equivalence*, MSCS 2000),
extended with Kripke worlds of case names (Pitts–Stark).

## Scope and constraints

- New files go in `src/Revive/FreshParam/ClaudeLiteral/`, namespace
  `Revive.FreshParam.ClaudeLiteral`. Add each file to `_CoqProject` and compile after each one.
- Finish state: no `Admitted` and no axioms. `Print Assumptions literal` must be closed.
- Do not modify anything outside `ClaudeLiteral/`. Other directories are references only.
- Do not import `Translate`, `Model`, `Realizers`, `LogicModel`, `Soundness` (top level),
  `Codex*`, `codexClean*`, `CodexSound`, or the Iris files.

## Salvage (Phase 0; mechanical, after approval)

**Require unchanged.** These are the definitions; copying them would fork the language:
`Syntax.v` (with `gen/`), `Typing.v`, `OpSem.v`, `Safety.v`, `CtxEquiv.v`, `PLLogic.v`, `Derived.v`.

**Copy from `ClaudeTT/`** and change only the namespace. All of these are fully proved (0 `Admitted`):

| file | content | why it is needed |
|---|---|---|
| `Typed.v` | stacks, typing of closed configurations over a store | test stacks are FPL stacks |
| `Worlds.v` | stratified worlds: two stores plus a name bijection with stored relations | contexts allocate names |
| `TopTop.v` | observations and the Kripke ⊤⊤ closure | |
| `LogRel.v` | step-indexed Kripke logical relation for **all** of FPL | |
| `SemSubst.v` | semantic type substitution | |
| `Compat.v` | compatibility lemmas and `fundamental` (every FPL term is related to itself) | |
| `CIU.v` | `ctx_equiv_ciu` | |

**Carve out of `ClaudeTT/Soundness.v`** into `ClaudeLiteral/CtxChar.v`: `sem_cong`, `sem_obs`,
`adequacy`, `completeness` and `ctx_equiv_iff_rel2`. Drop `Mstar_eq`, `wrapped_related`,
`Mstar_soundness`, the admitted `identity_extension`, and the `Translate` import.

**Copy from `codexClean/Inclusion.v`:** `embed_typed` (PL typing ⊆ FPL typing, 3 lines).

What this already gives, with no new work:

- **(C1)** For FPL terms, `Γ ⊢FPL M ≅ M' : B` holds iff they are related at every level in both
  directions (`ctx_equiv_iff_rel2`).
- **(C2)** ciu equivalence over any store coincides with ≅ctx. The completeness proof already
  shows ciu ⇒ related; package it as `ciu_iff_ctx`.

The rest of `ClaudeTT/` is not used. Neither are its outdated PLAN.md, its PLLogic copy (use
the top-level one), or its M\*/wrapped material.

## Math

### 1. Observational equivalence at a store (`Ciu.v`)

`≅_Σ` relates terms that are closed over the name store Σ:

> M ≅_Σ M' at B iff for every Σ' ⊒ Σ and every typed FPL stack K over Σ' from B to Obs,
> ⟨Σ' ∣ K[M]⟩ and ⟨Σ' ∣ K[M']⟩ reach the same outcomes (true, false, ℧).

For open terms, close them by type substitutions to closed FPL types and by value
substitutions over any store.

Lemmas:

1. ≅_Σ is an equivalence relation, monotone in Σ, and contains reduction.
2. It is a congruence for the PL formers.
3. On closed terms, ≅_[] is ≅ctx. On open terms, closing-ciu is ≅ctx (C2).
4. **Extensionality at the PL formers:**
   - at →: M ≅ M' iff M V ≅ M' V for all V over all Σ' ⊒ Σ;
   - likewise at ∀X with arbitrary closed **FPL** types, and at ∀X̲;
   - at U, through force;
   - at ×, through the canonical forms of `Safety.v`.

   These are exactly the η and ξ rules. Note that η at plain ∀X holds in FPL; it fails only at
   the translated types.

### 2. The model of the PL logic (`Interp.v`)

A Kripke model over stores Σ, in the style of Pitts §9, with every quantifier ranging over all
of FPL:

- A logical type variable (PAllTV, PAllTC) ranges over closed FPL value and computation types,
  OSum and Case A included. FPL contexts instantiate polymorphism at those types, so the model
  must do the same.
- A value variable x : A at Σ ranges over values typed over some Σ' ⊒ Σ. This is required:
  with only empty-store values, x : OSum would have no inhabitants and ξ would be unsound.
- Formulas are interpreted Kripke-style: ⇒ and ∀ quantify over every Σ' ⊒ Σ.
- `PEq A V W` means V ≅_Σ W.
- `Rel A A'` means monotone, ≅-closed, **equivariant** families of relations on values over
  stores. Equivariant means invariant under renaming names; definable relations are.
- `PAdm B B' R` means that the relation R induces on computations is ⊤⊤-closed in the sense of §3.

The invariance and substitution lemmas are as in Pitts; `D_Subst` needs ≅-invariance.

### 3. The relation at PL types (`PLRel.v`), Pitts-style and not step-indexed

Indexed by **PL types only**. The environment ρ sends each type variable to (A, A', R), where
A and A' are closed FPL types and R is a relation as in §2.

- 𝒱 and 𝒞: the clauses of ClaudeTT's original PLAN §6. Computations take the ⊤⊤ of terminals,
  with tests being **all typed FPL stacks** over Σ' ⊒ Σ and observation at a single store.
- Lemmas:
  - ⊤⊤ algebra;
  - pointedness: (℧, ℧) is in every relation, and so is (Ω, Ω);
  - admissibility: fix, via an unwinding theorem for the FPL machine with stores;
  - ≅-closure: by C2.
- Match lemma: the syntactic `relV`/`relC` of `PLLogic.v` mean 𝒱/𝒞. This is Pitts'
  extensionality, using §1.4.

### 4. The crux: FPL code is parametric at PL types (`Param.v`)

> **(P)** Let ρ be a relational environment, B a PL type, and M an FPL term (allocation and case
> matching allowed) with M : B[ρ_L] and M : B[ρ_R] syntactically. Then M is related to itself
> by 𝒞⟦B⟧ρ. Similarly for values and for test stacks.

Everything else reduces to (P):

- **Identity extension** (𝒱⟦A⟧_id = ≅_A, Pitts Thm 4.15): ⊆ uses (P) for the test stacks, and
  ⊇ uses (P) for the term plus ≅-closure. This gives `D_IdExtV` and `D_IdExtC`.
- The fundamental property for PL terms is a special case of (P).

**Why (P) is the hard part.** Its proof must look inside arbitrary FPL code, which allocates
cases at arbitrary types. That requires worlds that store a relation for each name, and
storing 𝒱⟦A⟧ for higher-order A is circular; ClaudeTT breaks the circularity by step-indexing.
But R1 (the step-indexed `LogRel`) does not match the Prop-level relation of §3:

- at → it relates arguments only up to level k, so its limit is not extensional at a
  non-identity ρ;
- its ∀ ranges over all step-indexed relations, not just the Prop-level ones.

At the identity environment the two do match, by C1. That is why ClaudeTT's `wrapped_related`
stayed admitted, and it is the same obstacle without the translation.

**Phase 1 is a go/no-go on (P).** Try the routes in this order, and check each one on the test
types first, in this order:

- T1 = ∀X. X → X → Obs (no negative ∀);
- T2 = ∀X. (∀Y. Y → X) → X (∀ in negative position under a free X: the real test).

The routes:

- **(R-a) Derive (P) from R1.** Lift a Prop-level relation R to a step-indexed one by renaming
  along the world's bijection: F_R(k, w) v v' iff R v (w⁻¹ v'). Then (P) follows by
  `fundamental` plus a bridge lemma "R1 at every level ⇒ §3". The bridge needs the converse at
  negative positions, so first check whether it holds when the pairs are ≅-related or come
  from `fundamental`. That would be enough for identity extension; record exactly where it fails.
- **(R-b) A non-step-indexed Kripke ⊤⊤ relation for all of FPL**, with worlds storing ≅-closed
  equivariant relations. Find out whether ⊤⊤-closure breaks the type-world circularity at
  Case A for higher-order A. If it does, §3 becomes this relation restricted to PL types, and
  (P) is its fundamental lemma.
- **(R-c) Environmental bisimulation** (Sumii–Pierce, sealing) as the FPL-wide tool, if
  (R-a) and (R-b) both fail.

Report back after Phase 1 before building §2, §3 and §5 in full. If (P) is out of reach, the
fallback is to keep (P) as a single named hypothesis and finish everything else.

### 5. Soundness (`Soundness.v`)

`deriv Γ Δ Φ φ` implies validity, by induction:

| rules | uses |
|---|---|
| logic (`D_Hyp`, `D_Imp*`, `D_All*`, `D_Conv`) | §2 substitution and invariance |
| `D_Refl`, `D_Subst`, `D_Cong*`, `D_Xi*` | §1.1–1.3 |
| `D_Beta*`, `D_Fix`, `D_ErrApp*` | reduction ⊆ ≅ |
| `D_Eta*`, `D_SurjPair` | §1.4 |
| `D_IndB`, `D_TrueNeFalse` | canonical forms; halt true ≇ halt false |
| `D_IdExtV/C` | identity extension (§4) and the match lemma (§3) |
| `D_AdmEq`, `D_FixInd`, `D_CompRel` | §3 admissibility and pointedness |

`literal` then follows from validity of `PEqC B M N` and §1.3.

## Files and order

0. Phase 0 salvage: the table above, `CtxChar.v`, `Inclusion.v`.
1. `Param.v` experiments on T1 and T2 (Phase 1). **Stop and report.**
2. `Ciu.v` (§1)
3. `Unwind.v` (FPL unwinding with stores, needed for admissibility)
4. `PLRel.v` (§3)
5. `Param.v` (§4)
6. `IdExt.v`
7. `Interp.v` (§2)
8. `Soundness.v` (§5) and `Literal.v` (the theorem)

## Pitfalls carried over

- Observe all three outcomes (true, false, ℧), not one bit.
- fix⁰ is Ω, not ℧.
- Relations at ∀X must be ≅-closed, or `D_Subst` is unsound.
- PL's `relC` has no ⊤⊤ in its → and ∀ clauses, so extensionality (§1.4) is what reconciles it
  with 𝒞.
- Keep the well-formedness premises of `D_Subst`, `D_Xi*` and `D_CompRel`, and interpret only
  well-formed formulas.
- New for FPL: value quantifiers and tests range over **all stores**, and type quantifiers over
  **all FPL types**. Restricting either one makes ξ unsound or loses ≅ctx.
