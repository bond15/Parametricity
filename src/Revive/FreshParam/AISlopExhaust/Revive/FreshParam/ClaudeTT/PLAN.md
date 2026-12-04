# ClaudeTT: a ⊤⊤ (biorthogonal) model of the PL logic — soundness and adequacy

## Goal

Give the existing PL logic (`../PLLogic.v`, relation `deriv`, 46 rules) a model in which
**equality is contextual equivalence**, following Pitts, *Parametric Polymorphism and
Operational Equivalence* (MSCS 2000; https://www.cl.cam.ac.uk/~amp12/papers/parpoe/parpoe.pdf),
adapted from call-by-name PolyPCF to our CBPV language with error and recursion.

Main results:

1. **Soundness.** Every derivable sequent `Γ ⨾ Δ ⨾ Φ ⊩ φ` is true in the ⊤⊤ model.
2. **Adequacy (corollary).** `Γ ⨾ [] ⨾ [] ⊩ PEqC B M N  →  Γ ⊢PL M ≅ N : B`
   (`ctx_equiv PL` from `../CtxEquiv.v`).

This replaces the realizer/PER model (`../Model.v`, `../LogicModel.v`, `../Soundness.v`,
`../Adequacy.v`) as the route to adequacy. Those files are a reference only. Do not modify them.

## Scope and constraints

- PL only: types and terms with `plV`/`plC = true`, judgments `PL ∣ [] ∣ Γ ⊢ …`. No FPL, no
  `New`/`Case`/`OSum`, no worlds, no Iris, no step-indexing.
- Reuse `Syntax.v`, `Typing.v`, `Derived.v`, `OpSem.v`, `Safety.v`, `CtxEquiv.v` and `PLLogic.v`
  by `Require`.
- Put new files in `src/Revive/FreshParam/ClaudeTT/` and add each one to `_CoqProject`. Compile
  after every file.
- Finish state: no `Admitted`, no axioms. `Print Assumptions` on the final theorems must be
  closed under the global context.
- In PL the name store `Σ` of `OpSem.v` is always `[]`. Configurations start and stay at `[]`.

## Math

### 1. Stacks (Pitts §3, frame stacks = CBPV stacks)

$$S ::= \varepsilon \mid V :: S \mid [A] :: S \mid [\underline B] :: S$$

Plugging: $\varepsilon[M] = M$, $(V::S)[M] = S[M\,V]$, $([A]::S)[M] = S[M[A]]$,
$([\underline B]::S)[M] = S[M[\underline B]]$. These are exactly the evaluation contexts of `OpSem.v`
(`S_App`, `S_AppV`, `S_AppC`).

Typing $\underline B \vdash S : \underline C$ (closed stacks only):
- $\underline B \vdash \varepsilon : \underline B$;
- $\vdash V : A$ and $\underline B \vdash S : \underline C$ give $A \to \underline B \vdash V :: S : \underline C$;
- $\underline B[A/X] \vdash S : \underline C$ gives $\forall X.\underline B \vdash [A] :: S : \underline C$;
- likewise for $[\underline B']$.

Tests are stacks with $\underline C = \mathrm{Obs}$.

### 2. The termination relation $S \mathrel{\top_o} M$ (Pitts Def. 3.x, Fig. 7, Thm 3.6)

Outcomes are $o \in \{\mathsf{true}, \mathsf{false}, \mho\}$.

**Important: use all three outcomes, not one bit.** `Obs` has no eliminator, so no stack can
turn `halt false` or ℧ into `halt true`. Observing only `halt true` would identify
`halt false`, ℧ and divergence, which is coarser than `ctx_equiv`/`same_outcome`. Divergence is
the absence of every outcome.

Inductive rules (for closed $M$):

| | |
|---|---|
| outcomes | $\varepsilon \top_b \mathsf{halt}\,b$ ; $\;S \top_{\mho} \mho$ (any $S$: error discards the stack, cf. `S_ErrApp*`) |
| push | $(V::S)\top_o M \Rightarrow S \top_o M\,V$ ; $([A]::S)\top_o M \Rightarrow S\top_o M[A]$ ; $([\underline B]::S)\top_o M \Rightarrow S \top_o M[\underline B]$ |
| pop | $S\top_o M[V/x] \Rightarrow (V::S)\top_o \lambda x.M$ ; $S\top_o M[A/X] \Rightarrow ([A]::S)\top_o \Lambda X.M$ ; same for $\Lambda\underline X$ |
| local | `force (thunk M)` → $M$ ; `fix x.M` → $M[\mathsf{thunk}(\mathsf{fix}\,x.M)/x]$ ; `rec_𝔹 true/false` → branch ; `rec_× (V,W)` → $M[V/x,W/y]$ |

`halt false` holds only for $o=\mathsf{false}$ with $\varepsilon$. `halt b` against a non-empty stack is ill-typed.

**Lemma (machine adequacy).** $S \mathrel{\top_o} M \iff \langle [] \mid S[M]\rangle \mapsto^* o$,
where $\mapsto^* \mathsf{halt}\,b$ and $\mapsto^* \mho$ are as in `OpSem.v` (`halts`, `errs`).
(⇒) by induction on ⊤. (⇐) by induction on the length of the run, using unique decomposition: a
non-terminal $S[M]$ either has $M$ as the redex (pop/local rule) or $M$ is an elimination (push).

### 3. Unwinding (Pitts Thm 3.7)

For $x{:}U\underline B \vdash M : \underline B$:
$$\mathsf{fix}^0 x.M := \Omega_{\underline B} := \mathsf{fix}\,y.\,\mathsf{force}\,y,\qquad
\mathsf{fix}^{n+1}x.M := M[\mathsf{thunk}(\mathsf{fix}^n x.M)/x]$$

$\Omega$ must be genuine divergence, **not ℧** (℧ is observable). $S \top_o \Omega$ holds for no $S,o$.

**Theorem (unwinding).** For $f{:}U\underline B \vdash P : \underline C$, every $\underline C \vdash S : \mathrm{Obs}$ and every $o$:
$$S \mathrel{\top_o} P[\mathsf{thunk}(\mathsf{fix}\,x.M)/f] \iff \exists n.\ S \mathrel{\top_o} P[\mathsf{thunk}(\mathsf{fix}^n x.M)/f]$$

(⇒) A derivation uses the fix rule finitely often, so pick $n$ larger. (⇐) A terminating run never
reaches the $\Omega$ at the bottom. In practice this needs a generalized statement over
substitutions/simulations. Pitts proves it via a "fix-approximation" relation; follow §3 of the paper.

### 4. ⊤⊤-closure (Pitts Defs. 3.9–3.10)

For $r : \mathrm{Rel}(\mathrm{Comp}\,\underline B, \mathrm{Comp}\,\underline B')$ (closed computations):
$$(S,S') \in r^\top \iff \forall (M,M')\in r.\ \forall o.\ (S\top_o M \iff S'\top_o M')$$
$$(M,M') \in s^\top \iff \forall (S,S')\in s.\ \forall o.\ (S\top_o M \iff S'\top_o M')$$
$r$ is **⊤⊤-closed** iff $r = r^{\top\top}$, equivalently $r^{\top\top}\subseteq r$.

Lemmas:
1. $r \subseteq r^{\top\top}$; $(-)^\top$ is antitone; $r^{\top\top\top} = r^\top$.
2. **Pointed:** $(\mho,\mho)$ and $(\Omega,\Omega)$ are in every $r^{\top\top}$.
3. **Admissible:** if $r$ is ⊤⊤-closed and $(\mathsf{fix}^n x.M, \mathsf{fix}^n x.M') \in r$ for all $n$, then $(\mathsf{fix}\,x.M,\mathsf{fix}\,x.M')\in r$ (unwinding plus the definition).
4. **Respects ≅:** if $r$ is ⊤⊤-closed, $(M,M')\in r$ and $M'$ is ciu-equivalent to $M''$, then $(M,M'')\in r$.

### 5. ciu equivalence (Pitts Cor. 4.17)

Closed computations are **ciu-equivalent** when $\forall S\,o.\ S\top_o M \iff S\top_o M'$.
Open terms are ciu-equivalent when this holds for all closing value substitutions (and closed type instantiations).

**Theorem.** ciu-equivalence coincides with `ctx_equiv PL`. (⇐) is easy: a stack, after closing,
is a context. (⇒) needs the fundamental property (§7). Prove it after §7.

Closed values: $V \cong_A W$ means `ctx_equiv_v PL [] V W A` (comparison through `ret`), or
equivalently ciu-equivalence of $\mathsf{force}$/`ret` uses. Pick one definition and prove the needed equivalence.

### 6. The logical relation

Environments ρ assign each value type variable $X$ a triple $(A, A', R)$ with $A, A'$ closed PL
value types and $R$ an **≅-closed** value relation:
$$V \cong_A W \wedge V'\cong_{A'}W' \wedge (V,V')\in R \Rightarrow (W,W')\in R.$$
ρ assigns each computation type variable $\underline X$ a triple $(\underline B,\underline B', r)$ with $r$ **⊤⊤-closed**.

Values:
$$\mathcal V[X]_\rho = R_X,\quad \mathcal V[\mathbb B]_\rho=\{(b,b)\},\quad
\mathcal V[A_1\times A_2]_\rho = \text{componentwise},\quad
\mathcal V[U\underline B]_\rho = \{(\mathsf{thunk}\,M,\mathsf{thunk}\,M') \mid (M,M')\in\mathcal C[\underline B]_\rho\}$$

Computations (⊤⊤ of the terminal forms):
$$\mathcal C[\underline B]_\rho = (\mathcal T[\underline B]_\rho)^{\top\top},\qquad \mathcal C[\underline X]_\rho = r_{\underline X}$$
$$\mathcal T[\mathrm{Obs}] = \{(\mathsf{halt}\,b,\mathsf{halt}\,b)\}$$
$$\mathcal T[A\to\underline B]_\rho = \{(\lambda x.M,\lambda x.M') \mid \forall (V,V')\in\mathcal V[A]_\rho.\ (M[V/x],M'[V'/x])\in\mathcal C[\underline B]_\rho\}$$
$$\mathcal T[\forall X.\underline B]_\rho = \{(\Lambda X.M,\Lambda X.M')\mid \forall A,A',R\ \text{≅-closed}.\ (M[A/X],M'[A'/X])\in\mathcal C[\underline B]_{\rho,X\mapsto(A,A',R)}\}$$
$\forall\underline X$ is the same, ranging over ⊤⊤-closed $r$.

Open terms: $\Gamma \models M \sim M' : \underline B$ iff for all ρ and all $\gamma,\gamma'$ related pointwise by $\mathcal V[\Gamma]_\rho$, $(M\gamma[\rho_L], M'\gamma'[\rho_R])\in \mathcal C[\underline B]_\rho$.

Required lemmas: every $\mathcal V[A]_\rho$ is ≅-closed; every $\mathcal C[\underline B]_\rho$ is ⊤⊤-closed;
type substitution, $\mathcal V[A[A_0/X]]_\rho = \mathcal V[A]_{\rho, X\mapsto(\ldots,\mathcal V[A_0]_\rho)}$ (and for $\underline X$).

### 7. Fundamental property (Pitts Prop. 4.6)

Every well-typed PL term is related to itself: $\Gamma\vdash M:\underline B \Rightarrow \Gamma\models M\sim M:\underline B$ (and for values).
Proof: one compatibility lemma per term former. The interesting ones are application (stacks
$V::S$), type application, `fix` (admissibility, §4.3), `rec_𝔹`/`rec_×`, ℧ (pointedness).

### 8. Extensionality and identity extension (Pitts §5, Thm 4.15)

1. **Extensionality:** $\mathcal C[A\to\underline B]_\rho$ equals the unclosed clause
   $\{(M,M') \mid \forall (V,V')\in\mathcal V[A]_\rho.\ (M\,V, M'\,V')\in\mathcal C[\underline B]_\rho\}$, and likewise
   for $\forall X$ and $\forall \underline X$ (with $M[A]$).
   **This is needed** because PL's syntactic `relC` (`PLLogic.v`) uses these unclosed clauses. The
   model's reading of `relC B ρ` must coincide with $\mathcal C[\underline B]_\rho$.
2. **Identity extension:** at the identity environment (each variable ↦ itself with ≅),
   $\mathcal V[A]_{\mathrm{id}} = {\cong_A}$ and $\mathcal C[\underline B]_{\mathrm{id}} = {\cong_{\underline B}}$ (ciu = ctx).
   Proof: ⊆ by the fundamental property and ⊤⊤ tests at Obs. ⊇ by the fundamental property plus "respects ≅" (§4.4).

### 9. Interpreting the PL logic

Given closed type substitutions, closed value substitutions γ, and assignments to logical variables:
- `LProp` ↦ Prop; `LArrV A τ` ↦ ≅-respecting functions $\mathrm{Val}(A)\to\llbracket\tau\rrbracket$; `LArrL τ σ` ↦ functions.
- `PEq A V W` ↦ $V\gamma \cong_A W\gamma$.
- `PImp`, `PAllV`, `PAllL`, `PAllTV`, `PAllTC` ↦ Prop-level ⇒ and ∀. `PAllTV` ranges over closed PL value types, `PAllTC` over closed PL computation types.
- `PAdm B B' R` ↦ "the computation relation induced by R on thunks is ⊤⊤-closed".
- `Rel A A'` and `CRel B B'` are the logical types `A → A' → Prop` and `U B → U B' → Prop`.

**Invariance lemma:** the interpretation of every well-formed logical term is ≅-invariant in its value variables, given ≅-invariant assignments. This makes `D_Subst` sound.

### 10. Soundness of the 46 rules

`deriv Γ Δ Φ φ → ∀ closing data, ⟦Φ⟧ → ⟦φ⟧`, by induction on `deriv`:

| rules | justification |
|---|---|
| `D_Hyp`, `D_ImpI/E`, `D_All*I/E`, `D_Conv` | logic; substitution lemmas for the interpretation; β-invariance of ⟦−⟧ |
| `D_Refl`, `D_Subst` | ≅ reflexive; invariance lemma |
| `D_Beta*`, `D_Fix`, `D_ErrApp*` | reduction ⊆ ciu ⊆ ≅ |
| `D_Eta*`, `D_SurjPair` | extensionality (§8.1); closed values of product type are pairs (canonical forms, `Safety.v`) |
| `D_Cong*`, `D_Xi*` | ≅ is a congruence; ξ via ciu for open terms |
| `D_IndB`, `D_TrueNeFalse` | canonical Booleans; `halt true ≇ halt false` |
| `D_IdExtV/C` | §8.2, plus the match between syntactic `relV/relC` and semantic 𝒱/𝒞 (§8.1) |
| `D_AdmEq` | ≅ is ⊤⊤-closed |
| `D_FixInd` | admissibility (§4.3) |
| `D_CompRel` | every $\mathcal C[\underline B]_\rho$ is ⊤⊤-closed and contains (℧,℧) |

**Corollary (adequacy).** `Γ ⨾ [] ⨾ [] ⊩ PEqC B M N → Γ ⊢PL M ≅ N : B`. Compare with `../Adequacy.v` (Theorem A), which proves the same statement through the PER model.

## Suggested files and order

1. `Stacks.v` — §1
2. `Top.v` — §2 and machine adequacy
3. `Unwind.v` — §3
4. `Closure.v` — §4
5. `LR.v` — §6
6. `Fundamental.v` — §7, then ciu = ctx (§5)
7. `IdExt.v` — §8
8. `Interp.v` — §9
9. `Soundness.v` — §10 and the adequacy corollary

## Pitfalls already found

- **One-bit observation is wrong** for PL (see §2).
- **fix⁰ is Ω, not ℧** (see §3).
- **Value relations at ∀X must be ≅-closed**, otherwise `D_Subst` is unsound at type X.
  Definable relations are automatically ≅-invariant. The restriction is only on the model's range of ∀R.
- **Admissibility is not automatic for definable relations** (e.g. negation). That is why PL keeps the
  primitive `PAdm`. In the model, Adm(R) means ⊤⊤-closed.
- **PL's `relC` has no ⊤⊤ in its arrow/∀ clauses.** Extensionality (§8.1) is what reconciles it with 𝒞.
- **Well-formedness premises** on `D_Subst`, `D_Xi*`, `D_CompRel` are there because the rules were
  unsound on ill-typed terms. Keep them, and interpret only well-formed formulas.

## Later (not in this development)

The same construction over FPL with Kripke worlds of case names (Pitts & Stark, *Operational
Reasoning for Functions with Local State*, https://www.cl.cam.ac.uk/~amp12/papers/operfl/operfl.pdf),
the model M\*, whose soundness is the transfer theorem. See
`~/Documents/Kleisli/PhD/Shared/Parametricity Logic/Step-Indexed Kripke TT Model for PL.md`.
