# Brief: add ∃X. A to PL and FPL, through the full proof

Repo: `~/dev/umich/research/CoqIris/Parametricity`. Work on a new git branch `exists`.
Do not touch `FROZENSTORAGE`, `ClaudeTT`, `ClaudeLiteral` or `codexClean2`.

## Goal

Add a primitive existential value type to both languages (PL and FPL, not FPL-only):

```
A ::= … | ∃X. A
V ::= … | pack⟨A, V⟩
M ::= … | unpack V as ⟨X, x⟩ in M

Θ; Γ ⊢ V : A[A'/X]                    Θ; Γ ⊢ V : ∃X. A    Θ, X; Γ, x : A ⊢ M : B̲    X ∉ ftv(B̲)
───────────────────────────────       ──────────────────────────────────────────────────────────
Θ; Γ ⊢ pack⟨A', V⟩ : ∃X. A            Θ; Γ ⊢ unpack V as ⟨X, x⟩ in M : B̲

⟨Σ ∣ unpack pack⟨A, V⟩ as ⟨X, x⟩ in M⟩ ↦ ⟨Σ ∣ M[A/X, V/x]⟩
```

No complex values: `pack` is a value, and `unpack` is a computation, eliminated like `rec×`.

"Full proof" means everything `codexClean/Main.v` depends on, plus `codexClean/Pure/Contexts.v`
(`source_contextual`) and `codexClean/Boundary.v`. At the end, every existing theorem
still holds, with its statement unchanged apart from the larger grammar.

## Phase 0: design note, then STOP for approval

Write `src/Revive/FreshParam/EXISTS.md`. No Rocq changes before the user approves it.
It must decide the following.

1. **Translation of ∃.** Value translation must produce values, and allocating a case is a
   computation, so `⟦pack⟨A, V⟩⟧` cannot allocate. Options:
   - (a) `⟦∃X. A⟧ = ∃X. ⟦A⟧`, with no case. A consumer of the package never gets a `Case X`, so
     it cannot analyse X. This is the simplest option; the wrapper at ∃ is unpack, wrap the
     contents, repack.
   - (b) `⟦∃X. A⟧ = ∃X. Case X × ⟦A⟧`, with the case allocated at the nearest enclosing
     computation. This needs a let-floating value translation.
   - (c) Only allow ∃X. U B̲, translated to `∃X. U(Case X → ⟦B̲⟧)` (sketch in the Obsidian
     note `PhD/Shared/Parametricity Logic/Decisions.md`, "Option Three").
   State the trade-offs for `wrapped_iff_literal` and the adapters. Recommend one; the
   user decides.
2. **Wrapper and adapters at ∃** (`Translate.v` `Wv`; Bridge adapters `cross_program`,
   `boundary_program`, `reenter`), for the chosen translation.
3. **PL logic at ∃** (`PLLogic.v` `relV`, `PLRules.v`). Proposal: define the relation at ∃
   by its eliminator,
   `relV (∃X.A) ρ v v' := ∀ B̲ B̲' (S̲ : CompRel). ∀ k k' related at ∀X. A → B̲.
   S̲ (unpack v as ⟨X,x⟩ in k[X] x) (unpack v' as ⟨X,x⟩ in k'[X] x)`,
   so that identity extension at ∃ follows from identity extension at ∀ and from η for ∃.
   Add β and η rules for ∃. Say whether D_IdExtV still holds and how.
4. **Realizer model** (`Realizers.v`, `Erase.v`, `Model.v`, `LogicModel.v`): the PER for ∃.
   `pack` erases to its contents. The PER must agree with the relation in (3) at the
   identity environment.
5. **Risks.** List every proof that inducts over types or over terms, and the cases each one
   gains.

## Phase 1+: implementation, in this order, compiling after each step

1. `FP.sig` → regenerate `gen/FP_syntax.v` with `regen.sh` (Autosubst 2). Do not hand-edit
   generated files. `UC_syntax` (untyped realizers) is unchanged unless the design says otherwise.
2. `Syntax.v`, `Typing.v`, `OpSem.v`, `Safety.v`, `CtxEquiv.v` (context constructors),
   `Derived.v`.
3. PL logic and model: `PLLogic.v`, `PLRules.v`, `Erase.v`, `Realizers.v`, `Model.v`,
   `SemSubst.v`, `Fundamental.v`, `LogicModel.v`, `Soundness.v`, `Adequacy.v`.
4. FPL Iris model: `IrisLang.v`, `FPLModel.v`, `FPLCompat.v`, `FPLSound.v`, `FPLSubst.v`.
5. `Translate.v`, then `codexClean/Bridge/*`, ending with `OpenCharacterization.v`
   (`wrapped_iff_literal`).
6. `codexClean/ScriptReplay/*`, `Nominal/*`, `Logic/*`, `Abstraction/*`, `Ground/*`, then
   `ObserverModel.v` and `Main.v`.
7. `codexClean/Pure/*`, `Operational/*`, `Boundary.v`.

## Rules

- No `Admitted`, `admit`, `Axiom`, `Parameter`, or disabled checks. Do not weaken any
  theorem statement in `Main.v`, `Boundary.v`, `Pure/Contexts.v` or `Roadmap.v`.
- If a step needs a change to a theorem statement or to the design, stop and report.
- Keep a log in `EXISTS.md`: files changed, and any lemma that needed a new idea rather
  than a mechanical new case.

## Done when

- `python3 -B src/Revive/FreshParam/codexClean/check.py Main` succeeds, and
  `Print Assumptions` for `model_wrapping`, `wrapped` and `literal` says
  "Closed under the global context".
- `source_contextual`, `separates_roundtrips` and `dictionary_equation_not_derivable`
  compile, with the same statements.
- A one-page summary in `EXISTS.md`: the chosen translation, the relation at ∃, and what
  was hard.
