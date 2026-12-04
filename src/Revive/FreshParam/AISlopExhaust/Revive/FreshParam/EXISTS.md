# ∃X. A in PL and FPL: design note (Phase 0)

Status: **awaiting approval.** No Rocq file has been changed. Branch `exists` was created.

Note: `src/Revive/` is untracked in git (`?? src/Revive/` in `git status`). The branch therefore
protects nothing yet. Before Phase 1 I propose to commit the current tree as a baseline on
`exists` and to run `check.py Main` once, so every later failure can be compared with a known-good
build. (This needs your go-ahead: it is the first commit of these files.)

---

## 0. Syntax, typing, reduction (shared by all options)

`FP.sig` gains

```
TEx    : (bind vty in vty) -> vty                -- ∃X. A
VPack  : vty -> vl -> vl                         -- pack⟨A', V⟩   (witness, contents)
Unpack : vl -> (bind vty, vl in cm) -> cm        -- unpack V as ⟨X, x⟩ in M
```

`pack` carries only the witness, as in the brief. The ∃ body is not annotated. Consequence:
`PLRules.inferV` returns `None` on a pack. That is sound, and no existing term contains a pack.
(Alternative: `VPack : (bind vty in vty) -> vty -> vl -> vl`. This makes inference total, but every
substitution lemma then carries one more binder. I do not recommend it.)

Typing, de Bruijn form. Γ and Σ are shifted under X, as in `T_TLamV`. The side condition X ∉ ftv(B̲)
becomes "the body has type `ren_cty shift id B`":

```
T_Pack   okV L A' -> L∣Σ∣Γ ⊢v V : subst_vty (scons A' var_vty) var_cty A -> L∣Σ∣Γ ⊢v VPack A' V : TEx A
T_Unpack L∣Σ∣Γ ⊢v V : TEx A -> L∣shiftV Σ∣A :: shiftV Γ ⊢c M : ren_cty shift id B -> L∣Σ∣Γ ⊢c Unpack V M : B
S_Unpack ⟨Σ ∣ Unpack (VPack A V) M⟩ ↦ ⟨Σ ∣ subst_cm (scons A var_vty) var_cty (scons V var_vl) M⟩
```

The reduction rule adds no evaluation context, because the scrutinee is a value (as for `rec×`).
`plV (TEx A) = plV A`. Both rules apply in PL and in FPL.

Erasure (`Erase.v` and `ScriptReplay/Erase.v`): `erv (VPack _ V) = erv V`,
`erc (Unpack V M) = UApp (ULam (erc M)) (erv V)`. One FPL step is then simulated by exactly one
realizer β-step, so `erase_sim` gains an ordinary "left" case and `ntapp` is unaffected.
**UC.sig is unchanged.** Erasure also makes the ∃ β and η laws hold in the model by `per_expand` (§3).

---

## 1′. Revision after review: the translation from the notes

The user pointed out that the notes already fix the translation (`Result/Proof Translation.md`, rule
F∃X; `Case Studies/Sharing & Allocations.md`):

```
⟦∃X. A⟧ = ∃X. U(Case X → F⟦A⟧)
⟦pack⟨A', V⟩⟧ = pack⟨⟦A'⟧, thunk(λσ:Case ⟦A'⟧. ret ⟦V⟧)⟩            (σ unused; a value, no allocation)
⟦unpack V as ⟨X,x⟩ in M⟧ = unpack ⟦V⟧ as ⟨X,p⟩ in new_X σ. x ← (force p) σ; ⟦M⟧
```

The unpacker allocates. This is the dual of ⟦M[A]⟧, where the instantiator allocates. It
supersedes (a), (b) and (c) below; (c) was an incorrectly restricted reading of the same idea.

What changes in this repository:
- **No F.** Use the Church encoding already in `Derived.v`: `FTy A = ∀X̲. U(A → X̲) → X̲`, with
  `ret` and `bind`. So `trV (TEx A) = TEx (TU (TArr (TCase (var_vty 0)) (FTy (trV A))))`. That is
  still structural in A.
- **Annotations are needed** (this reverses §0's recommendation):
  - `bind` must instantiate X̲ at ⟦B̲⟧, and `ret` annotates its λ with the content type, while
    `trv`/`trc` are untyped.
  - So `Unpack : cty -> vl -> (bind vty, vl in cm) -> cm` carries its result type B̲, as `Fix`
    does.
  - `VPack : (bind vty in vty) -> vty -> vl -> vl` carries the ∃ body.
  - Typing requires the annotations to match.
- **Wrapper.** One polarity, as at ∀: discard the caller's σ and allocate a fresh σ'.
  - The wrapped package is
    `pack⟨X, thunk(λσ. W_{FA}(new_X σ'. (force p) σ'))⟩`.
  - Here `W_{FA} = ΛX̲. λk. (·)[X̲] (thunk(λx. Wv A x (force k x)))` is inlined, because `FTy A`
    is not a structural subterm of `TEx A`.
  - Building that inner continuation, and `bind` in general, needs the answer type. So
    `Wv`/`adaptV` take the continuation's type as an extra argument.
  - `Wvars` threads `trC B`. `WG Γ B M`'s signature is unchanged, so `Main.v` and `Roadmap.v`
    are unaffected.
- **Substitution.** `trc` still commutes with substitution syntactically, since there is no
  floating.
  - The β law translates to an unused allocation, exactly like ∀-β
    (`Abstraction/Conservativity/Allocation.v`).
  - The `e₁`/`e₂` allocation-count example in Sharing & Allocations is handled by the source-model
    route of `Main.v`, not by a direct FPL equation.
- **Adapters.** Tagged→plain forces the package with a fresh `new_X σ`; plain→tagged discards
  σ. This is the ∀ discipline ("inbound discards the caller's tag; calling allocates"), but it
  occurs inside a *value* adapter. So `TTModel.presentV`, `TTCompat`, `Reentry` and the
  `MixedBoundary` files need the ∀ allocation argument replayed at ∃. This is the main new work for
  `wrapped_iff_literal`.
- **Unaffected:** the PL logic (§3), the realizer model (§4) and erasure, which act on PL syntax
  where ∃ is primitive. They only ignore the two annotations.

∃ itself stays primitive in both PL and FPL. The only Church encoding is the existing one of F
(`Derived.FTy`), which the language needs because it has no primitive F.

## 1. Translation of ∃: options and recommendation (superseded by 1′)

| | ⟦∃X. A⟧ | ⟦pack⟨A',V⟩⟧ | ⟦unpack V as ⟨X,x⟩ in M⟧ |
|---|---|---|---|
| (a) | ∃X. ⟦A⟧ | pack⟨⟦A'⟧, ⟦V⟧⟩ | unpack ⟦V⟧ as ⟨X,x⟩ in ⟦M⟧ |
| (b) | ∃X. Case X × ⟦A⟧ | needs a case: floated `new_⟦A'⟧ σ` to the enclosing computation | unpack, then rec× drops σ |
| (c) | only ∃X. U B̲ ↦ ∃X. U(Case X → ⟦B̲⟧) | pack⟨⟦A'⟧, thunk(λσ. force ⟦V⟧)⟩ | unpack ⟦V⟧ as ⟨X,y⟩ in new_X σ. ⟦M⟧[thunk(force y σ)/x] |

**(a) No case.**
- `trv`/`trc` stay homomorphic at ∃. `tr_ren`, `tr_subst`, `tr_typed` and every
  "trc commutes with substitution" lemma (Ground/Translation, Bridge/TTSubst, WrapperSubst) gain
  only mechanical cases.
- The tagged and plain views agree at the ∃ former: `viewV d (TEx A) = TEx (viewV d A)`. At ∃ the
  adapters only unpack, adapt the contents and repack (§2). `cross_program`, `reentry` and
  `wrapped_is_open_boundary` need no allocation reasoning at ∃. The fresh-name machinery is
  touched only where ∀ already touches it.
- For `wrapped_iff_literal`, the literal FPL ∃ *is* ∃X.A. An FPL context receiving a PL package
  has exactly the power it has in the literal language: it can `new_X` its own case, but it cannot
  reach any case tied to the hidden witness.
- Cost: the primitive ∃ and its Church encoding ∀Y̲.U(∀X. A → Y̲) → Y̲ are isomorphic in PL but
  translate to non-isomorphic FPL types, since the Church form gets a `Case X` argument. No theorem
  in `Main.v`, `Boundary.v` or `Pure/Contexts.v` depends on that isomorphism. Every transfer goes
  through the source model, where both forms are equal. Still, a reader will notice the asymmetry
  with ∀.

**(b) Case X paired with the contents.** This is the Church-faithful choice: whoever picks the
witness supplies the case, as `⟦M[A]⟧ = new σ. ⟦M⟧[A] σ` does at ∀.
- `trv` must return a value together with a list of pending allocations, floated to the nearest
  enclosing computation (`trc` binds them with `New`). `trc (vsubst1 M V)` is then no longer
  `vsubst1 (trc M) (trv V)`: substituting a value moves or duplicates its allocation sites. Every
  translation-substitution lemma becomes an equivalence modulo unused allocation instead of an
  equality. In the Iris models that is a frame/garbage argument, not a rewrite. This is the largest
  single risk in the whole project.
- Adapters: plain→tagged at ∃ allocates `new_X σ` and repacks with σ. Tagged→plain drops σ. This is
  the polarity dual of ∀, so Reentry, TTBoundary and MixedBoundary each need the dual of their ∀
  allocation argument.
- Gain at the boundary: none observable. A wrapper-allocated σ is fresh, so no X-value was ever
  injected with it, and a context could allocate an equivalent case itself.

**(c) Only ∃X. U B̲, with the case supplied by the unpacker** (Decisions.md, "Option Three").
- `pack` stays a value, with no floating. The allocation sits in the `unpack` translation and in
  W⁺, both computations.
- It restricts PL's grammar (`plV (TEx A) = plV A && is_U A`). That is narrower than the brief's
  `∃X. A`, though general ∃ can still be in FPL.
- `⟦unpack⟧` substitutes a computed thunk for x, so `trc` again does not commute syntactically with
  substitution (one administrative β per use of x). The adapter at ∃ is the ∀ adapter under an
  unpack/repack. The TTModel `test_prefix` argument for ∀ has to be reproduced *inside a value
  relation*, which the model does not do anywhere today.

**Recommendation: (a).** It is the only option whose translation and adapters stay structural at ∃.
`wrapped_iff_literal` then needs no new idea at ∃. (b) and (c) buy the context no observable power,
because a fresh case is something it can always allocate itself. Their price is paid exactly in the
lemmas the brief's done-criteria depend on.

---

## 2. Wrapper and adapters at ∃ (for (a))

The wrapper is already in continuation form (`Wv A V K = K[W_A(V)/x]`), so ∃ needs no complex value:

```
Wv (TEx A) V K := Unpack V (Wv A (var_vl 0) K')
  where K' := subst_cm (fun n => var_vty (S n)) var_cty
                       (scons (VPack (var_vty 0) (var_vl 0)) (fun n => var_vl (S (S n)))) K
```

Inside the body: X = `var_vty 0`, the raw contents x = `var_vl 0`, and the wrapped contents
(bound by the inner `Wv`) = `var_vl 0` of K'. K's result variable becomes `pack⟨X, wrapped⟩`. Its
other variables skip x and the wrapped contents. Its type variables skip X. `W_typed` at ∃: K' has
type `ren_cty shift id B`, which is exactly `T_Unpack`'s premise. `Wc` is unchanged. `trV (TEx A) =
TEx (trV A)`.

`adaptV src dst (TEx A) v k` has the same shape, with `adaptV src dst A` inside. Lemmas to extend:
`viewV_ex d A : viewV d (TEx A) = TEx (viewV d A)`, `old_wrapper`, `adapters_typed`. `cross_program`,
`boundary_program` and `reenter` inherit the case through `adaptV`. Their proofs need a
compatibility lemma for the ∃ adapter in each Iris relation (TTModel `presentV`, FPLModel `iV`).
Each says: pick the same R on both sides, then use the IH on A.

---

## 3. PL logic at ∃

**Relation (the brief's proposal, adopted).** Define it by its eliminator. Y̲ and Z̲ are the answer
types, S : CRel Y̲ Z̲ with CompRel S, and k, k' are continuations related at ∀X. A → S:

```
relV (TEx A) ρ := λv v'. ∀Y̲ Z̲. ∀S:CRel Y̲ Z̲. CompRel S ⇒
   ∀k:U(∀X. tLV A → Y̲). ∀k':U(∀X. tRV A → Z̲).
     (∀Y Z. ∀R:Rel Y Z. ∀x y. relV A ρ⁺ x y ⇒ S (force k [Y] x) (force k' [Z] y)) ⇒
     S (unpack v as ⟨X,x⟩ in force k [X] x) (unpack v' as ⟨X,x⟩ in force k' [X] x)
```

`relC` of the continuation type is **inlined**: `relC (TAllV (TArr A (var_cty 0)))` is not a
structural subterm of `TEx A`. As a result, A's relation is taken under an environment that has
passed the binders Y̲ Z̲ S *without* extending A's own computation variables. `PLLogic.v` therefore
needs one new environment operation:

```
wkC (ρ : renv) : renv   (* extC without the scons: types renamed by sh2, logical terms shifted *)
ρ⁺ := extV (envV 6 (wkC (envV 2 ρ)))     (* v v' | Y̲ Z̲ S | k k' | Y Z R | x y *)
```

The exact index layout is fixed when writing the code.

**The "natural" relation does not work.** That relation is
`∃R x y. v = pack⟨Y,x⟩ ∧ v' = pack⟨Z,y⟩ ∧ relV A[R] x y`, written with `PExTV`/`PExL`. At the
identity environment it is not transitive in the model: two witnesses are linked through a middle
package by unrelated relations. So it cannot be the PER, and `D_IdExtV` would be unsound.

**New rules** (`PLLogic.deriv`):
- `D_BetaEx`: `PEqC B (Unpack (VPack A' V) M) (M[A'/X, V/x])`.
- `D_EtaEx` (commuting-conversion η; the language has no complex values, so η is stated through a
  computation):
  `y:∃X.A ⊢ M : B̲` ⟹ `PEqC B (M[V/y]) (unpack V as ⟨X,x⟩ in M[pack⟨X,x⟩/y])`.
- `D_XiUnpack`: congruence under the unpack binder, as `D_XiProd`.
- No `D_ErrUnpack` is needed, because the scrutinee is a value.

All three are sound in the model by one `per_expand` step plus the fundamental lemma. Erasure sends
both sides of β and η to terms that are one realizer β-step apart.

**D_IdExtV still holds.** It stays a primitive rule. Its soundness (`Soundness.sound_IdExtV`) goes
through `LogicModel.agree` and `tRV_id`:
- `tRV_id` is true by definition at ∃ (§4).
- `agree` gains `ag_ex : AgV A -> AgV (TEx A)`. It is assembled from the existing `ag_allC`
  (quantification over Y̲, Z̲, S with CompRel), `ag_allV` (over Y, Z, R) and `ag_arr` (k applied to
  x), plus one new `srenv_wkC` lemma.

The informal reading "identity extension at ∃ follows from ∀ and η" is what the definition
encodes. Formally it is definitional in the model, not a derivation in the logic.

---

## 4. Realizer model at ∃ (`Model.v`, and `ScriptReplay/Model.v`)

A biorthogonal value relation. With `erc (unpack) = UApp (ULam _) _`, a continuation is a realizer
computation c to be applied to the contents:

```
exR F ρ v w := ∀ (P Q : CPER) S, csat P Q S -> closedR P Q S ->
  ∀ c d, contDom F P c -> contDom F Q d ->
    (∀ P' Q' R', vsat P' Q' R' -> ∀ x y, vdom (tPV F (pconsV P' ..)) x -> vdom (..Q'..) y ->
        tRV F (rconsV P' Q' R' ρ) x y -> S (UApp c x) (UApp d y)) ->
    S (UApp c v) (UApp d w)
exPER F η := exR F (diag η)        texV F : RTyV   (tPV := exPER, tRV := exR)
```

Here `contDom F P c` says that c is self-related at ∀X. F → P, matching the logic's quantifier over
the domain of k. Obligations:
- `tRV_id`: by definition.
- symmetry: via `cconv`/`vconv`, as in `allCC`.
- transitivity: run v~w at (P,P,P) with (c,c), then w~u at S with (c,d), then compose with
  `csat`. This is where `contDom` is needed.
- `tRV_sat`, `tRV_conv`, `tRV_ext`: same pattern as `tallC`.
- pack compatibility: instantiate the hypothesis at the witness's PER.
- unpack compatibility: take S := `tRC (semC B) ρ` (closed by `tRC_closed`) and c := the erased
  body. The domain comes from the fundamental lemma at the diagonal.

`semV (TEx A) := texV (semV A)`. `SemSubst` gains the ∃ case: renaming/substitution under one more
value binder, mechanical.

FPL Iris model (`FPLModel.iV`) and TTModel (`presentV`): `∃ (R : VR) v v', p = (pack v, pack v') ∗
⟦A⟧(R::δ)(v,v')`. These are Iris relations with no transitivity obligation, so the plain existential
is fine.

---

## 5. Risks: proofs that induct over types or terms

Mechanical (one new case per constructor; ∃ behaves like ×/∀):
`Syntax` (plV, pl_ren, vty_cty_ind), `Typing` (typed_ren, typed_subst), `OpSem`, `Safety`
(progress, preservation, canonical form: a closed value at ∃ is a pack), `Derived`, `Translate`
(tr_ren/tr_subst/tr_typed/W_typed), `Erase` and `ScriptReplay/Erase` (erase_ren/subst/sim, ntapp),
`SemSubst` ×2, `FPLSubst`, `FPLCompat`/`FPLSound` (new compat lemmas for pack/unpack),
`Ground/Translation`, `Bridge/Adapters`, `TTSubst`, `AdapterSubstitution`, `WrapperSubst`,
`ScriptReplay/CaseTypes` (type homomorphism), `Emission`, `Encoding` (unpack is a real step, not a
stutter), `RawTerms`, `Operational/Approximants`, `Pure/Errors`, `Pure/Factor`.

Contexts (three new constructors: hole in pack, hole in the unpack scrutinee, hole in the unpack
body under X then x): `CtxEquiv` (36 sites), `Bridge/ContextPath`, `Hoist`, `FreeSlots`,
`OpenCharacterization` (`open_term`/`close_term`; the unpack body pushes a type binder and then a
term binder, the same shape as ΛX. λx), `Pure/Contexts`.

Needs a new idea (expected):
1. `Model.v`/`ScriptReplay/Model.v`: `texV`, a ⊤⊤ *value* relation (§4). Every value type so far is
   given by its shape. The `ScriptReplay` copy has control operators (`ControlOps`,
   `ControlTyped`). Since S ranges over closed relations, which is what ControlTyped already
   relies on, I expect it to go through.
2. `LogicModel.v` ×2: `wkC`, `srenv_wkC`, `ag_ex`. `den_ren`/`den_subst` over `relV` gain a case
   with the new environment operation.
3. `Logic/Worlds/SourceTypes.v` (Kripke PERs of source types): ∃ needs the ⊤⊤ definition of (1)
   **over future worlds**: quantify over `next w u`, as the arrow case does, and keep
   `monotone`/`value_span`. This is the riskiest model case. `Staging`, `CastDepth`,
   `SourceClosure`, `Testing` and `Support` inherit it.
4. `Bridge/TTModel.v`/`TTCompat`/`TTBoundary`/`Reentry`: ∃ case in `presentV` and the adapter
   compatibility. Under (a) this is mechanical. Under (b)/(c) it is the dual of the ∀ allocation
   argument (new idea).
5. `Nominal/Replay.v`, `Logic/Pull/*`, `Logic/State/*`, `Kripke/Predicates.v`: syntax traversals
   (renaming of names, machines). New cases should be mechanical, because pack/unpack neither
   allocate nor match. I have not read these closely yet.

Statements: under (a) I expect no theorem statement in `Main.v`, `Boundary.v`, `Pure/Contexts.v`
or `Roadmap.v` to change. `separates_roundtrips` and `dictionary_equation_not_derivable` are proved
through the model, which stays sound.

---

## Decisions needed from you

1. Translation: settled. It is the notes' ∃X. U(Case X → F⟦A⟧), with F = `Derived.FTy` (§1′).
2. Annotations: `VPack` carries the ∃ body and `Unpack` its result type. **Approved.**
3. η for ∃ in commuting-conversion form (`D_EtaEx` above). **Approved.**
4. May I commit the current `src/Revive` tree as a baseline on branch `exists` and run
   `check.py Main` before Phase 1?

5. Wrapper polarity at ∃: single polarity, as at ∀. The package thunk discards the caller's σ and
   forces the contents with a fresh `new_X σ'`. **Decided.**
6. Check-ins: stop only for a new idea or a statement change, as the brief requires.

## Log

- Phase 0: wrote this note. No Rocq changes.
- Phase 0 revision: adopted the notes' ∃X. U(Case X → F⟦A⟧) (§1′); annotations now required.
