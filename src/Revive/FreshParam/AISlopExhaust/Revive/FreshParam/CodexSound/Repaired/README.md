# A closed counterexample to FPL identity extension

Even after repairing the interpretation of observations to ground equality, FPL proves

$$
\varnothing;\varnothing\mid\varnothing\ \vdash_{\mathrm{FPL}}\mathsf{halt}\;\mathsf{true} =_{\mathrm{Obs}} \mathsf{halt}\;\mathsf{false}.
$$

The empty FPL program context distinguishes these two computations. This refutes soundness of closed equations, hence also general sequent soundness, for the repaired logic. The derivation uses two instances of the reflexive direction of **value** identity extension from §4 of the prelim. Both types satisfy the archive's restriction excluding open sums from the interface. [Closed derivation and contextual inequivalence](Audit/GroundContradiction.v.in) · [Prelim axiom and relational clauses](</home/ericbond/dev/umich/research/Fresh-Parametricity/notes/Fresh Parametricity/fresh-param.tex:1113>)

## Two programs

Write $\mathbb B$ for Booleans. A key of type $\mathsf{Case}\,A$ seals a value of type $A$ into an open sum. Opening the packet with the same key recovers the value.

* **Reader.** Given $a:\mathsf{Case}\,\mathbb B$, define $r_a : \forall X.\,\mathsf{Case}\,X\to X\to\mathrm{Obs}$. The application $r_a[X]\;c\;x$ seals $x$ with $c$ and opens the packet with $a$. On a hit it halts with the recovered Boolean. On a miss it halts with false. In particular, $r_a[\mathbb B]\;a\;b=\mathsf{halt}\;b$. The captured-key comparison is the operation in the prelim's $eq_{\sigma_{\mathbb B}}$ example. [Reader](Audit/ReaderRule.v.in) · [Prelim example](</home/ericbond/dev/umich/research/Fresh-Parametricity/notes/Fresh Parametricity/fresh-param.tex:737>)
* **Generator.** Define $g : \forall X.\,U(\mathsf{Case}\,X\to\mathrm{Obs})\to\mathrm{Obs}$. The application $g[X]\;k$ allocates a fresh key $c:\mathsf{Case}\,X$ and runs $(\mathsf{force}\,k)\,c$. Let $k_b=\mathsf{thunk}(\lambda c.\mathsf{halt}\;b)$. Thus $g[\mathbb B]\;k_b$ halts with $b$. [Generator and callbacks](Relations/GeneratorRule.v.in) · [Ordinary executions](Audit/OperationalGap.v.in)

The prelim presents $\mathsf{new}_X$ at Church type $F(\mathsf{Case}\,X)$. Its generator can be written $\Lambda X.\lambda k.(\mathsf{new}_X[\mathrm{Obs}])\,k$. For each of these callbacks, this term and the repository's scoped implementation reduce to the identical allocation with the identical continuation. [Typed correspondence](Relations/PaperNew.v)

## Derivation

Instantiate value-type polymorphism at $(\mathbb B,\mathbb B,R)$, where $R(x,y)$ holds for every Boolean pair. This relation is a well-formed logical predicate, definable as $\lambda x\,y.\,\mathsf{true}=\mathsf{true}$. Write $K(c,d)$ for the primitive case relation at this payload relation. Its definition is immaterial.

1. Work with variables $c,d:\mathsf{Case}\,\mathbb B$ and assume $K(c,d)$. Identity extension makes $\mathsf{thunk}\,r_c$ related to itself. The **same free variable $c$ is captured on both sides**. Instantiate once with $(\mathsf{true},\mathsf{true})\in R$ and once with $(\mathsf{false},\mathsf{true})\in R$. Abbreviating $r_c[\mathbb B]$ by $r$, the rules derive

   $$
   \mathsf{halt}\;\mathsf{true}=r\;c\;\mathsf{true}=r\;d\;\mathsf{true},
   \qquad
   \mathsf{halt}\;\mathsf{false}=r\;c\;\mathsf{false}=r\;d\;\mathsf{true}.
   $$

   The two right-hand sides are literally the same program. Consequently $K(c,d)\Rightarrow \mathsf{halt}\;\mathsf{true}=\mathsf{halt}\;\mathsf{false}$. Only same-key opening was used. [Reader derivation](Audit/ReaderRule.v.in) · [First identity-extension instance](Audit/KeyCollapse.v.in)

2. The arrow clause says $k_{\mathsf{true}}$ and $k_{\mathsf{false}}$ are related precisely when, for every $c,d$ satisfying $K(c,d)$, their results are related. Their results are the two Boolean halts. Step 1 proves exactly the required implication. [Callback derivation](Relations/GeneratorRule.v.in)

3. Identity extension makes $\mathsf{thunk}\,g$ related to itself. Apply it to those related callbacks. The conclusion is a closed FPL equation between $g[\mathbb B]\;k_{\mathsf{true}}$ and $g[\mathbb B]\;k_{\mathsf{false}}$. Running them gives true and false. **This already refutes soundness without any logical law for allocation.** Congruence under allocation and the prelim's Drop equation also give the literal equation between halts at the top of this page. [Second identity-extension instance](Relations/Allocation.v.in) · [Refutation before Drop](Audit/OperationalGap.v.in) · [Prelim Drop](</home/ericbond/dev/umich/research/Fresh-Parametricity/notes/Fresh Parametricity/fresh-param.tex:636>)

### Where the rule fails

The ordinary object-language formula $\forall u:U B.\,\mathcal V[U B]_{eq}(u,u)$ allows instantiation with a reader *constructed from the left key* in the callback proof. Requiring the axiom itself to be a closed sentence still allows that instantiation. Deleting every identity-extension constructor and assuming just that sentence at the two displayed types reproduces the false equational consequence. The proof uses ordinary typed quantifier elimination. [Derivation from two closed sentences](Assumptions.v.in)

Independently of the deduction rules, the same two programs refute a semantic interpretation with an arbitrary world-indexed key relation $K(w,c,d)$ in which the reader has one shared assignment for its captured key. Even one-directional preservation of Boolean halts suffices. [Operational impossibility theorem](OneWorld.v)

A binary judgment can demand related assignments for every captured variable. For a captured Boolean key the assignments $a_L,a_R$ must form a pair carrying **Boolean equality**. For the argument $c,d$ the model records the chosen payload relation $R$. If $c=a_L$, the two obligations force the same partner and agreement of the saved predicates. The total relation and Boolean equality disagree on $(\mathsf{true},\mathsf{false})$. This prevents precisely the substitution in step 1. Rocq verifies both programs under this discipline, as well as contextual adequacy at $\forall X.B$ in a context with a public Boolean key. General soundness of a redesigned deductive calculus would require formulating its sequent and substitution rules and proving their validity. [Reader, generator and failed substitution](Keyed/PairedScope.v) · [Agreement of saved predicates](Relations/PayloadScope.v) · [Scoped universal rule and adequacy](Keyed/PairedUniversal.v)

The existing native fundamental theorem supplies a candidate replacement for reflexive identity extension. For every typed FPL computation $\Gamma\vdash M:B$, every type-relation assignment $\rho$, and every pair of closing substitutions $\gamma_L,\gamma_R$,

$$
\mathcal V[\Gamma]_\rho(\gamma_L,\gamma_R)
\;\Longrightarrow\;
\mathcal C[B]_\rho(M[\gamma_L],M[\gamma_R]).
$$

Every occurrence of $x$ on the left receives $\gamma_L(x)$, and every occurrence on the right receives $\gamma_R(x)$. The premise specifies how these values must be related. This theorem is proved for the native typing rules. Internalizing it in a deductive system would require its quantifier rules to preserve that premise. [Fundamental theorem](../../Codex/Bridge/TTSound.v) · [Meaning of the open judgment](../../Codex/Bridge/TTCompat.v)

The earlier wrapped transfer theorem starts with a **PL** derivation and concludes native FPL contextual equivalence. Its proof is independent of the FPL identity-extension axiom refuted here. [Wrapped transfer](../../Codex/Abstraction/Conservativity/Transfer.v.in)

## Reproduction

From the repository root, check the object derivations and the native semantic results with

```sh
JOBS=4 python3 -B src/Revive/FreshParam/CodexSound/Repaired/Audit/check.py
JOBS=4 python3 -B src/Revive/FreshParam/CodexSound/check.py
```

The first command uses fresh source trees for four checks. It checks the sequent from the two explicit sentences with every identity-extension rule deleted, the closed counterexample with all allocation laws deleted, the literal halt equation in a 19-rule fragment, and both counterexamples against the verbatim archived FPL rules. The second command checks the native machine and Iris theorems. The archive driver takes `FROZENSTORAGE` and `AUTOSUBST` overrides and defaults to the paths used in this checkout. Both drivers run the Rocq kernel checker. [Archive driver](Audit/check.py) · [Native driver](../check.py)

On 2026-11-23 both commands completed successfully. All four archive checks passed, and the native check rebuilt 14 target modules from 76 Rocq sources. The kernel reports listed no additional axioms or unsafe fixpoints.
