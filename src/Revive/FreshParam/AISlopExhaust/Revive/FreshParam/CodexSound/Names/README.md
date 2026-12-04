# The unequal-symbol premise

The open-sum β law in the prelim's equational-theory figure has a miss premise `c ≠ d`. Both variables may have type `Case Bool`. In Rocq the miss step requires different physical labels, as in `S_NoMatch` in [OpSem.v](../../OpSem.v).

In [Apart.v](Apart.v), the term under test opens `inj_d true` using `c`, returning true on a hit and false on a miss. A closing context can generate one name and supply it for both variables. The test returns true. Another closing context can supply independently generated names. The test then returns false. Both reductions hold from any initial physical store.

Moreover, the variables themselves are contextually distinguishable as open values. A closing context supplies two fresh names and compares the value it receives with the second name. The theorem `open_inequivalence_does_not_justify_miss` proves both open inequivalences. Thus interpreting `c ≠ d` by negating ordinary contextual equivalence at the open context gives an invalid rule. A semantics that asserts apartness at an assignment must establish distinct names at that assignment and preserve this when the world extends.

The existing native [FreshMatch.miss](../../Codexv2/Research/Parametric/FreshMatch.v) gives a positive form of the law. A key allocated after obtaining an open sum always misses the sum's tag, even when the miss branch uses the key. The original [runtime steps](../../OpSem.v) give both β rules on concrete labels.

From the repository root, with the project toolchain and the compiled `CtxEquiv` and `OblTests` modules available, run

```sh
rocq compile -Q src/Revive Revive src/Revive/FreshParam/CodexSound/Names/Apart.v
rocq check -silent -o -Q src/Revive Revive Revive.FreshParam.CodexSound.Names.Apart
```

## The relation carried by a key

Write $K_R(k,l)$ for the primitive relation at `Case` when payloads are related by $R$. FPL identity extension forces the following closed theorem for every value type $A$, relation $R$ on $A$, values $v,w:A$, observer $f:U(A\to\mathsf{Obs})$, and key $k:\mathsf{Case}\,A$:

$$
K_R(k,k)\ \land\ R(v,w)\quad\Longrightarrow\quad
(\mathsf{force}\ f)\,v =_{\mathsf{Obs}} (\mathsf{force}\ f)\,w .
$$

Keep $k$ and $f$ in scope. Define a polymorphic function that takes $X$, $c:\mathsf{Case}\,X$, and $x:X$. It tags $x$ with $c$, opens the packet with $k$, and passes the recovered $A$-value to $f$ on a hit. Identity extension relates the function to itself at $\forall X.\mathsf{Case}\,X\to X\to\mathsf{Obs}$. Instantiate both sides at $A$ and use $R$ for the logical relation. The premises allow the two calls with the same $k$, respectively on $v$ and $w$. Both opens hit. This gives the stated equation. [Read theorem in the native calculus](CasePayload.v.in)

There is a dual test. Fix a payload $a:A$. This time the function tags $a$ with the captured key $k$, opens the packet using its polymorphic argument $c:\mathsf{Case}\,X$, and passes the recovered $X$ to the observer supplied by the caller. Write $f\mathrel{R^\perp}g$ if $f(x)=_{\mathsf{Obs}}g(y)$ whenever $R(x,y)$, with forcing implicit. When $K_R(k,k)$ holds, the dual test gives $f(a)=_{\mathsf{Obs}}g(a)$ for every $a$ and every $f\mathrel{R^\perp}g$. This is the closed FPL theorem `Dual.diagonal_passes_tests`. [Write theorem in the native calculus](CasePayload.v.in)

The two observations characterize $R^{\perp\perp}$. Define $E(x,y)$ by agreement of $x,y$ under every single observer. The read theorem says $f\mathrel{R^\perp}f$ for every $f$. The write theorem says $R^{\perp\perp}(a,a)$ for every $a$. Together these are equivalent to $R^{\perp\perp}=E$ pointwise. If $R$ itself is closed under those tests, one gets $R=E$ pointwise. The proof of this last step explicitly takes the closure hypothesis. [Closure theorem](ObservationClosure.v)

For Booleans, let $R$ be the total relation and $f$ return its Boolean argument as the observation. Identity extension at `Case Bool` already gives $K_{=}(k,k)$. If changing the relation from equality to the total relation preserved that fact, the observer would equate `halt true` and `halt false`. The file derives this implication as a closed FPL formula and separately proves that ordinary FPL execution distinguishes the conclusions. The antecedent is an additional assumption. The prelim's notation leaves the behavior of the primitive relation under this change unspecified.

Run `python3 -B src/Revive/FreshParam/CodexSound/Names/check_payload.py` from the repository root. The driver checks both case-relation theorems, the observation-closure characterization, the aliasing test, and the main counterexample to the printed ground clause. It generates a temporary native calculus containing the 22 deduction rules used in these proofs. The case-relation argument uses the repaired ground clause equating computation thunks at `Obs`. The counterexample to the printed clause inserts the paper's clause explicitly.
