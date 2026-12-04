# Fresh application at a module boundary

A PL client expects an ordinary polymorphic function. A native FPL implementation can instead request a case symbol for the type at which it was called. Allocate the symbol when connecting those two interfaces.

A **key** is a case symbol c : Case A. The symbol tags an A inside OSum. Testing a packet with c succeeds exactly when its tag is c. Many distinct symbols can have type Case A. A **keyed** universal expects its caller to supply a symbol along with the chosen type. An **adapter** is an FPL term converting between the ordinary and keyed interfaces. **Linking** fills free program variables with implementations. **Publishing** applies the adapters that let an ordinary module accept inputs and return results at its public FPL types.

### From a PL proof to an FPL client

1. Start with a PL derivation D of thunk M = thunk N under program variables Γ, with no logical assumptions.
2. Translate D rule by rule at the ordinary interface. For the open export theorem, first abstract the variables Γ on both sides. The separate linking theorem also permits filling them with specified native imports.
3. Export both modules through the same typed FPL client. Leibniz substitution gives a native logical equation between the exports.
4. Independently, D gives contextual equivalence at the ordinary interface. Contextual congruence carries it through the export client. Each export agrees observationally with its paper wrapper, so every closing FPL context agrees on W(hat M) and W(hat N).

The second use of D in step 4 matters because the full archived target calculus has no general soundness theorem. [Combined proof](NativeProof/Publication.v.joint)

## 1. The binder

| Object | Definition |
|---|---|
| Ordinary interface | ∀X.B(X) |
| Keyed implementation | f : ∀X.Case X → B(X) |
| Local introduction | Λν X(c).m ≔ ΛX.new_X c.m |
| Import | seal(f) ≔ Λν X(c).f[X] c |
| Application | seal(f)[A] ↦ new_A c.f[A] c |

The last line is one ordinary FPL β step, with capture-avoiding weakening implicit in the notation. Its right side is exactly the prelim's fresh application. A native implementation can store, compare or export its key. A new call gets a new key, even at the same type. In this design ordinary PL client code, including its type abstractions and type applications, is included literally. See [Local.v](Parametric/Local.v) and [the one-call and two-call tests](Parametric/LocalExamples.v).

There is a mathematical characterization at a single binder. Let e(m) ≔ ΛX.λc.m[X] and r(f) ≔ seal(f). Then r(e(m)) = m and e∘r is idempotent, by native equational proofs. Every observation of keyed programs that respects these equations and is invariant under e∘r factors uniquely through r on well-typed programs. The body type B can be any native computation type. See [LocalInterface.universal_property](Parametric/LocalInterface.v).

### Example: opening an existential

A package hides a type A and exports fields a : V(A). A native client k can request a case symbol for the hidden type. Give it a new symbol when the package is opened:

```text
∃ν X.V(X)   ≔ ∀Q. U(∀X.Case X → V(X) → Q) → Q
packν(A,a)  ≔ ΛQ.λk. (fresh_app (force k) A) a
```

**Native representation independence.** Suppose two implementations at A and C have related fields at V(R), for a representation relation R. More precisely, each direction of contextual approximation must supply such a relation for each pair of related closing environments. Then their packages are contextually equivalent against every ordinary FPL client. The proof chooses R at fresh application and invokes the client's native fundamental theorem. It uses no script. See [Existential.representation_independence](Target/Existential.v).

**Starting from a PL proof.** Let pack(A,a) be the original PL Church package. Publishing any ordinary package p to a keyed client k means running p[Q] with thunk(seal(force k)) as its continuation. On constructors, the native equational logic proves publish(pack(A,a)) = packν(A,a). Thus the following uses precisely the PL equality derivation one would ordinarily give for representation independence:

```text
Γ ⊢PL thunk(pack(A,a)) = thunk(pack(C,b))
────────────────────────────────────────────
Γ ⊢FPL packν(A,a) ≅ctx packν(C,b) : ∃ν X.V(X)
```

Here Γ, V, A and C are source contexts or types and a,b are well-typed source fields. This direction uses general PL equality soundness, including the earlier script-based adequacy theorem. The independent native proof above also applies to fields written directly in FPL. See [ExistentialClient.publish_call](Consequence/ExistentialClient.v) and [ExistentialCoherence.source_representation_independence](Consequence/ExistentialCoherence.v).

For V(X) = X × U(X → Obs), one implementation stores true and reads its argument, and the other stores (true,false) and reads the first projection. Relate a Boolean to a pair when it agrees with the first projection. The packages are contextually equivalent. Replacing fresh application by passing previously allocated case symbols breaks this example. A single well-typed client compares its supplied key with the tag of a captured Boolean packet. With saved symbols its two runs return true and false. With fresh symbols the same two runs both return false. See [the implementations](Target/Existential.v) and [the distinguishing context and its four runs](Target/ExistentialControl.v).

## 2. The proof translation

Let Γ and Δ be source program and predicate contexts, H a list of assumptions, and φ a proposition. Let σ supply values for Γ in an arbitrary native FPL context Ω. Before linking, the source and target judgments share the same Rocq program operands. Linking then substitutes the supplied native values for the free source variables.

```text
Γ ; Δ ; H ⊢PL φ
──────────────────────────────
Ω ; Δ ; H[σ] ⊢FPL φ[σ]
```

The source is the repository’s PLLogic.v. Its treatment of recursion uses the roadmap’s pointedness and admissibility guard on computation relations. The FPL target is the steps 1–7 archive. The theorem assumes a well-formed end sequent. Each logical constructor maps to its FPL counterpart. At an ordinary source universal, the binder remains ordinary. Substitution acts on the entire sequent, including higher-order assumptions. A keyed native implementation can supply a value of ordinary polymorphic type by sealing it. The source derivation may use any source rule, including identity extension and fixpoint induction. A projection takes care of extraneous native type annotations that the shared source grammar permits inside a derivation. It fixes all well-formed source endpoints. [Native proof](NativeProof/Current.v.joint) · [Substitution and the full sequent theorem](NativeProof/Certified.v.joint)

A whole sequent can also be stated with its free inputs at the public types tr Γ. For a public input z : tr A and a private input x : A, let G_A(z,x) be the native equation that importing z and returning the result equals returning x. Read a hypothesis or conclusion φ at public inputs z as ∀x. G_Γ(z,x) ⇒ φ(x), with one guard per input. A rule uses the same x in its premises and its conclusion. The inner translation commutes with each logical constructor. At the public interface the input quantifier surrounds the entire formula, including an implication. Modus ponens still holds there by using both public premises at the same ordinary input. PublicSequents.public_modus_ponens checks this directly. In native FPL this operation preserves derivability for every well-formed source sequent. The input adapter returns a witness for every closed typed runtime input in every physical heap by heap-preserving steps. Two witnesses related to the same input by the observational graph are contextually equivalent as values. For an extensional predicate and a product value with its components exposed, reading the predicate through the graph is equivalent to applying it to the converted value. [Public sequents and runtime witnesses](NativeProof/PublicSequents.v.joint)

## 3. Exporting an equation

Suppose Γ ⊢PL thunk M = thunk N at U B. Close the free value variables of M and N by lambda abstraction. An FPL client imports one such closure, converts the public arguments to the ordinary interface, applies the closure and converts the result back. Write publish(M) for applying this client to the closure of M and then supplying the public variables.

```text
tr Γ ⊢FPL thunk(publish(M)) = thunk(publish(N)) : U(tr B)
tr Γ ⊢FPL publish(M) ≅ctx publish(N) : tr B
tr Γ ⊢FPL publish(M) ≅ctx WΓ,B(hat M) : tr B
```

The first line follows by Leibniz substitution in the native logic. The second uses a separate observational proof. The third holds for each well-typed source term individually, including open terms and higher-order types. Together the last two lines recover the paper's precise observational endpoints. The public client contains the input and output adapters. The module body is ordinary source code. [Object equality and contextual equivalence](NativeProof/Publication.v.joint) · [Comparison with the prelim's wrapper](Consequence/ModuleBoundary.v)

For the existential in §1, the native proof concludes with equality of the two concrete fresh packages themselves. A short sequence of β reductions identifies the exported source constructor with the constructor that freshly calls its client. The Boolean-versus-pair example combines the original PL derivation with an independent native, script-free proof of contextual equivalence. [Generative package theorem](NativeProof/Packages.v.joint)

### Why the observational proof is separate

The archived unary FPL calculus proves the closed equation halt true = halt false. It even proves that all thunks of a given type are equal. Its unrestricted unary admissibility rule allows a constantly false equation as an induction predicate. Fixpoint induction then yields the false equation itself. The empty FPL context distinguishes the programs. The archived rule is part of the later formalization of recursion. §§4–5 of the prelim introduce no such rule. [Checked counterexample](Fibres/UnaryArchive.v.in)

The proof translation also checks in a fragment obtained by deleting every nominal program law and every auxiliary unary admissibility rule from that archive. In particular the translation can show that applying the same export client to two equal modules preserves equality without invoking Drop. Proving the single-binder retraction, where a module ignores its newly supplied symbol, uses Drop to erase that allocation. [Local retraction](Parametric/LocalInterface.v) · [Fragment build](NativeProof/check.py)

A smaller fragment also requires PL types and PL-typed operands at every use of identity extension. The entire proof translation and publication theorem still check. For every well-formed PL sequent, derivability in this target of its literal inclusion is equivalent to derivability in PL. The retraction proving the reverse implication interprets allocation as error. It rules out a proof of `halt true = halt false` in the fragment. Combining this result with literal operational transfer gives contextual equivalence in FPL for any fragment proof of an equation between well-typed PL programs. Operational validity for arbitrary native equations remains open. A separate theorem reduces operational adequacy for PL-derived published equations to literal adequacy for PL-provable equations with empty value context. [Deductive conservativity](NativeProof/Retraction/Conservativity.v.in) · [Operational corollary](NativeProof/Retraction/Endpoint.v.in) · [Closed-equation reduction](NativeProof/ClosedAdequacy.v)

The independent observational proof sends the same source derivation to an auxiliary assertion calculus U. U treats allocation abstractly and compiles open-sum injection and inspection to operations supplied by the allocator. To prove soundness for equations, interpret the resulting PL terms in a model whose evaluator takes a finite bitstring $s$. Write $T_s(P,o)$ when the evaluator runs the encoding of $P$ on $s$ and observes $o$. The bitstring is an input to the model's binary choice operation. [Auxiliary logic](Consequence/RawLogic.v) · [Interpretation of equations](Consequence/Certificate.v)

Two facts connect this model with execution. First, PL soundness and compatibility with every closing FPL context $C$ give $T_s(C[M],o)\iff T_s(C[N],o)$ for **every** bitstring $s$. Second, an operational theorem gives $P\Downarrow o\iff\exists s.\;\mathsf{Legal}(s)\land T_s(P,o)$ for each closed, well-typed FPL computation at observation type. Legality depends only on the script. A witness for $C[M]$ therefore works for $C[N]$, and conversely. This proves contextual equivalence at the ordinary interface. Step 4 above carries it through the wrapper. [Same-script comparison and operational adequacy](../Abstraction/Conservativity/Link.v.in)

One condition on a direct native proof is already visible on the Church generator. At related heaps, allocate one fresh case symbol in each run and register the pair with the chosen relation on payloads. If the two continuations are related there, the two allocating computations should be related in the original heaps. The generator proof is one application of this condition. A relation defined by paired typed strict evaluation stacks satisfies it. This class supports ordinary arrows, both universal types, and fixpoint induction. [Native computation relations](NativeObligation/StableRelations.v) · [Type constructors](NativeObligation/Instances.v). Ordinary closure under fixpoint induction alone permits a client that tests one call against two calls. [Private allocation](NativeObligation/Private.v) · [Fixpoint counterexample](NativeObligation/ProbeFix.v)

## 4. Where freshness matters

Let d : Case Bool be an old key. The prelim's eqB compares its supplied key against the tag of inj_d true. Giving it d succeeds. At its full polymorphic interface, seal(eqB) is contextually equivalent to ΛX.halt false, even with d free. More generally, under new_A c, a match with c against a sum already obtained in the enclosing context takes the miss branch. That branch may still use or return c. The native type-world proof uses disjoint registered names. See [Captured.v](Parametric/Captured.v) and [FreshMatch.v](Parametric/FreshMatch.v).

There is also a direct native free theorem. Take any native f : ∀X.Case X → V(X) → B(X). Instantiate f twice, freshly, at A and C. Choose a relation R for X. If the two arguments are related at V(R), the calls are related at B(R), with the enclosing substitutions related. For V(X)=X and a result B independent of X, choose the total relation. The two calls are contextually equivalent for **any** well-typed payloads, even of different types. This proof uses the native fundamental theorem and registers the fresh pair at the chosen R. It is independent of the script model. See [GenericPayload.v](Target/GenericPayload.v).

## 5. The remaining distinction

U proves equations valid uniformly in its abstract allocator. Its type allows an allocator that raises an error. Consequently U cannot prove even new_Bool c.halt true = halt true, a valid equation for actual FPL. Once the native allocator is installed, the equational judgment admits such native laws and remains closed under every FPL program context. Substitution of these equations under arbitrary U predicates would be unsound. One separating predicate asks whether its argument equals thunk(halt true) in U. See [PublicInterface.v](Consequence/PublicInterface.v), [RawObstruction.v](Consequence/RawObstruction.v) and [the direct test of the replay interpretation](Consequence/ReplayGarbage.v).

A separate higher-order calculus permits a proof to choose natively equal representatives. It supports native freshness at an assertion as well as source proof translation. The price is observable in the formalism itself. Two marks displaying the same reflexive equation can differ in derivability if they make inconsistent choices at the two occurrences. Thus this approach gives a different theorem. See [Main.v](Consequence/Main.v), [LocalReasoning.v](Consequence/LocalReasoning.v) and [Incoherence.v](Obstructions/Generator/Incoherence.v).

The syntactic translation in §2 has a native proof for every source rule. A sound replacement for the archived higher-order rules, covering the intended relational quantifiers and identity extension at all types, remains open. At the ordinary closed type ∀X.X → Obs, the existing native program relation in both directions is exactly contextual equivalence. [Typed observers](Worlds/NativeEquality.v) · [The polymorphic ground-result case](Worlds/NativeProbe.v). One precise obligation is to validate the generic import at every negative polymorphic type in a sound native target theory, while interpreting the source computation-relation and identity-extension rules. Direct proofs in the modified binary calculus cover explicit type classes. The source directions, extra rules and status of that calculus's own soundness are recorded in [Target/README.md](Target/README.md).

For ordinary higher-order logic at fixed program interfaces, a predicate can instead be required to respect equality after import. Such a predicate factors through the public interface. Quantification ranges over extensional functions and predicates at these interfaces. A derivation translates rule by rule, using the wrapped transfer theorem at source program-equation leaves. The missing cases on this route are the prelim's logical quantifiers over types and its admissibility predicate. See [KeylessDeduction.v](Boundary/KeylessDeduction.v) and [Boundary/README.md](Boundary/README.md).

## Reproduction

For the proof translation, public adapter and concrete representation-independence example, run the native proof driver from the repository root.

```sh
JOBS=4 python3 -B src/Revive/FreshParam/Codexv2/Research/NativeProof/check.py --kernel-check
```

Add `--shared-rules` to check after deleting the archived nominal and unary admissibility rules. Use `--source-identity` to also restrict both identity-extension rules to PL types and PL-typed operands. Each fragment build includes its deductive conservativity and ground consistency theorems. For the full development run

```sh
JOBS=4 src/Revive/FreshParam/Codexv2/Research/check.sh --kernel-check
```

The command checks the full and shared-rule native calculi, the separate unmodified unary-archive counterexample and the two standard versions of the binary proof experiment from sources in temporary trees, then checks the proof objects. The frozen archive experiments use the FROZENSTORAGE references named in the original request. AUTOSUBST and FROZENSTORAGE can override their default locations. The higher-order case analysis and abandoned normalization attempt are documented in [Checkpoints.md](Checkpoints.md).
