# From PL equality to FPL contextual equivalence

[Literal.v](Literal.v) proves the following implication at every PL computation
type `B` in every PL term environment `Γ`.

```text
Γ ⊢PL M : B      Γ ⊢PL N : B      Γ ; ∅ ; ∅ ⊩ M = N : B
─────────────────────────────────────────────────────────
                       Γ ⊢FPL M ≅ N : B
```

`literal` is the theorem above. The quantifier in `≅` ranges over every
well-typed closing FPL context. On plugging either term, the context can
observe the same outcomes (true, false, and error). `wrapped` gives the
published interface in [Main.v](Main.v), with `WG Γ B (trc M)` and `WG Γ B (trc N)` at
`trC B` in `map trV Γ`. For values, `literal_values` uses FPL's definition
of contextual equivalence via `ret`. The theorem `wrapped_values` applies
the boundary adapters to the two return computations.

The term and type variables may remain open. The equations have no
undischarged formula hypotheses. A derivation may also have free logical
parameters of any PL-formed logical type. To discharge them, universally
close the derivation over each parameter and instantiate it with the
constant true predicate.
The object-language terms are independent of those parameters.
[LogicParameters.v](LogicParameters.v)

| Result | Premise | FPL clients covered |
| --- | --- | --- |
| [Literal transfer](Literal.v), with [wrapped corollary](Main.v) | Equality derived in PL | Every well-typed closing client. A successful comparison can replay the allocation. |
| [Single-pass transfer](Direct/Schemas/Grounded.v) | The same PL derivation | Clients whose allocation annotations become closed PL types when ambient variables are instantiated. [Placement](Direct/Placement.v) also handles some allocations under local type binders. |
| [Native Kripke model](Model/SchemaContexts.v) | The binary semantic relation at the PL interface | Clients allocating at closed FPL types, including types containing `Case` and `OSum`. |

## The proof

Fix a derivation of `Γ ⊢ M = N : B`, a closing FPL context `K`, and a ground
outcome `o`. Write `I(t)` for the realizer that interprets an FPL term `t`.
There is a single observer `R` for which the following calculation holds.

```text
K[M] ⇓ o   iff   R accepts I(K[M]) with o
           iff   R accepts I(K[N]) with o
           iff   K[N] ⇓ o
```

The outer equivalences are about one closed FPL program at a time. The
middle equivalence uses the PL derivation. The same `R` works on both
sides, even when the two native executions take different paths.
`transfer_context` states this argument for any adequate implementation
of allocation. [Target/Observational.v](Target/Observational.v)

**1. Soundness of PL for interactive tests.** A test consists of a
transition system, its initial state and a requested answer. It may take
private steps and exchange messages with the program. Two computations
are observationally equal when they pass the same tests. Use this equality
in the double-orthogonality construction on continuations. The PL model
needs three operational laws. Pure reduction preserves acceptance, the
zeroth recursion approximant gives no answer, and a fixpoint gives an
answer exactly when some finite approximant does. A terminating joint run
has a finite transcript, which allows the unwinding proof to establish
these laws for all such tests. [Source/Observations.v](Source/Observations.v) ·
[Interaction/Protocol.v](Interaction/Protocol.v) · [Interaction/Unwinding.v](Interaction/Unwinding.v)

At a polymorphic value binder the relational interpretation quantifies
over two partial equivalence relations and a relation respecting both. At
a computation binder the relation must also be closed under the tests of
its two domains. The equality of a PL type is its relational interpretation
in the diagonal environment. This validates identity extension at the PL
interface. `equation_in_model` then turns the given derivation into a
relation between the erasures of `M` and `N` under related substitutions.
[Source/Types.v](Source/Types.v) · [Source/Soundness.v](Source/Soundness.v)

**2. Compatibility of FPL contexts.** Fix the common representation `W`
used by a sender and a receiver. At a translated payload type `A`, put

```text
Case A  ↦  U(A → F W) × U(W → Opt A)
OSum    ↦  U(F W)
```

`Opt A` is the computation that chooses between a success continuation
expecting `A` and a failure continuation. An injection suspends the
sender. Inspection invokes it and passes the result to the receiver. The
only premise about `new` in the context induction is that each allocation
produces a pair of methods of the displayed type. The ordinary PL type
formers preserve the relation. At the hole both the type translation and
the term erasure agree with the original PL interpretation. This proves the
middle equivalence for every protocol and every typed FPL context, including
a context that instantiates a PL type variable with `OSum`. [Target/Language.v](Target/Language.v) ·
[Target/Compatibility.v](Target/Compatibility.v)

**3. Adequacy of the allocator for all payload types.** Suppose the sender
holds `x : X` and the receiver accepts `y : Y`. A successful comparison in
FPL says that their methods came from the same allocation. The interpreter
uses this fact by returning control to the invocation that created the key.
There it can retain `x` in a thunk of its original type, or retain the
continuation that expects the payload. It re-executes the client from that
invocation to obtain the opposite party. The observer records the allocation,
which party was saved, and which inspection is being completed. This lets it
check the match without inspecting `x` or applying a cast. A miss requires
two distinct logical keys. [Interaction/Dictionary.v](Interaction/Dictionary.v) ·
[Rendezvous/Runtime.v](Rendezvous/Runtime.v)

The allocator code is a PL term with six free variables for control,
choice, label supply, and the three event marks. The interactive model
provides realizers for those variables. This is the environment in which
the two methods receive their PL types.
[Interaction/Model.v](Interaction/Model.v) · [Interaction/Dictionary.v](Interaction/Dictionary.v)

`ordinary_observation` establishes the two outer equivalences. Applying
it to every closing context and ground answer gives `literal`. Congruence
of the boundary adapters and the existing theorem for each wrapped term
give `wrapped`. [Rendezvous/Simulation.v](Rendezvous/Simulation.v) ·
[Literal.v](Literal.v) · [Boundary.v](Boundary.v) · [Main.v](Main.v)

### Why a replay terminates and preserves the answer

Fix a terminating native run. An occurrence of a key in a later term has
an origin. An ordinary reduction may copy or discard occurrences. Allocation
introduces a new key. At a successful inspection the continuation is filled
with the payload, so each occurrence in the resulting term comes either from
the continuation or from the payload.

Choose one occurrence at the destination. If it descends from an
occurrence at the starting point, the routing lemma `cover` preserves
that ancestor’s physical identifier. At a match, save whichever side
supplies the designated occurrence. Restart at the matching key's allocation and designate the
occurrence of that key on the *other* side of the match. The recursive call
ends just before the match. Its endpoint is strictly earlier than the
successor the induction is proving. It returns the second side carrying the
identifier of the saved one. The two can now be joined at their shared
type. This argument applies even if the payload contains functions or
younger keys. The checked consequence used by the main proof is
`observation_iff_schedule`. [Routing.v](../codexClean/Logic/Pull/Routing.v) ·
[Completeness.v](../codexClean/Logic/Pull/Completeness.v)

For the converse, project each state of the auxiliary machine onto
its public data. These include the current inspection number, the size of
the logical heap, and the records of allocations and saved methods. A
completed round decodes to a permitted action. If the compiled program
participates in that round on a successful run, `read_one` reconstructs an
auxiliary step after ordinary reductions. Conversely, each actual auxiliary
step has an enabled round. Induction on the interaction reconstructs a
finite auxiliary run.
Erasing its extra identifiers and re-executions recovers an ordinary FPL
observation. The observer may choose freely between its enabled actions.
An execution that gets stuck cannot witness an answer.
[Rendezvous/Simulation.v](Rendezvous/Simulation.v)

Two small native terms distinguish the choices in this proof.

- Allocate a Boolean key, inject true, and inspect with that same key.
  Saving either side works. Claiming a mismatch is rejected.
  [Examples/Tag.v](Examples/Tag.v)
- Allocate a key for Boolean keys and a key for Booleans. Use the first to
  package and recover the second. Inject true with the recovered key and
  inspect with the original one. The native program returns true in four
  steps. `plan_for` computes a successful nested test from those four
  steps. Every successful nested test for this example saves a payload
  somewhere and a continuation somewhere. [Examples/TwoKeys.v](Examples/TwoKeys.v)

The interpretation of the PL rules is adapted from the parent
`FreshParam` realizer model. The operational proof reuses the
`codexClean` equivalence between finite FPL observations and runs of its
auxiliary machine. The new simulation identifies those runs exactly with
interactions of the typed allocator and its observer. The wrapped theorem uses the
existing `Bridge/OpenAdapters.wrapped_is_open_boundary`. The main theorem
has no dependency on the old `codexClean.Main`.

The December 1 Obsidian status note asks whether fixed answers to name
comparisons could turn each wrapped FPL observation into a family of PL
tests. The sister theorem `dictionary_observer_has_no_PL_tests` rules out
that factorization for the wrapped dictionary client.
At the literal interface, `Examples/LiteralBoundary.v` exhibits a native
client with just one allocation site, `new X` under `ΛX`. It returns true
on one program and false on another, although the two programs are PL
contextually equivalent. Consequently even an arbitrary union of tests
invariant under PL contextual equivalence cannot express that client's
true observation. The middle equivalence above uses *derivability* in a
model with interactive tests. [Examples/LiteralBoundary.v](Examples/LiteralBoundary.v) ·
[Wrapped counterexample](../codexClean/Boundary.v)

Passing pure state explicitly also has a precise limitation. A PL client
can save the initial state and allocate twice from it, once at an abstract
`X` and once at `Bool`. If a single polymorphic allocator into a common
wire type could round-trip both Booleans, this client would distinguish
two values of `X`. The result quantifies over the state type, wire type,
allocator and initial state. [Examples/StatePassing.v](Examples/StatePassing.v)

## A single-pass interpreter

A second implementation executes each native inspection once. The runtime
asks for the next unused key at allocation. At inspection it presents the
two keys to the observer. The observer compares them and the runtime
passes the original payload directly on a match. For every *closed* FPL
program at `Obs`, termination with outcome `o` is equivalent to acceptance
by this deterministic observer, started with zero as the next key. This operational
result covers arbitrary programs and payloads.
[Direct/Evaluation.v](Direct/Evaluation.v)

There is a second proof of transfer for every context whose allocation
annotations are closed PL value types. Collect those finitely many types
from the syntax of `K`. Their Church-encoded sum can store a payload of
any listed type. For each allocation site, the encoder injects into the
corresponding summand and the decoder projects from it. When two keys
match, both came from the same allocation and the projection returns the
original payload. The direct interpreter with this representation satisfies
`transfer_context`. The context can keep arbitrarily many keys alive,
instantiate polymorphic code and invoke higher-order payloads. The
restriction applies to the annotations at `new`. [Direct/Schemas/Transfer.v](Direct/Schemas/Transfer.v) ·
[Direct/Schemas/Rows.v](Direct/Schemas/Rows.v) · [Two live payload types](Direct/Schemas/Examples.v)

This proof also applies if the free variables of a payload annotation
come from the ambient type environment. Instantiate those variables by
`Bool` and `Obs`, lifting the substitution under every binder in the
context. If the resulting annotations are closed PL types, the row
argument goes through and transfers the original equation.
`qualifies` decides the condition. A checked example allocates a key
carrying a function of type `U(X → Obs)` for ambient `X`.
[Direct/Schemas/Grounded.v](Direct/Schemas/Grounded.v)

There is a sharp limit to this particular representation. Choose any
wire type `W` outside `ΛX`. Suppose an encoder and partial decoder type
check between `X` and that wire, and decoding an encoded value returns
the original payload by pure reduction. Instantiate the decoder at
`Bool` and feed it the encoding of an abstract input. This would let
a typed computation distinguish inputs identified by the total relation
at `X`. The theorem `no_abstract_codec` rules out such a pair for every
choice of `W`. For the literal dictionary counterexample above,
`qualifies client` computes to false. The direct evaluator still produces
the correct true and false answers on its two closed runs. The missing
step is typing the polymorphic provider uniformly for the PL model.
[Direct/Schemas/Abstract.v](Direct/Schemas/Abstract.v) ·
[Examples/LiteralBoundary.v](Examples/LiteralBoundary.v)

Using that interpreter to transfer a PL equation also requires showing that
the context respects the PL interpretation of its hole. `placement_transfer`
proves this for contexts in which a common payload representation can be
chosen at each subterm. The representation can change where the live
interface allows the change. The example carries a suspended function with
its key across a polymorphic boundary, then invokes the recovered function.
The general theorem in [Main.v](Main.v) uses the replay argument above.
[Direct/Placement.v](Direct/Placement.v) · [Direct/Example.v](Direct/Example.v)

## A direct native calculation

Fix any FPL computation type `B` and put
`T(B) = ∀X. X → U(X → B) → B`, with `X` fresh for `B`. Take the
relation generated by the single input point. It suffices for the two
callbacks to agree on that point in every future world. This gives both
directions of `identity_extension` for the outer quantifier. In particular,
if `g : U T(B)`, `x : A`, and `k : U(A → B)`, then

```text
(force g)[A] x k   ≅   (force g)[Bool] true (thunk (λ_. (force k) x))
```

Both `A` and `B` can be open. For example, take `A = OSum`, or let
`B` itself be polymorphic. Taking `B = Obs` recovers `PLExamples.Tk`.
This proof applies the FPL fundamental theorem and native adequacy directly.
The relational clause here compares results using native equality at `B`.
[Model/Pointed.v](Model/Pointed.v) · [Model/Adequacy.v](Model/Adequacy.v)

For a class of PL interfaces, `interface_identity` proves that the
ordinary heterogeneous relational interpretation of the type agrees
exactly with native equality on typed arguments. Start with variables,
`Bool` and `Obs`, and close under products, thunks, arrows and `T(–)`.
The class includes `U T(Obs) → T(T(Obs))`, where a consumer is itself
passed as an argument. Every well-typed FPL program at these interfaces
satisfies the relational interpretation under native substitutions.
[Model/ConsumerTypes.v](Model/ConsumerTypes.v)

The Codex chat's pure-language development, `ParamLogic/IdExt.v`, relates
the interpretation to CIU equivalence using PL substitutions and stacks.
The Claude discussion identifies the difficulty in carrying that
comparison to FPL. At a function argument the required implication
reverses, and the argument can be supplied by a native client.
`arrow_inclusion` records both directions. The consumer proof
discharges them for the interfaces above.
[Model/IdentityExtension.v](Model/IdentityExtension.v) · [ClaudeTT/Soundness.v](../ClaudeTT/Soundness.v)

The construction follows the December 1 *Step-Indexed Kripke TT Model for
PL* note and the n-ary worlds in the sister development. A world records
which freshly allocated keys correspond and what relation their payloads
must satisfy. A successful or failed inspection spends one unit of the
index. This lets a stored payload relation refer to worlds at a smaller
index. Recursion uses finite approximants. Context closure follows from
the fundamental theorem for FPL terms.
[Worlds](../Codexv2/Research/Worlds) · [Model/NativeEffects.v](Model/NativeEffects.v) ·
[Model/Recursion.v](Model/Recursion.v) · [Model/Programs.v](Model/Programs.v)

A separate native theorem allows a closed **FPL** type at each allocation,
including payloads that contain keys, packets or higher-order functions.
Its premise is the binary semantic relation at the PL interface. The
registry interprets a stored payload one inspection later, which gives
a guarded fixed point on payload relations. One example stores a packet
and a decoder under separate keys, retrieves both, and runs the decoder.
An unrestricted proof by this route still needs to derive the binary
semantic premise from arbitrary PL proofs and to validate allocation
at a locally bound type such as `X` in `ΛX. new X`. The unrestricted
derivational theorem at the top uses interactive tests and replay.
[Model/GuardedSchemas.v](Model/GuardedSchemas.v) ·
[Model/SchemaContexts.v](Model/SchemaContexts.v) · [Examples/StoredDecoder.v](Examples/StoredDecoder.v)

## Checking the proofs

Run these commands from this directory.

```sh
python3 check.py Literal
python3 check.py Main
python3 check.py
```

The first command checks literal transfer. The second adds the wrapped
corollaries. Running without a target checks the examples and independent
native results as well. Each invocation rebuilds the transitive
source dependencies in a temporary directory and runs the standalone Rocq
kernel checker. The full build was checked with Rocq 9.3.0 in the project's
`rocq-9.1` opam switch. The wrapped corollaries use Iris.
