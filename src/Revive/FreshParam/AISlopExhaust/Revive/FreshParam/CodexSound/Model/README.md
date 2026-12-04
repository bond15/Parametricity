# Identity extension with an abstract argument to a callback

Use ordinary Boolean and error observations at `Obs`. Write $p\sim q$ when the runs of $p,q$ from the same starting heap have the same observations, for every heap. Divergence is permitted.

Consider the closed type $B=\forall X.\,U(X\to\mathrm{Obs})\to\mathrm{Obs}$. For any two closed, well-typed native programs $m,n:B$, contextual equivalence is equivalent to the following expanded relational formula.

$$
\forall A,C,R,f,k.\quad
\bigl(\forall x,y.\ R(x,y)\Rightarrow f\,x\sim k\,y\bigr)
\;\Rightarrow\;
m[A](\mathsf{thunk}\,f)\sim n[C](\mathsf{thunk}\,k).
$$

The theorem permits all binary relations on raw values and all callback bodies. Instantiating $R$ with the empty relation relates every pair of callback thunks. The native fundamental theorem therefore compares every call of a given program with its call at `Bool` on one fixed well-typed callback. Contextual equivalence compares those fixed calls. The same argument for the other program gives the displayed formula. In the other direction, the formula supplies the fixed typed test, which suffices for the native Iris relation in both directions. [Expanded formula](NegativeParameters.v#L235)

The argument applies to every interface $\forall X.S(X)\to\mathrm{Obs}$ in the following class.

- $S(X)$ can be a Boolean, a product of two such shapes, or a thunk $U(D(X)\to B(X))$.
- $D(X)$ is a value type containing $X$ as a required field at the root or along product fields. The other fields and the result $B(X)$ are arbitrary native types.
- Each Boolean field remains a separate observation. In a representative input, keep those Booleans and supply a fixed well-typed callback at every thunk field.

The generic theorem characterizes contextual equivalence both by the unmodified native Iris `qC` relation in both directions and by the mathematical relational formula for these interfaces. The latter even permits arbitrary interpretations of the other fields and callback results. [Native relation](NegativeParameters.v#L136) · [Mathematical interpretation](NegativeParameters.v#L210)

This is a soundness theorem for this family of closed identity-extension instances with the repaired ground clause. It leaves open soundness of general higher-order deductions after repairing that clause.

## Closed equations and the printed ground axiom

Each of two Boolean interpretations fixes both Boolean halts. The first sends error to true and divergence to false. The second sends error to false and divergence to true. In each interpretation every outcome equals a Boolean halt and the printed existential formula agrees exactly with that interpretation's equality. The ordered pairs of answers distinguish all four native outcomes. One interpretation alone identifies at least two distinct outcomes. [Ground algebras](TwoObservations.v#L17)

For any typed FPL programs with the same interface, contextual equivalence is equivalent to agreement under both interpretations in every closing context. The proof uses the native predicates for halting, error and divergence, and determinism to reconcile witnesses from the two tests. It requires no decision procedure or classical axiom to assign an outcome to every program. The theorem about the printed existential is on the four-element outcome carrier. Extending either interpretation to a model of all FPL rules, including higher-order identity extension, remains a separate obligation. [Contextual joint separation](TwoObservations.v#L109)
