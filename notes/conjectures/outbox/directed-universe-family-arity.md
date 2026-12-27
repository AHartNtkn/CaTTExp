# Two relative truncations give one arity formula

A structural version of the [comparison test](directed-universe-family-admissibility.md).
This is the rule I would take forward for large polynomial
entries. It explains why both ordinary arities and the
[universe calculation](directed-universe-family-admissibility-examples.md#1-first-over-objects)
work without a choice of carrier kind.

## 1. Statement

Work in the full model of spaces in two sizes. Take the
previously bounded small part R. Consider a space K of
instances, potentially large, with

    P → K,    P → R,    b : K → R.

An instance k asks for an output at b(k) from a family
of inputs over the positions P_k with their indicated
grades. The input display X → R has m-truncated fibres.
The answer display Y → R has n-truncated fibres. The marks
m,n are facts proved about these displays. They are not
universe levels. Allow ∞ to mean no truncation. In an
ordinary recursive operation one can have X = Y. Different
input sorts can use disjoint grades and separate bounds.

In this statement an operation is a family of functions
from sections of X on P_k to Y at b(k), with the changes
of parameter. Parameter identifications are retained.
For a cell with dependent boundary use the version in §3.

Here is the test.

1. Take the relative m-truncation of P over K × R. Require
   that the resulting position diagrams on R are classified
   by a small family U → C × R. This means a map a : K → C
   and an identification with the pullback of U, including
   all changes of k. In the classical model a uniform small
   bound on representatives suffices by taking the space of
   such diagrams with their equivalences. Merely knowing that
   each position diagram is individually small does not
   bound their collection.
2. Put B = C × R. Take the relative n-truncation of K
   over B by (a,b). Require its total J to be small.

The output is the single small arity

    U pulled back to J × R,     J → R.

For ∞ use the identity at the corresponding step. One can
always supply equivalent presentations or directly certify
the relevant section equivalence. No axiom asserting a
truncation of a large object inside the theory is involved.

## 2. Proof on operations and comparisons

At a fixed k write Map_R(P_k,X) for the space of inputs.
Since X is m-truncated over R, precomposition with the
relative truncation unit gives

    Map_R(U_(a k), X) ≃ Map_R(P_k, X).

This is natural in k and in maps of X over R. In particular
it transports the input action on a carrier comparison,
including its triangle. The label R must be retained
during truncation, even if the position space is connected.

Form over B the family

    D(X,Y)_(c,r) = Map(Map_R(U_c,X), Y_r).

It is n-truncated because its codomain is. By the first
calculation an original operation is a map K → D(X,Y)
over B. By the second truncation its space is equivalent
to that of maps J → D(X,Y) over B. This is the operation
on the displayed small arity. Contravariance in X and
covariance in Y show that for a morphism the two composites
correspond in D(X_source,Y_target). Taking the path between
them therefore gives the required preservation equivalence.
The calculation holds on families of comparisons as well.

On the small side form the relative product of X along
the position projection to J. Its leg to J and evaluation
on the fixed extension present an ordinary open last
expression, as in the [calculation](directed-universe-family-admissibility-examples.md).
One map from it into Y over the prescribed result grade
is a first entry. Apply the restriction and variance tests
there. The calculation also gives the request comparison
for a last entry whenever its resulting source has the
§6 last form. It does not justify nonlinear last entries.

## 3. Boundaries and the two extremes

For a dependent answer, include in B the parameters needed
to give its boundary. Require the boundary on the original
inputs to be pulled back from this presentation after the
first equivalence, also on mixed comparisons. In the formula
for D take the dependent product over the input space of
the answer fibres at that boundary. Dependent products
preserve n-truncation, so the rest is unchanged. If the
boundary does not factor, the test has not passed. This
is why one cannot discard two operations used differently
by a later equation.

For m = n = −1 the first truncation takes the image of
the input grades at each instance. Take C to be the small
discrete set of subobjects of R, with U the membership
relation. The second truncation takes the image of the
pairs (input support, output grade) in C × R. It is
automatically small. This version avoids selecting any
representative of an output component. It keeps the entire
output subspace. It is precisely what the projection cell
of the proposed universe permits. The size proof for the
result grade is still needed before these two steps.

For m = n = ∞ on an ordinary small arity take C = K,
a the identity, U the original positions over K × R,
and J = K with its graph map. The operation and every
comparison return unchanged. Arbitrary directed §6
entries outside the space calculation also pass by
identity presentation in the common test.

For m = n = 0 take relative components twice. Over one
grade, with C the actual space of position sets and their
bijections, the second step retains the set of components
of the **homotopy fibre** over a given position set.
Taking components of K alone can destroy a permutation
action. For example one unordered pair of positions with
its swap has K the space of two-element sets and bijections.
Its map to the corresponding component of C is an
equivalence. The relative fibres are points and J retains
the swap. On sets the resulting binary operation must
be symmetric. Replacing K with one discrete point would
allow arbitrary binary operations.

## 4. How sharp is this?

For a fixed B work at the larger size. If restriction along
K → J over B is an equivalence for **all** n-truncated
answer displays over B, and J itself is n-truncated over B,
then J is the relative n-truncation. Indeed restriction
is its defining universal property. More explicitly the
unit gives one map to J, the section test at the true
truncation gives the inverse, and the two tests at these
targets identify the composites. The same argument applies
to the first step with m in place of n. Thus for incidence
data with these uniform tests the reductions are forced
up to equivalence. This necessity uses all targets at the
larger size. A particular signature can supply additional
equations or fewer probes, or have unreachable inputs.
The test is sufficient for that signature and need not be
necessary.

Already in sets the two hazards differ. With one grade
and no positions, independent requests indexed by a
properly large discrete collection require that many
generators. With one instance and a properly large
discrete set of positions, the input functor evaluated
on two points is too large for any small set of positions
to represent. This second observation is about representing
the input functor. An operation with no constants could
still have an empty initial algebra.

## 5. Practical boundary

One can use the formula as a **proof rule**. Supply bounds
or ordinary presentations of the two relative truncations,
with the comparisons of the displayed boundaries. On
ordinary small inputs use identity witnesses. On a display
with the image cell both size obligations follow in the
full model from the single small part. At intermediate
dimensions they can have different answers, even for
one underlying carrier. A finite checker should use
proved instances of these facts. The full-model formula
alone gives no procedure to find a small presentation
for an unknown parameterized operation, and its use of
spaces does not license truncating directed witness data
by their sets of objects.

## 6. Finite checks

I checked the following finite specializations by enumeration.

* For one through three discrete grades, enumerate each ordered
  input list of length zero through four, each output grade
  and each pair of source and target supports. Compare
  “all listed inputs in the source implies output in the
  target” with the same implication using containment of
  the input support. All 24,244 tests agree. Including
  unrelated supports tests the mixed operation formula
  even before requiring a carrier comparison.
* On two grades there are eight possible pairs of an input
  subset and output. For each of their 256 subcollections
  close the empty support by two passes through the rules.
  This agrees with intersection of all closed supports in
  every case. Two passes suffice since every nonstationary
  pass adds a grade.
* Of the 16 Boolean functions on an ordered binary input,
  exactly eight are fixed by swapping the two middle entries
  of the truth table. These are the answers for the unordered
  two-position example. Forgetting the swap would double
  the number of answers.

These checks concern the finite formulas only.
