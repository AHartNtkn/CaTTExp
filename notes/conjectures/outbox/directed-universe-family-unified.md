# First and last for a judgment

For [S139](directed-universe.md). I would generalize the monic
part of §6 by allowing a place to range over a judgment. Do
this both where the carrier is based and where an operation
takes its parameters. In the first place this gives a family.
In the second it gives a signature with a variable entry.

Here is the whole universe example, written as a library
declaration, with an earlier object A.

    First X on objects
        A belongs to X
        for an elementary entry from V to Y, V ≤ X implies Y ≤ X

An elementary entry is a checked step of the very bound
derivation that licenses a fixed entry. Its instantiator
cannot add any fixed coefficients. The restriction is
important. It keeps an arbitrary new object from being
its own justification.

The construction gives a positive comparison and a relative
canonicity argument. No separate family of results of a tree,
arithmetic proof language, Boolean predicate or negative
leastness assertion occurs. There remains a real distinction
between the full mathematical universal property and the
closed checking interface. See §8 before using the proposal
as a specification of models.

**After the audit.** See the [decision note](directed-universe-family-decision.md)
for the proposed sheet and the reduction of directed totals
to composition over groupoids. The
[comparison context](directed-universe-family-parameters.md)
and [cut classification](directed-universe-family-spectrum.md)
make the distinction in §8 precise.

## 1. Changing the base

A monic carrier over a fixed groupoid B represents a judgment
X(b). Its map to a second such carrier is implication over B.
An entry over w proves X(w) from a diagram of premises.
Consider instead the judgment X(i,A), with i in a fixed
groupoid I and A an object. Substitution into this base over
a groupoid P gives a map i : P → I and a family A over P.
Use pullback and identification of diagrams as substitutions.
No object of all A is assumed.

A representation is a groupoid of labels J → I with a family
D → J, separated **over I**. The assertion X(i,A) means
ordinary [relative occurrence](directed-universe-family-carriers.md#1-old-data-used-by-the-rule)
in D, retaining the triangle to I. Separation makes the
representation projection monic. Thus occurrence gives a label
and identification, uniquely together. An implication is
checked on the generic family of the source, which gives the
ordinary cartesian comparison over I. For a raw target one
can use ordinary completion or conclude only support inclusion.

For first require a represented judgment satisfying the entries
with a unique comparison into every structure. For last require
the comparison from every structure. The comparisons include
the identifications on values. Preservation of operations is
automatic here since the structure assertions are propositions
over the same data. This generalizes the monic case. It does
not purport to reconstruct ordinary nonmonic free algebras
from predicates.

## 2. Changing the parameter of an entry

An arity gives a groupoid P of instances, input families V on
positions J → P and an output Y over P. Allow indices in I at
inputs and output. The first entry says that occurrence on
the input positions entails occurrence over P. Allow every
substitution of the diagram. The data are independent of X.
Only the membership premises and conclusion mention X.

There are three successively more general ways to give the
parameters.

1. Fix the diagram. For a represented base B, write a : J → B
   and b : P → B for its values. On P form the old predicate
   Prem of instances whose every input belongs. A map
   Prem → X over b gives all substitutions and conversely
   follows by taking Prem itself as parameter. This recovers
   the [ordinary first predicate](directed-universe-family-carriers.md#4-the-first-test-uses-only-the-candidate).
   Merely asking whether all inputs in the whole graph occur
   would lose active instances.
2. Give a fresh telescope of old data and a diagram in it.
   For example take arbitrary spans with the three endpoints
   as inputs. One need not construct a groupoid of all spans.
   For the object judgment supply a [relative bound derivation](directed-universe-family-signatures.md#1-bounds-relative-to-inputs)
   at the generic output, using its input values and coefficients
   fixed **before** this telescope. Neither the position
   groupoid nor its total is automatically a resource.
3. Bind the checked arity itself, at a common index. Give
   the elementary bound derivation when instantiating the
   entry. In a comparison it can be passed on unchanged.
   Binding here is external, like the signature parameter
   of ordinary formation. No object expression can inspect
   that derivation or invoke a new rule at an open object
   variable. In particular there is no evaluation of syntax
   codes.

Only the third case needs a new kind of parameter beyond
ordinary fixed data. Here is its exact grammar for this proposal.
At p a leaf is an object with relative occurrence among the
inputs V at p. Allow identifications. Take one of the following
steps with no additional fixed coefficients.

* Ordinary first or last formation. Identify the output at
  the generic point with the selected carrier. Require leaves
  at its external object slots. Keep the [old traversal](directed-universe-closure.md#the-proposed-sheet)
  including the shorter contexts, fixed extensions, bases,
  polarity and linearity. Nested signatures in open positions
  belong to this same step. No bound sort becomes a premise.
  Cell ends keep their ordinary typing.
* A dependent total. Give E → B → P with the first map
  cocartesian. Give occurrence of B in the input family
  over P and of the fibres of E in the pulled back inputs
  over Core(B). Use E over P up to identification as output.

The identity leaf is harmless. These are the elementary steps
of the old family bound check, with the displayed family
premises for the total. The total step uses the fibration and
size results. It does not follow from variance alone. A
variable entry cannot bind the new predicate construction
itself. An unconditional entry with arbitrary new coefficient
Y and output Y would require representing every object.

An equally useful longer spelling inherits the two ordinary
formation rules separately, putting X directly at the external
slots and result. Write the total as the telescope in (2)
with input positions P ⊔ Core(B). This keeps the total
entirely in the library. It allows other examples to inherit
just one formation head or neither. The short spelling uses
the same admissibility check in both roles.

## 3. Bounded last and mixed problems

For last use the linear fragment with observations in a given
family R and successors in X. Positions vary over the state.
Use the [old detection proof](directed-universe-family-signatures.md#3-observations-and-successors)
and the ordinary substitution data there. This bounds the
states of every coalgebra from the observation bound. On a
represented base the base itself suffices. A greatest predicate
on objects without a bound would again admit the problem
of representing everything.

A last problem with X as its observation bound can be a
premise of first. Write the entry on an arbitrary family
of states closed under its successors. Its inputs are the
observations of **all** states and the outputs are the states.
At each output allow the positions of the entire run. The
size proof is detection on that coalgebra. Looking only at
the starting state's observations would be insufficient.
One may equally work over an external groupoid of runs.
Thus the old mixed rule needs no object of all runs. In a
represented base the union of eligible runs is exactly the
old greatest predicate, by monotonicity and the coalgebra
property. The opening example needs no mixed entry.

## 4. Which comparisons can be checked?

Use closed declarations throughout. An introduction supplies
the diagram, its derivation and earlier membership proofs.
Append the ordinary relative image inverse. In particular no
open code assignment is made, avoiding the [varying object
failure](directed-universe-last-gluing.md#1-a-varying-proposition-already-tests-naturality).

For first comparison with a separated Z check each entry.

* For a fixed generator check its occurrence in Z.
* For a written telescope give an ordinary proof over its
  fresh data, an arbitrary restriction of its parameter,
  and premise proofs in Z on the restricted inputs. Equivalently
  give the output on the [active locus](directed-universe-family-interface.md#2-local-premises-are-mandatory).
  A proof assuming all instances active is insufficient. Allow earlier
  fixed heads and ordinary terms. Alternatively forward the
  same entry of an already formed target, matching indices
  and coefficients. The fresh proof cannot call for new
  instances of the comparison it is justifying.
* For a variable entry forward the binder of the target.
  The same applies to inherited formation in the longer
  spelling. A finite list of individual successes does not
  certify such a binder.

Allow transport along supplied equivalences of supports.
For last comparison check the observation and successor
premises on the supplied family. For a mixed run one can
forward the same rule. Each comparison is a closed inclusion.
Apply these rules relatively over common parameters, with
all diagrams and proofs pulled back together. For pointwise
rules allow comparison after restricting the index along
any map, as justified in §6.

A useful interface for an independently constructed target
Z uses just one ordinary witness. Let C(Z) be the first
answer with the values of Z as generators and the indicated
variable entry. The unit is Z ≤ C(Z). A witness

    C(Z) ≤ Z

therefore makes Z interchangeable with a certified target.
Conversely for an already certified Z the first comparison
gives exactly this witness. C is an idempotent reflection
on the certified predicates, obtained by the same rule with
a family of generators. It is not a new collection operation.
The unit alone cannot justify the witness.

## 5. Exact translation at the universe

Suppose the short declaration has been made with label
groupoid K. For ordinary formation over P take J = P × K
and V the pulled back decoding. Its input inclusion is
identity. Every supplied external membership now gives
the required leaf. This use of **all labels** avoids promoting
an open term at a fixed slot to a family over P. It is legal
to instantiate a parameter with data using an earlier answer.
In the abstract entry neither K nor the total of V is a leaf.

For a total take the same V or the two pieces of §2. Thus
the two ordinary presentations in [literal S139](directed-universe-mere-closure.md#one-change-to-the-closure-rule)
apply to the base and the restriction over its core. Then
use the total. Conversely literal closure gives ordinary
formation by the identity fibration and the total by using
the given memberships as leaves. For an arbitrary elementary
entry compose its leaf occurrences with V ≤ X and use the
corresponding ordinary rule. This also proves equivalence
with the longer spelling. See the [two-presentation argument](directed-universe-family-closure.md#1-a-reduction-in-both-directions).
No intermediate family is needed. Allowing arbitrary height
with unrepresented intermediate cuts would be a further step.

For two such answers U and W the only user proof needed to
compare U with W is membership of the seed of U in W.
Forward the variable entry. Conversely evaluate the comparison
at the seed. Thus Cart(U,W) is equivalent to that membership
proposition. Answers at the same seed agree uniquely over
decoding. The previous base and total can be summed as the
next seed. The [directed classifier](../../directed-classifier.md)
remains derived. Under the [whole-core reconstruction hypotheses](directed-universe-core-size.md)
this answer also has the last property for Core and Hom.
That latter result is not needed to generate it.

## 6. Existence and the conditional intersection proof

These are paper arguments relative to the [old model and
gluing inputs](directed-universe-family-gluing.md#3-inputs-to-the-relative-proof)
including parameterized bounds, the triple lemma and readout.
Fix an ambient interpretation of the old parameters and terms.
Use classical choice outside the theory and room for the
working inaccessible bounds.

**Full model.** For first on objects use the separated supply
S of λ-small objects at every index. Take λ above fixed data
and background. Interpret the variable entry at all actual
assignments to the permitted diagrams. Use the individual
size lemma on each assignment. The parameters themselves
need not be small at λ. S satisfies all steps. Intersect its
subobjects satisfying them. This is separation on a small
label space in the larger ambient interpretation. All inputs
are positive in the candidate. Membership in the meet gives
membership in each factor, hence output membership in each.
The output label is unique over the value in S, so lies in
the meet. This includes whole families of positions. For
a competitor Z take the part of S occurring in Z. It is
closed by the steps in S and Z, so receives the meet. This
proves absolute comparison without bounding Z by λ. In the
universe instance the [classical finite lower bound](directed-universe-family-closed.md#3-exactness-with-only-closed-names)
and closure at the first adequate cut give precisely that
cut under the stated presentation hypotheses. No finite
basis is tested when admitting the rule.

**Comma.** Fix the term model of the actual finite table.
Write F_s for the syntactic first answer and G for syntactic
points. Use the [supply of triples](directed-universe-family-gluing.md#4-a-supply-of-relative-values)
over the index groupoid. S has syntactic projection F_s and
at a semantic index its labels consist of a syntactic label
k in G of the base over the compared index, a λ-small L,
and w : L → (G F_s)_k. Include the triangle on indices.
Choose λ above the fixed syntactic background and lifted
coefficients. The triple lemma classifies a family with small
semantic fibres and a specified syntactic comparison in F_s.
For a predicate on a represented groupoid B, instead pull
G of the syntactic subobject back along B_c → G B_s.

Intersect subobjects V of S that have **the entire syntactic
projection** and satisfy the following conditional property
for every clause.

    Given an actual glued diagram with inputs in V
    and a syntactic classification of the output in F_s,
    the output occurs in V with that projection.

Use arbitrary actual assignments in the comma to the old
diagram data, including the indicated leaf comparisons
and all allowed base changes. This asks for no syntactic
introduction on a hypothetical assignment. S has the
property by the relative bound and the triple lemma. For
totals the semantic fibration gives the small sum, and for
runs use detection on the entire coalgebra. To take a meet,
keep the syntax and intersect the semantic unions of label
components. Each premise in the meet implies the premise
in each factor. Output classification in S is unique with
its triangle and therefore factors through their intersection.
There is no assertion that G preserves arbitrary intersections.

Call the result U. It has exactly the desired syntactic
projection. A closed introduction supplies its own syntactic
conclusion, so the conditional property lifts it. Separation
is inherited from S. The interesting step is the lift of
a comparison to an earlier Z.

Inside S take B to be the relative occurrence predicate in Z.
**Its syntactic projection is full** by the syntactic
comparison head currently being lifted. Transport along that
syntactic inverse. This uses no semantic comparison.
Given a diagram with premises in B and the required syntactic
output comparison, first put the output in S. To put it
in Z there are two cases.

* For a copied rule apply the conditional property already
  proved for Z to the same diagram. Its inputs occur there
  by definition of B. Compose the given syntactic output
  label with the syntactic comparison to provide exactly
  the missing hypothesis for Z. This works even at a
  smaller working bound for Z.
* For a written entry with an ordinary fresh-data proof
  interpret that proof on this assignment, supplying its
  premises by B. The old term theorem applies. Separation
  gives agreement with the prescribed output comparison.

Transport along already lifted support equivalences preserves
these conclusions. Thus B qualifies for the intersection and
U lies in B. This proves the comparison. For pointwise rules
and a target over D → I take B at each label to require
membership at **all** parameters above its index, by relative
product. Apply the same proof over the pulled back parameter
and transpose back. For rules connecting indices require
a common parameter for the entire diagram. No preservation
of implication or relative products by G is needed.

For last use the ordinary relative last predicate in S.
Its syntactic projection is full since the syntactic answer
satisfies its own observations and transitions. A closed
competitor gets its syntactic label by the comparison head.
Detection and the triple lemma put it in S, and its image
is a run by restriction to its state cover. See the
[standalone calculation](directed-universe-family-gluing.md#6-standalone-last-and-readout).
In the full model omit the syntactic condition and use the
same argument for all competitors.

All heads use the fixed closed cylinder clause. Subject to
the old hypotheses this gives relative readout without
saturation by new introduction heads, a selected output
relation, or running a proof producer. To extend the class
of comparison certificates one must show exactly that B
remains eligible. This is the point where merely having
checked many separate instances would fail.

## 7. Other examples and change of base

**Relative images.** Give just the values of a fixed family
as generators. Its ordinary completion is an algebra, hence
receives the first answer. The generator gives the converse
by descent. With the original label as index instead, only
the corresponding value occurs at each index.

**A graph of predicates.** Give generators over vertices I
and the rule that any value at the source of an edge belongs
at its target. Its bound is the input. The answer consists
of values of generators reaching the vertex by a finite
path. Relative completion of the reachable family receives
the generator and the step. Conversely path induction uses
one closed edge instance on an edge and a source label.
With given bounds at the vertices the last answer consists
of values in the bounds at every reachable vertex. The
trivial path puts each value in the local bound. Path
induction gives the greatest property. Adding inherited
formation to the first problem now allows mixtures at a
vertex of values arriving on different edges.

**Substitution.** Generate C_I(A) pointwise at i from A_i
and the two inherited formations. After any base change,
membership of B_b in C_I(A)_i gives

    C_L(B)_b ≤ C_I(A)_i

by first comparison at the generator and forwarding. The
identity and substitution laws of [the earlier rows](directed-universe-family-splicing.md)
have become theorems. Grafting at one ordinary expression
is introduction. Iteration works given intermediate diagrams.
This does not assert elimination of arbitrary local
presentations with unnamed intermediate values.

**Two adjoints.** Fix pointwise rules with closure C and
work with certified families. Along f : D → I take f_! X
to be first closure at each i of all generators given by
the X-values above i. Compose the label map with f to get
the generator family. Then

    f_! X ≤ Y   iff   X ≤ f*Y.

For a cover f, take f_* X to consist of values occurring
in X at every d above i. Restrict the composite family
to that relative product predicate and take relative
completion. Every value satisfying it occurs locally among
the generators by the cover, so occurs by descent. Thus

    Y ≤ f_* X   iff   f*Y ≤ X.

This equivalence works before certifying the right answer.
Compare C(f_* X) over D to X by the generator and the
copied rules. The equivalence gives C(f_* X) ≤ f_* X.
For arbitrary f work below a given certified upper bound R.
Start the right construction with labels of R instead.
The same proof also uses C(f_* X) ≤ R. The left construction
lies below R by its comparison. Without a cover or bound
the empty map to 1 would demand a greatest predicate on
objects, impossible in the full model.

## 8. What closed checking does not force

The full property compares against every algebra. The
finite interface compares against all its certified targets.
There is a precise gap even with the new binding convention.

In the full classical interpretation fix an extra object L.
Whenever an object predicate accepts the variable entry,
also include L at every index as a generator. Use the same
convention for inherited formation in the longer spelling.
Take supplies above L and solve these enlarged problems by
ordinary external intersection. Keep the other rules with
their indicated parameters. Every copied binder has a target
also containing L, even after base change. Support equivalences
preserve this fact and C(Z) ≤ Z forces L into Z. Written
entries are still justified by the supplied proof or copy.
Thus every licensed closed comparison holds. At seed 1
take L discrete of size the first adequate inaccessible μ.
The answer now contains that discrete object. The classical
lower bound and the upper bound at the next adequate ν make
the new cut ν. There was no selected collection operation
whose implementation could be blamed for this change.

Hence this is a unification of the carrier and the parameter
discipline for monic signatures. It yields an ordinary library
example and constructive comparison between any two such
declarations. It does not force absolute leastness in every
interpretation of the closed instructions. Nor does it
derive arbitrary formation from unchanged finite carriers.
The [split-site obstruction](directed-universe-family-sheaves.md)
still applies to that claim.

I would prototype the longer spelling if the total rule is
to remain entirely in the library. I would use the shorter
one if the general bound judgment is already part of family
signatures. The outstanding review question is whether the
cost of binding an admissible derivation is justified by its
uses outside the universe example.
