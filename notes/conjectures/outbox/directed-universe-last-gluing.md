# A negative guard in the comma model

For [S139](directed-universe.md) and [the last construction, §6](directed-universe-coinduction.md#6-what-to-put-in-a-rule).
There are two different tests here. An open rule classifying even very
small coalgebras can fail (nat). Requiring cartesian comparisons addresses
that example, but **no ambient-small family in the ordinary gluing can
receive cartesian maps from all internally guarded coalgebras**. Three
states suffice. This second result places no restriction on the number
of closed instances one may try to lift separately.

## 1. A varying proposition already tests naturality

Suppose a fixed seed gives a closed family with completed groupoid C
and decoding D. Consider the ordinary signature with one object W, and put

    Q(W) = Im₁(Core(W) → 1).

There is a family of two states with values Q(W) and 1. At *every*
position of either state go to the second state. The decoding laws hold
because a proposition is contractible given a point, so the hom between
any two given points is terminal. This argument is uniform over the pair,
including when there are no pairs. In the full model both root guards
hold. Even constructively, for a subterminal set B every row is
subterminal and an injection from ℕ is impossible by 0 ≠ 1. This only
uses the ℕ clause, assuming a formulation of components taking propositions
to subterminal sets and allowing elimination of mere fitting into false.

Suppose this construction with its proofs is available in the open
context W, and a new rule there gives even just relative image membership.
The [image comparison](directed-universe-mere-closure.md#the-comparison)
at the first state gives

    c(W) : 1 → C,       D_{c(W)} ≃ Q(W).

Use [§6](../../../spec/kernel-summary.md) with source structure 0 and
variable target W, h from 0 to W. The cell type c(0) ≡ c(W) has fixed
source 1 and fixed target C. Its ends are unrestricted. Reflexivity at
the identity gives this cell for every h. At W = 1 transport gives
0 ≃ 1 in the full model. This is [O1](directed-universe.md#42-four-obstacles)
with a uniform bounded family, so the argument never needs a guard on
an arbitrary object variable. It applies also if the rule first packages
the family as a coalgebra with cartesian morphisms but still permits
forming the package and applying the rule over ordinary W. The map
0 → 1 does not induce a cartesian comparison on the first state.
Checking just the morphisms of the packaged objects misses this use of
(nat) in the surrounding context.

## 2. Negative assertions lift too easily

Use the [ordinary gluing inputs](directed-universe-gluing.md#inputs-and-scope).
A glued object is (X,s,u : X → Gs). Assume independently that the syntax
under consideration has no closed point of 0, for example by soundness
in the full model. Then G0 is empty since its objects are closed points.
The glued initial object is (∅,0,!). Suppose the guard over the states
is expressed by a map

    W → 0

where W is the total object of failure witnesses, possibly after a
relative image. This also treats a fibrewise negation written by
currying, provided its evaluation and currying are available. Assume
the old formation of W lifts with prescribed syntactic projection.

**Lemma.** For *any* glued inputs, every syntactic proof of this
negation lifts. Indeed there is a composite

    W_c → G(W_s) → G0

using the comparison and G of the syntactic proof. Consequently W_c
is empty. The semantic map to ∅ and its required triangle are unique
up to contractible choice. The argument works over a base by taking
the empty object over that base.

In particular no preservation of the universal row condition by
projection is needed to lift the negative declaration. The problem
is the converse use of the guard. W_c need not contain the failure
witnesses obtained by running the full set-theoretic test on the
semantic input. The next example forces the discrepancy.

## 3. Three states over one

Assume the point passes the syntactic guard, as the ℕ argument in §1
requires. Take the syntactic one-state coalgebra decoding 1 with its
unique successor and law. In the semantic component take three discrete
states r,e,t decoding respectively

    L,  ∅,  1

for an arbitrary ambient set L viewed as discrete. Compare states and
totals to the syntactic ones by the unique maps to terminal objects.
This is a glued family. In particular the comparison preserves lifts
over the discrete base. For a pair in L choose t on the diagonal and
e off it. At t choose t, and at e there is no pair. This defines the
semantic successor, with the canonical equivalences of decoded homs.
The comparisons commute because all syntactic targets after G are
terminal. Here Core, pairs and Hom use the ordinary componentwise
calculations on these discrete inputs, with the syntactic Hom of the
point terminal. The law is invertible componentwise. The guard lifts
by §2. Chosen successors also give mere occurrence by introduction.

If L has size an adequate inaccessible for the semantic seed, the
predecessor rows on L witness actual failure in the full model by
[the row lemma](directed-universe-coinduction.md#3-a-local-test-that-needs-no-given-family).
Yet W_c is empty. The comparison L → G1 need not be invertible.
It is the structure map of a comma object, **not** a morphism of
coalgebras required to be cartesian.

Now fix any proposed answer with ambient-small semantic base and
total. Its semantic fibres have a common ambient-small bound on their
numbers of components, by taking the sum over a small set of base
representatives. Choose L larger. A cartesian map of glued families
would identify L with a semantic fibre at the image of r, by
componentwise pullback and invertibility. This is impossible. Even
a relative image inclusion asserting mere membership fails, using
the [one-way image calculation](directed-universe-proof-audit.md)
from glued membership to semantic membership. The same argument
works with directed answers by restriction to the core for membership.
Increasing an ambient-small candidate bound cannot solve this problem.

## 4. What survives for closed declarations

There is a restricted positive result. Use the **uniquely classifying**
groupoid presentation of [the revised gluing argument](directed-universe-closure.md#canonicity-for-the-revised-rule),
including its identity instance for the decoding family.
Assume the old gluing and size inputs there, an old expression for the
negative test as in §2, and independent full-model soundness of the
finite closed telescope. Add the negative assertion on the decoding
and a chosen successor with its decoding law over the groupoid of
triples. Allow closed coinduction instances with a separate size
certificate for their source fibres, for example the generic
presentation of the identity case of closure. Give as output the
inverse of the representation projection over the source groupoid.
Keep the seed instance with a bound accommodating its semantic lift.

Here are the extra lifts. Use the groupoid of triples (z,L,v) of the
revised argument at a convenient inaccessible, where v maps L to the
fibre over z of G of the syntactic family. The negative assertion
lifts by §2. For successor, at the semantic triple of a label and
two points take the hom of L between those points. It is small by
the disk and fibre calculation. Map it by v on homs, then by the
inverse of G of the syntactic decoding law at the compared triple.
This gives precisely the arrow needed for the new label over the
prescribed syntactic successor. Everything varies over the groupoid
of triples by functoriality on equivalences and the family decoding
law. The defining triangle lifts that law. Equivalently apply the
usual small-family classification lift to the hom family. For each
certified instance apply the revised comparison proof to the source
using the separate bound. Over each prescribed syntactic representation
the space of small copies of the semantic fibre with the comparison
triangle is contractible. This includes the identity instance and
lifts the inverse with the specified syntactic part.
Closed heads use the old constant cylinders. Under the stated inputs
this gives the same relative readout as for unique closure.

The convenient inaccessible here need not be least. The glued guard
does not impose leastness, and these particular comparisons demand
only the certified inclusions. In the full model one may still use
the least adequate bound. This restricted argument does not give
uncertified closed coinduction. The three-state object of §3 is an
arbitrary glued competitor, with no claim that it is the interpretation
of a closed expression by the section. To treat all closed instances
by this method one needs a bound for the actual interpreted sources,
or a different lifting argument. Neither a counterexample to closed
canonicity nor a derivation of such a bound follows from §3.
