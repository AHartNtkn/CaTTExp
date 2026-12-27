# Generating the family by a last structure

[S139](directed-universe.md), following [mere closure](directed-universe-mere-closure.md).
Paper proposal for discussion. The positive result below is **in the full
classical model**, with choice and the size hypotheses made explicit below.
It gives a recursive last structure starting with a single object A. No
family of small objects, even of small sets, is an input. There is a new
existence principle.

**Update.** The full-model calculation stands. The unrestricted
closed rule considered in §6 [fails numeral canonicity](directed-universe-last-diagonal.md).
Use the [mixed first and last construction](directed-universe-relative-last.md)
in an ambient classifier. See the [results and recommendation](directed-universe-last.md).

The observation of X consists of the components of its objects and, for
each pair of objects, another state decoding their hom. The difficult
question is what one may ask of the components. Here is one answer.

> Reject a set if it can itself index and house a system of sets containing
> the sizes needed by A and closed under subsets, powers and dependent sums.
> Repeat this test down every hom.

There is no search through universes in this test. Its largest variable
for the system is a binary relation on the set being tested. The resulting
last structure selects the **least** full size bound adequate for A. The
greatest fixed point and the least bound occur in different orders.

## 1. A generalization of first and last

Keep the usual signatures of [§6](../../../spec/kernel-summary.md).
Consider also a carrier consisting of a groupoid K and a family F over K.
Its values are objects of the ambient theory. Compare carriers by a map
on K and an identification of F with the pullback of the other family.
Include the identification in the comparison. Only the **values** are
preserved up to equivalence. The map on states can collapse states.

Here is a semantic signature fragment. Fix an invariant property G(X), a
space of positions P(X) and an object d(X,p) at each position, all
functorial for equivalences, including their higher identifications.
Write the last entries as

    k in K                      ⊢ G(F_k)
    k in K, p in P(F_k)         ⊢ next(k,p) in K
    k in K, p in P(F_k)         ⊢ F_next(k,p) ≃ d(F_k,p).

These are uniform data, i.e. the second line is a map on the total
space and the third is an equivalence of families there. A morphism
preserves next **over the displayed decoding comparison**. With a map
on states h and identification e this compares h(next(k,p)) with
next(hk,P(e)p), with the induced identification on values prescribed by
d(e,p) and the two decoding laws. Dropping this last condition leaves
automorphisms in the comparison.

For precision work externally in a larger ambient size. Write V for
the space of all objects of the model under consideration and equivalences.
This is bookkeeping in the proof, never an object supplied to the rule.
A carrier is a space over V. In fibres the endofunctor is

    (H Z)(X) = G(X) × ∏_{p in P(X)} Z(d(X,p)).

Use coalgebras for last, algebras for first. A morphism uses the usual
commuting comparison in the slice. This gives exactly the preceding
entries for last. For first the operation takes admissibility and a
state at every successor to a state at X. This includes infinitary
inference rules. For a set of indices it is the familiar indexed
polynomial construction. For large indices one must check the size of
the answer separately. H need not even preserve small total spaces.
The comparison with a small carrier always means the full subcategory
of the externally formed (co)algebras on small totals.

For this fragment there is a useful explicit solution. Write w for a
finite path of positions, including the empty path, and X_w for its end.
Then

    (ν H)(X) = ∏_w G(X_w).

Split a path at its first step to obtain the structure equivalence.
More precisely the terminal sequence starting at the constantly true
predicate tests paths of length less than n at stage n. H preserves
the limit of this tower by the product formula (the index of the tower
is contractible). Equivalently, any coalgebra passes every finite test
by iteration. Its map to the displayed subobject is unique up to a
contractible space, and so is the commuting comparison since H of a
subobject is again a subobject. This proves finality even against
coalgebras with many states at a given X. Conversely every accepted X
occurs in a small coalgebra, the space of finite paths from X with
extension by one step, provided the position spaces are small and the
ambient size allows these sums. Thus small finality cannot omit any
accepted X.

The first solution is the well-founded part of the same observation
tree, requiring G throughout. In classical spaces one can iterate H
from false by unions at limits. Each stage is a subobject, and in the
larger size the iteration stabilizes since the components form a set.
The initial chain gives initiality against arbitrary algebras by the
compatible maps out of its stages. This also distinguishes the two
directions for the example below. The point has itself as a hom and
passes the last test, but has no well-founded derivation.

One can weaken next to mere occurrence of each successor in the
family, using the relative image over the space of positions. Compare
by cartesian maps with no chosen next to preserve. Every such family
still passes every finite test, by induction into a proposition.
The same final answer works. Alternatively take just supports, ordered
by inclusion, and finally apply the [given-family construction](../../directed-classifier.md)
to any presentation of the greatest support. This last variant keeps
univalence derived and allows duplicated raw labels.

## 2. The observation and the seed

Take

    B(X) = π₀ Core(X)
    P(X) = Core(X) × Core(X)
    d(X,(x,y)) = Hom_X(x,y).

In particular the positions are actual points with their symmetries.
Choosing components as positions would lose the action on homs.
The index X is an already existing object. We are defining which
objects occur, without reconstructing an ω-category from an arbitrary
collection of homs. No enrichment fixed point or change of the model's
notion of invertibility is required.

We use the following size fact. In a complete Segal Θ-space presentation,
for any uncountable regular strong limit λ above the fixed presentation
data,

    X has a presentation of size < λ
    iff |B(X_w)| < λ for every finite path w.                 (1)

Here size means equivalence to a small presentation, and Θ and the
localizing data are taken small at that bound. For the forward direction
use the finite disk and boundary tests, taking fibres over points.
For the reverse direction put Y = X_w. The space Core(Y) has few
components. Its loops at y are the equivalence components in
Core(Hom_Y(y,y)). Thus π₁ is small and the same calculation iterated
bounds every higher homotopy group. A space with these bounds is small,
for instance by the Postnikov tower, using small Eilenberg–Mac Lane
spaces, small pullbacks and a countable limit. The space of n-disks in
X is now small by induction on n. For a positive dimension project to
the two endpoints. The fibre is the space of (n−1)-disks in their hom,
to which the same induction applies. A small base and small fibres give
a small total, without bounding the number of representatives in an
arbitrary presentation. Segal gives every finite pasting shape by finite
limits. A diagram of this small shape with small values can be taken
in the smaller spaces, by full faithfulness of enlargement. This proves
(1) in that presentation. For another model one needs the corresponding
nerve and change of size facts. Detection of equivalences alone would
not prove (1).

For the one closed argument A we need a list of sets S(A) that tests
the left side of (1) at an unknown inaccessible. One may use all the
B(A_w). Here is an alternative without iterating the recursive rule
on A. Form Z = Cell(A), the old space of disks in all dimensions
([§11, cells](../../../spec/kernel-summary.md)). Take

    π₀ Z,    π_n(Z,z) for all n ≥ 1 and z in Z.

Compare the underlying sets, with no choices of representatives made
uniformly over z. These tests say that Z is small by the same space
argument. Its fibres over the natural numbers are the disk spaces,
so Segal gives smallness of A, and conversely. One may use components
of pointed sphere mapping spaces for the higher tests. Using π₀ Z
alone would miss large automorphism groups. In what follows include
ℕ as an additional test set. As usual assume the fixed background
presentation fits below the candidate inaccessibles, or include its
size in the tests.

## 3. A local test that needs no given family

On a set B consider a relation R contained in B × B. Write R_i for
its row at i. Say that a set T fits if it injects into some row.
Call R a witness of failure if

1. Every seed test set fits, including ℕ.
2. For every i, the set of functions R_i → 2 fits.
3. For every i and every function f from R_i to B, the disjoint sum
   of the R_{f(a)} for a in R_i fits.

Take G_A(X) to say that **no** such R exists on B(X).
All quantifiers here are bounded by data constructed from the argument
and the seed. In (3) the sum is a subset of B × B. In (2) subsets
can be coded by predicates on B extended by false. For (1) the
condition is pointwise before taking the universal quantifier. These
are classical model tests. In particular quantifying over functions
is not quantifying over definable terms only.

**Lemma.** A witness exists iff there is a strongly inaccessible λ
at most |B| for which A has size < λ.

Indeed let λ be the least cardinal that does not fit. It exists
since no row is bigger than B. Fitting is downward closed. By (1)
of the test λ is uncountable. Given μ < λ, embed μ in a row and
extend predicates by false. By (2), 2^μ < λ. Thus λ is a limit
cardinal, and the row sizes are cofinal below it. If cf(λ) < λ,
embed a cofinal indexing set in a row. Select rows of cofinal sizes
on those positions and fill any other positions arbitrarily. Their
sum has size at least λ, contradicting (3). Hence λ is regular.
There are at most |B| rows, so regularity and cofinality give
λ ≤ |B|. This last step is necessary. Merely bounding each row by
B would give only λ ≤ |B|⁺. The seed test gives smallness of A.

Conversely embed λ into B, use the strict predecessor rows of that
well-order on the copy, and empty rows elsewhere. Exactly the sets
of size < λ fit. Strong limit and regularity verify (2) and (3).
This proves the lemma. Compare the [size lower bound](directed-universe-extensions.md).
Here the system of rows is searched for **inside the observation**,
rather than assumed to have been given on the outside.

In particular the unary power test alone is inadequate. The predecessor
rows of beth-omega pass it for a countable seed but the countable
cofinal sequence fails the sum test. Conversely the predecessor rows
of ω₁ pass the sum test and fail the power test. Replacing all functions
in (3) by constant ones misses the singular obstruction.

## 4. The last structure generates the qualifying family

Work in an ambient Grothendieck universe with room for at least one
such inaccessible strictly below its bound. Let κ be the first one
adequate for A. By §3 the guard says |B(X)| < κ. By §§1–2

    (ν H_A)(X)   iff   X has size < κ.                       (2)

In particular this predicate has a **small total** in the ambient
sense. Take all small Θ-presentations on sets coded below κ, retain
the local objects, take their full core and evaluate. There are at
most κ presentations up to this coding (κ to any nonzero power below
κ is κ), and their mapping spaces are ambient small. Restricting to
a skeleton is optional. The family is the tautological family over
that core, formed externally by unstraightening. It presents the
subspace in (2). Equivalently start with the discrete set of
presentations and use mere successor occurrence and support completion.
The smaller bound κ is used to **prove existence**. Neither κ nor a
family presenting it occurs in the signature of §§1–3.

This also gives a converse. If the ambient inaccessible has no adequate
inaccessible strictly below it, every observation passes. A small
terminal carrier would have to represent every ambient discrete set,
by the finite-path coalgebras. Its total would bound all those sets,
which is impossible by taking a larger ambient cardinal. More directly,
if an answer has a small total, take a discrete set larger than that
total. Its only homs are empty or terminal, both passing forever. Its
root must therefore admit a failure witness, giving the required
inaccessible. The general rule cannot be unrestricted, even for guards
as simple as true.

**Why this is coinduction.** Let L be a discrete set of cardinality κ
in the ambient model. Suspend it m times, using two objects with the
given object as the forward hom, empty reverse hom and identity end
homs. For m positive the root has two components. All tests at depths
less than m pass. Following the forward hom m times fails. On the
other hand the point is accepted along an infinite branch. Thus no
fixed finite truncation suffices and the least solution fails even
on the point. There is also an equivalent test using all disks at
once, just as streams can be described by maps out of ℕ. The recursive
presentation supplies the actual successor and the coinduction
principle.

**Why simply reversing closure fails.** If an observation may exhibit
X as a dependent sum of qualifying objects over a qualifying base,
one can use base 1 and sole summand X at every step. With the point
available this admits every X. A repeated product with 1 has the
same defect. Requiring an observation of X independent of such a
presentation and inspecting every hom is essential here.

## 5. Directed classification and S139

There is a direct directed version of the same last signature. Use
a cocartesian family q over a possibly directed K. Make the observations
over Core(K), and compare by pullback squares of families over functors,
including the identification with the pullback as a family. For the
mere version a successor must occur up to equivalence, uniformly by
relative image over the groupoid of triples (k,x,y). For the chosen
version the successor takes values in Core(K).

Restricting any such coalgebra to its core and iterating proves that
all its fibres satisfy (2). Apply the [classifier theorem](../../directed-classifier.md)
to the groupoid solution of §4. Its directed classifier has exactly
those fibres, so has successor data. In detail, over the groupoid of
triples take the family of homs of the decoded objects. It satisfies
(2) fibrewise by dropping the first step. Classification gives its
map to the core with its identification, uniquely. For any source
coalgebra classification of q now gives a contractible space of
cartesian maps to this directed answer. For each such map the two
successor composites classify the same hom family, identified via
the comparison on q. Hence the space of comparisons over that
identification is contractible as well. This proves terminality.
Only the **core** is used for the pair of arguments of Hom, so the
contravariant argument causes no functoriality claim on K × K.

Consequences in the model are as follows.

* The empty path and every continuation for A pass by the seed test
  and (1). Equivalently use the path coalgebra from A. No code of A
  was an input.
* For the two generic presentations of [literal closure](directed-universe-mere-closure.md#one-change-to-the-closure-rule),
  use the [relative size lemma](directed-universe-gluing.md#size-lemma-for-the-certificates)
  and its change-of-size hypotheses for ordinary signatures. The
  external witnesses give κ-small coefficients. Thus B_x and A_y
  are κ-small at their respective points. The fibre of the composite
  over x is the total of the restricted cocartesian family on B_x.
  Straighten inside the smaller size, using smallness of the base,
  the values and the mapping spaces between them. Its total is
  κ-small. Nothing requires P or the entire diagram to be κ-small.
  By (2) and the [image comparison](directed-universe-mere-closure.md#the-comparison)
  this gives exactly the relative image conclusion. This argument
  uses the old size result for the grammar. Finality alone does not
  prove that result.
* Taking K ⊔ F as the next seed works as in [declaration order](directed-universe-hierarchy.md).
  The old labels must cover cofinally many discrete sizes below κ,
  so their core has at least κ components for the canonical family.
  Thus the new bound strictly increases. For a raw groupoid cover
  the map on components is surjective, giving the same lower bound.
* This proposal makes an extra selection. With the same seed two
  full bounds may satisfy S139. Only the first adequate bound solves
  this last problem. A classification proof relative to an arbitrary
  S139 family cannot establish this terminality.

## 6. What to put in a rule

The general idea is a **family carrier with cartesian comparison and
recursive entries indexed by the decoded value**. The fragment of §1
has a useful sufficient size check for last in the full model. Require
a small collection of observable sorts jointly detecting size by
finite paths as in (1), and a guard implying a common small bound
on the root observations. Then the terminal solution is small by the
same proof. One may restrict positions to selected sorts only if the
remaining ones still detect size. With a supplied set L one can for
example require an injection of the components into L at each step,
merely. This gives classifiers for locally bounded trees of homs
even for finite L, with no expectation of closure under powers.
Another example uses spaces and successors all pointed loop spaces.
Bounding components at every step bounds all homotopy groups by the
loop calculation in §2. These are instances independent of the choice
of the seed guard. For first, the same bound suffices since its support
is contained in the last one.

An existence hypothesis for the particular guard of §3 supplies the
new strength. The now refuted **closed declaration** would take A, append
a family, assert the root guard and mere successor occurrence, and
allow inclusion of other closed coalgebras by relative image over
their states. Here inclusion means that their underlying families
merely occur fibrewise. For an arbitrary coalgebra a test over only
its closed points would be too weak. Completing this support would
derive unique maps. This describes a candidate interface, with four
important outstanding checks.

1. The guard is a bounded formula of the classical model. To turn it
   into old entries one must construct the set truncations and the
   families of tests uniformly, encode rows and injections, take
   images for existence and express the negative test by emptiness.
   Even testing Boolean relations rather than arbitrary subobjects
   requires care outside the classical model. A term deciding this
   guard by enumerating relations is neither available nor required.
2. To *derive* the old closure scheme syntactically one needs a
   uniform coalgebra containing the resulting fibres and proofs of
   its guards. For a useful reduction, a path in a hom tree of depth n
   amounts to a boundary of an n-disk. The value there has core the
   space of fillers of that boundary. Thus it would suffice to
   construct the family of iterated homs over all finite boundaries
   and prove the row test on components of each filler space. The
   size estimate in §5 does not construct those terms.
3. A cartesian map must be required at a varying family. Extending
   (nat) indiscriminately would reproduce [O1](directed-universe.md#42-four-obstacles).
   In particular an unconnected proof of the guard on an ordinary
   variable X cannot license a code natural along arbitrary maps of X.
   Closed comparisons avoid that particular counterexample. They do
   not prove the general substitution and naturality theorems.
4. The [gluing argument](directed-universe-mere-closure.md#closed-constants-and-canonicity)
   for mere closure allows enlargement to a convenient bound. Here
   leastness forbids choosing a larger adequate bound at will. One
   must also lift a negative assertion about all relations in the
   comma model. Projecting a relation to just its semantic part
   need not preserve the universal clause about all functions in
   §3. There is no canonicity argument here for the stronger rule.

So there is a genuine last construction **including generation** in
the intended full-size semantics. It can use the inductive model of
ω-categories. The coinduction is on admissible decoded objects.
The construction does not establish that enrichment of the universe
is itself terminal among enriched categories. The [subsequent investigation](directed-universe-last.md) recommends
retaining the literal closure proposal under review.
A particularly conservative use of the result is to interpret the
existing declarations by these last structures without exposing their
minimality to terms.
