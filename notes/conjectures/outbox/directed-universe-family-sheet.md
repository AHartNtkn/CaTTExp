# A family signature on the sheet

Design recommendation for [S139](directed-universe.md).
Keep the old eleven assumptions as they stand. Extend the
range of first and last problems to families, with one further
principle about **collecting** the results of ordinary
constructions. Here is the version I would take to review.
It is a proposal in outbox. Nothing here changes the spec
or makes the current checker accept a new head.

**After review.** [Reading one](directed-universe-family-rows-review-one.md)
and [reading two](directed-universe-family-rows-review-two.md)
support prototyping this version under the stated hypotheses.
The second shows that changing the operation can change the
universe itself. For leastness independent of that choice see
[induction with tests](directed-universe-family-tests.md).
See its [first](directed-universe-family-tests-review-one.md) and
[second](directed-universe-family-tests-review-two.md) independent reviews.

For a later alternative with positive firstness, replace collection
by the [relative image of a scheme](directed-universe-family-image.md).
Its elimination rule takes uniform cases. The
[checking note](directed-universe-family-image-checking.md)
separates that proposal from a weaker finite implementation.

## 1. The short reading

In an ordinary signature the unknown is an object. For a family
problem the unknown is a map F → K with K a groupoid. A comparison
is a map on the labels **with** an identification on the values.
Use the usual representation groupoid and its relative image.
Thus “occurs” is a property and all the diagrams below have
ordinary types.

* **First.** Give ways of making a value from a family of inputs.
  Close under the given operations. Every subfamily closed under
  them contains the answer.
* **Last.** Give observations and successors at a value. A
  family whose observations occur in the specified bound and
  whose successors occur in itself has a unique comparison to
  the last answer. The answer is such a family.
* A last operation may be a source of a first problem. Its
  bound is then the family being generated. Retain the outside
  comparison. In the first test at a predicate B, admit a state
  if it can keep observing B and continuing in the same run.
* **Collection.** A first problem can ask, at each input, for
  a family containing the values of ordinary definitions from
  that input. Generate all its values, its label object and
  its total. The same input gives the same collection up to
  comparison in any two such problems.

These sentences abbreviate the [carrier rules](directed-universe-family-carriers.md),
[finite checks](directed-universe-family-signatures.md) and
[collection rule](directed-universe-family-rows.md). There are
three mathematical commitments here, even if the first two
are printed next to the corresponding object rules. The
size strength is real. In particular collection is an assumption
beyond the worked finite problem, as witnessed by the
[separation argument](directed-universe-family-sheaves.md#8-one-specific-independent-judgment)
under its inputs. The last sentence of collection is a
substantive uniformity requirement.

## 2. The universe entry

Write the following **as a library definition**. The lines
name packages of ordinary data. The only parameter is the
previously given closed object A.

    First family F
        A occurs
        collect ordinary constructions
        take the total of a family on a value, with values in F
        admit the last problem observing Core and continuing at Hom

The answer has a label groupoid K and a map F → K. The entry
for totals is the [single graph](directed-universe-family-signatures.md#2-productions)
on an arbitrary family. The last line uses the two elementary
checks there. The last problem also includes taking observations
and successors of members. Use the old classifier on F for
the directed object and its evaluation family. Use the
[operator construction](directed-universe-operators.md) for
the oriented version. Neither changes this entry.

**Why no separate constants or binary operations?** The
seed gives a label by occurrence and derived separation.
At that label take nullary ordinary expressions to get
0, 1, 2 and ℕ. To add two arbitrary labelled values, take
the diagram on discrete 2 with those two labels in the
given-family classifier. Its total is their coproduct by
disjoint stable sums. Do this once on K × K with the two
projections. This gives a binary operation on labels
with comparison. Consequently the [packing proof](directed-universe-family-rows.md#3-full-literal-closure)
applies. There is no circular use of a coproduct operation
on labels in obtaining 2. The same proof now gives every
other ordinary operation, including the original finite
list. The full literal dependent rule follows. Use the sum
of K and the total of F as the next seed if both are wanted.
Merely declaring another answer does not make it larger.

One can take identity observations and no successors if
only the positive closures are wanted. I would keep Core
and Hom for the mathematical example. They give a useful
way to recognize a new family without a presentation of
its values. The two alternatives are different signatures.
No switch in the meaning of a file is involved.

## 3. What writing a proof costs

Consider the application of an ordinary first signature
with two external coefficients L and M, for example the
pushout of a span with both legs L → M. In a parameter
groupoid P suppose the coefficients have labels l,m : P → K,
with their identifications. The legs are the actual maps
and may mention any earlier declarations.

1. Apply the binary operation to l,m to obtain a : P → K.
   Use the map to 2 on the sum. The fibres at the two points
   present L and M from the one value at a.
2. Use these two trees at the fixed slots of the pushout.
   The terms on the legs need only their ordinary typing.
   Give the identification of the requested fibre with
   this pushout.
3. One closed (formation) now gives occurrence in the row
   at a. Forget the row condition and apply separation.
   The result is a map P → K with its decoding identification.

The same instructions apply to a mutual or nested signature.
For example the [independent predicate](directed-universe-family-sheaves.md#8-one-specific-independent-judgment)
uses the two fixed objects D′, E′ and 1. Pack the three.
At the last source use the old map E′ → D′ in the extension.
The recursive proposition is a bound sort and costs no
membership proof. The one use of (formation) now puts the
predicate in the row. The countermodel of the old list
would have to put a discontinuous value in a continuous
row and in the answer. Its former algebra fails precisely
that requirement.

For a dependent total the user supplies B → P, X → B,
the lift data, and the two presentations with the usual
external occurrence witnesses. The expansion uses at most
two new (formation) instances, one over P and one over
Core(B), then the fixed graph. On a directed base no choice
of transportation of a nonfunctorial construction is made
for the user. If that transportation is needed, it is in
the given family. If a chosen presentation is written only
at a generic point, the [visible term argument](directed-universe-dependent.md#6-the-generic-point)
is used for the packed label map. For a checker test today
I would supply the map and its point comparison explicitly
rather than assume an implementation of that argument.

**Induction.** For an inclusion of the universe at A in
the universe at B, give occurrence of A in the second
family. At a common input the rows agree. Totals transport
by the given-family theorem. The last step applies the
second outside comparison to the runs of the first answer
whose observations already occur in the second. The
[comparison proof](directed-universe-family-rows.md#2-why-this-is-first)
now gives the map with decoding identification, uniquely.
The same proof compares nonconsecutive declarations, including
a later seed that turns out to belong to an earlier family.

For a general invariant on labels one has to prove it for
the **whole** collection at a label satisfying the invariant,
including the two objects packaging the collection. There is
no case split on source code. For example being the value
of a closed definable expression is not an available induction
invariant just because every expression has an introduction.
This is the most material cost to a mathematician using
the recursor.

## 4. A strict test of generality

Omit totals and the recursive last operation. Use identity
observation, seed 1, binary coproduct and collection. This
asks for a collection closed under finite ordinary definitions
with parameters. It has the same packing argument. It need
not be a universe closed under families.

Here is a model calculation using the [specific bound b](directed-universe-family-rows-proof.md#1-a-uniform-version-of-the-ordinary-size-lemma).
Take a large inaccessible λ for the auxiliary family.
Start with 1 and iterate the indicated operations on supports
for ω stages, retaining earlier stages. At each step take
the *whole* rows and their two packaged outputs in the
auxiliary family. Each stage has fewer than λ representatives
of size below λ, by the common row estimate and regularity.
The union is closed since each instance asks for only one
or two inputs. The component of the last problem adds nothing.
Thus the union is the first solution. Its least presentation
sizes are bounded below λ. They have no maximum. For a
retained input with row bound c, that row includes all
ordinals of cardinality at most c viewed as ordered categories.
There are at least c⁺ distinct equivalence classes. Its
label object, itself retained, therefore needs size greater
than c. In particular, starting with 1 and repeatedly taking
the label object gives increasing sizes.

In fact there is a **closed** counterexample to total
closure for this smaller problem. Use the number recursor
on its label object with

    x₀      the label of 1
    xₙ₊₁    the label of R_{xₙ} ⊔ E_{xₙ}.

Both operations on the right come with actual maps on labels
and decoding comparisons by separation. I claim the size
m of the decoding at xₙ bounds all sizes at stage n. At a
successor the rows of all inputs of size at most m are
restrictions of the row at xₙ by monotonicity of b. They
are unions of components, and their totals are restrictions
over those components. In the fixed presentation a restriction
to a union of components of a groupoid, or of a category
over a groupoid, needs no greater size. In a space-presheaf
presentation restrict each space to those components by
evaluation of a vertex. The choice of vertex is immaterial
on a connected pasting shape since the target is a groupoid.
Equivalently decompose into coproducts over the discrete set
of components of the base. The same bound holds for either
summand of a disjoint sum. Thus xₙ₊₁ bounds the packaged
outputs. It also bounds b(m) by the ordinal argument. This
covers all row values and binary coproducts by the uniform
estimate with two inputs. This proves the claim.

Pull the decoding back along the resulting map from ℕ.
Its total would need size at least the supremum of those
strictly increasing bounds, by restriction to each summand.
No stage has a member of that size. This is a family on an
admitted base with a **map of labels** for its values. Thus
even at closed diagrams the total production matters.

## 5. Checking and the cost of the rule

Use the [stated preferences](../../stated-preferences.md#3-the-preferences-p1p14)
and the [CaTT audit](../../catt-aesthetic-audit.md#1-what-catts-aesthetic-consists-of).
In particular the interest of an instruction like “collect”
depends on the check underneath it.

* **Closed data.** Record each finite generic proof with its
  explicit prefix and its supplied substitutions. Keep the
  generating problem, the two initial outside tests, the first
  test, each further outside test, a formation and a comparison
  of two collections as closed data for old heads. For agreement
  it suffices to allow a head indexed by the two earlier blocks
  when needed. There is no quadratic scan of the table at
  generation. This lazy presentation gives the same derivations
  allowing extensions, since the overlap diagram uses just
  the two declarations. No name acts back on an earlier proof.
* **One local check.** At a bound in a production or observation
  use the [finite format](directed-universe-family-signatures.md).
  At (formation) reuse its ordinary part with one coefficient
  and no total clause. A node supplies an old identification
  and an ordinary signature derivation with the child proofs
  at its external places. Recurse on the supplied finite data
  only. Each leaf has the prescribed coefficient or is the
  result of a nullary construction. Check raw boundaries and
  the shorter contexts. No normalization, search for a
  bound, test of semantic variance or computation of a
  cardinal is involved. A new object mentioned only as a
  term in an end costs no certificate at that position.
* **Ordinary judgments.** Subobject, occurrence, comparison,
  compatibility of graphs, first and run predicates expand to
  old contexts and terms. The extra trees are data in side
  conditions, not a second typing relation on open terms.
  Substitution goes into the use of the resulting closed
  head only. Reindexing a presentation inside a new proof
  carries the old tree and its displayed comparisons. A
  declared projection has one recorded type over the preceding
  projections. The usual induction on head use therefore
  gives weakening, substitution and uniqueness of type.
  Checking supplied instances is decidable relative to the
  ordinary checks. This does not settle inference of implicit
  presentations.
* **Cost.** In addition to the family rules, collection uses
  one relation on the pair of labels, two occurrence entries
  for its projections' families, three ordinary constructors
  in the first test, and the two schemes (formation) and
  (agreement). All equations are cells. The ordinary signature
  discipline is unchanged. Graph restriction and observation
  proofs remain real work for a library author. For the
  universe example only the seed changes from use to use.
  An explicit shared expansion of the total graph can be
  kept in the library. No kernel case recognizes this graph.

**Rejected simplifications.** The finite list alone fails the
[limit test](directed-universe-family-limit.md). The earlier
[free later production](directed-universe-family-closure.md#3-allowing-later-productions)
does not justify firstness of the same answer. Declaring
that each row is already closed under ordinary expressions
on arbitrary row members would make each external-slot check
a single occurrence test. It is stronger than needed. The
weaker tree already exists for other family checks. Conversely
a list of unrelated bounds would lose comparison under a
change of presentation. Agreement is the cost of treating
collection as one operation in different problems.

**Finite audit.** The [support program](directed-universe-family-rows-check.py)
checks 4,608 pointed examples against all their closed competitors.
Of these, 2,880 give the wrong answer if the tester first
cuts a row down to the tentative predicate, and 1,744 lose
required outputs if only the packaged outputs are used in
problems without fibre closure. It also checks 1,856 changes
outside the retained inputs. The two package functions here
are arbitrary operations on subsets. This tests the order
argument alone. The [earlier program](directed-universe-family-check.py)
tests the independent issue of outside runs.

## 6. Decision

I would use this as the design for a prototype if the aim
is to retain induction. The two things worth testing in
formalization before adoption are the compact-generator
count in [the relative proof](directed-universe-family-rows-proof.md)
and the cost of elaborating the total graph and the variable
label comparison. The proof is at the level of the older
paper inputs. It has not had an independent reading. The
reviews of the earlier family construction do not cover it.

The new commitment is that the results of ordinary definitions
from a given input **can be collected together**, compatibly
between problems. The bound can include additional values.
The first answer is determined for that common operation,
not by the text of the ordinary definitions alone. I would
state this qualification next to the rule. It is what makes
induction finite, and hiding it would make the surface
promise more than the kernel proves.
