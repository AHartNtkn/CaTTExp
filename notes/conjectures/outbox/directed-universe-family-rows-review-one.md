# S139 collection and the first answer

Independent reading at `1276dffb9` of the [sheet](directed-universe-family-sheet.md),
[rows](directed-universe-family-rows.md) and [proof](directed-universe-family-rows-proof.md).

**Verdict.** I would prototype the rule with the qualification in sheet §6
printed at its first use. The uniform estimate and comma lift work at
paper level under the parameterized enlargement and old gluing hypotheses
below. I found no new need for a universe internal to the checker. Firstness
is relative to the entire collection operation. Even the support of a
first answer can depend on that operation (§4 below). The three notes
address a design choice within S139. They do not establish all the tests
in S139 or give a mechanized metatheory.

## 1. What needs to be counted

I use the [parameterized size argument](directed-universe-canonicity-review.md#1-the-size-test-with-nested-signatures)
for the inductive model, in particular its entry enlargement, relative
carrier projections and nested adjunctions. I have not independently proved
those inputs. An accessibility statement in the ambient universe alone
would leave a gap. One needs the small presentations of the *functors*,
including their values on small objects and the comparison to their
ambient extensions. Also, naturality here involves coherent diagrams on
structure **morphisms**. Naturality just on equivalences of structures
would invalidate the compact-generator argument.

Here is how I would expand rows-proof §1. Work with δ ≤ m < λ in the
ambient metatheory. Count codes on sets of bounded cardinality, including
the small indexing diagrams. In the comma fix the entire syntactic
environment on the relevant slots and signatures, including the syntactic
inner solutions and comparison diagrams after substitution. Their choices
are bounded by δ before the semantic lift. The semantic part of a large
auxiliary term environment need not be one of the codes.

For each partial problem retain a code for the parameter category C,
the relevant functors and the earlier boundary diagram. For a pair of
functors U,V out of C choose a regular rank ρ below λ as in the
parameterized argument. With D a small skeleton of the ρ-compact
generators, i its inclusion, U is the left Kan extension of Ui. Thus

    Map(U,V) ≃ Map(Ui,Vi).

The right side is an end indexed by the twisted arrow category of D,
with terms Map(Ud,Ve) at d → e. Choose the small models of these
spaces, with their diagrams, in the smaller presentation. The indexing
simplices and all the entries together have cardinality below λ.
Products, the simplicial replacement and its limit stay below λ by
regularity and strong limit. Equivalently do the whole end in the smaller
universe, with the same mapping spaces on enlargement. For a directed
cell put the disk in its prescribed tensor gap before applying this
calculation and take the fibre at the prescribed boundary. For the
relative calculation include the fixed triangles to G and their faces.
There is no assumption that G preserves function objects.

Only count **realized** continuations among these possible actions.
One need not assert that every natural transformation is a legal term
or defines an admissible nested problem. At each representative move
the next action along the equivalence of earlier diagrams. Its code is
now among the choices just bounded. Retain the whole projection out of
the category of pairs at a nested signature. An equivalence over the
parameter category transports its adjoint and hence the carrier functor
with its action. Taking only the list of objectwise solutions here would
lose precisely the data needed for the next end. The small rank can
vary with this prefix. There are fewer than λ prefixes at each step,
so a single rank for all possible syntax is unnecessary.

Finite trees with finite dimensions, slot placements and arities make
a set of shapes below λ. This count and the induction bound the
supremum of the minimum presentation sizes of the ambient outputs.
Take that supremum together with m, over inputs **at most** m.
It is monotone. Enlargement bounds this very function at every
adequate smaller inaccessible. The function must be fixed across the
finite proof, even when the auxiliary cut grows to accommodate a
later seed. In the comma it can depend on the whole syntactic model.
This proves existence of a lift for each finite proof. It gives no
prefix stability of chosen semantic lifts when the proof is extended.

## 2. Restriction, agreement and readout

In the full model the size condition is invariant along all paths of
pairs of labels. In the comma use the inverse image of G of the
syntactic relation intersected with that condition. I would delete
“the image of G” in rows-proof §3 in favour of the pullback formula
there. No preservation of images is needed. The semantic row at
(k,L,w) includes a syntactic target with relation evidence, a bounded
object M and a map into the corresponding G-fibre. For each bounded
presentation the space of those maps and the equivalences with their
triangles are small. Counting only the components of M would miss
the size of the label groupoid. The total is small by the small family
over this small groupoid. The syntactic packages are classified by
(gen), so [family gluing §4](directed-universe-family-gluing.md#4-a-supply-of-relative-values)
classifies the actual packages with their comparison maps.

The key square is the restriction of the edge relation to a retained
source. Over T the pullback of R along the source already has its
target in T, by the edge constructor and the identification of the
output label with that target by separation. Imposing the target
condition a second time changes nothing by monicity. Both packages
therefore agree over T. In testing a subobject B of T only the source
is asked to lie in B. This proves the missing restriction step in
the comma too. The old restriction proof for runs still needs the
absorption of Run(T). Projecting the first calculation gives the
syntactic first calculation since the relation there is exactly the
specified one. Transport the relation together with the family.

For formation the syntactic entry provides the representation *in
the row*. Forget to the supply to use the triple lemma. Its triangle
identifies the projection of the semantic target with the specified
syntactic target, so the syntactic conjunct of the pullback holds.
The tree gives the size conjunct pointwise at each glued environment.
This suffices for factorization into a union of components, with no
choice of representatives varying over the base. The edge then puts
the target in T. Agreement has the same argument using the overlap
with a variable first-row output. Explicitly, if the second cutoff is
λ₂, then

    m(output) ≤ b(m(input₁)) = b(m(input₂)) < λ₂.

Thus the second triple lemma applies even when the second declaration
was much earlier. Its new comparison map need not be the first one.
Equality of semantic sizes alone would not lift the syntactic relation.
Only the syntax uses the head currently being lifted. I see no new
open naturality or readout case under [the old hypotheses](directed-universe-family-gluing.md#3-inputs-to-the-relative-proof).
The comparison with numerals and free shapes says nothing about
normal forms for arbitrary labels.

## 3. The short universe entry and the test without totals

The seed suffices for nullary formation, including discrete 2. The
total graph gives binary sum over the parameter pair of labels.
Tag pullbacks use ordinary fixed slots. The tag map can appear as
a term in a boundary without giving a new leaf. In the empty list
case use the point. The literal scheme still depends on the visible
[generic point calculation](directed-universe-dependent.md#6-the-generic-point)
for the packed label. Testing a prototype with an explicit map and
point comparison would test the core rule only. The dependent step
uses the given cocartesian family on the directed base after testing
occurrence over its core.

Here is a shorter verification of the exact cut for the **specific
full interpretation**, applicable directly to the four-line entry.
Use a presentation measuring vertices, so a discrete cardinal ν
has size at least ν. Whenever A is retained, the discrete cardinal
m(A) is retained by its row, since that discrete object has a
presentation of size m(A) and b is extensive. Conversely any object
of size m(A) is in the row at that discrete cardinal. Hence for the
first missing discrete cardinal κ the support is exactly m(A) < κ.
Downward closure and the seed give κ > δ. Boolean powers follow
from the ordinary size estimate on a discrete input and 2, and
arbitrary smaller indexed sums from the total graph. These force
strong limit and regularity respectively. For the upper comparison
take the segment at the least adequate inaccessible containing the
seed inside a sufficiently large supply. The common bound and the
package count hold there, sums stay inside, and the old hom detection
handles runs. Firstness gives the upper inclusion. This argument
uses saturation of the **model** rows. It supplies no syntactic
rule for enumerating objects up to a size.

Sheet §4 works with a concrete local space-presheaf presentation on
connected shapes measuring all simplices. Specify this when defining
m. On a least-size representative transport the map to the discrete
component set of the base. Selecting a union of its fibres selects
whole components at each shape, without increasing the number of
simplices. This justifies the restriction inequality for E and for
summands even though the original presentation of the total may be
larger. The ordinal count gives strict growth since distinct ordinals
as ordered categories are inequivalent. Take stage zero to consist
of 1. The displayed recursion dominates each finite stage, and the
total over discrete ℕ dominates every term of this strictly increasing
sequence. Thus the counterexample really uses a closed map of labels.

I ran `python3 directed-universe-family-rows-check.py` and obtained
4,608 comparisons, 1,856 changes off the answer, 2,880 failures for
shrinking the row and 1,744 missed edges. This checks the order
argument only.

## 4. How much leastness survives?

The overlap premise for an arbitrary Z is sufficient. Descend the
three membership propositions along the cover representing the
input in Z. This works without separation of Z. Separation is needed
to conclude uniqueness with the decoding comparison. For two
declared answers agreement supplies the missing premise. Neither
inclusion nor uniqueness follows for a competitor offering only
individual formation instances by this argument.

One can demonstrate actual variation of support. In sheet §4 take
λ to be the first inaccessible above the fixed background. Let σ
bound the sizes in the ω-stage union using b. Choose a cardinal μ
strictly between σ and λ and use instead, **globally**,

    b′(m) = max(b(m), μ).

It satisfies every estimate at every adequate inaccessible, including
λ. All agreements within the second interpretation still hold.
The discrete object of size μ occurs already in the row of 1 there
and is absent from the first answer. The earlier support is closed
under individual finite ordinary expressions on its members by
packing and the bound for b, yet fails comparison from the enlarged
answer. This witnesses the limitation for the smaller signature
without any appeal to definability or a change of background. It
does not contradict the exact cut for the universe with totals.
I would include this example near rows §4 to distinguish uniqueness
for a shared operation from leastness for the ordinary instances.
