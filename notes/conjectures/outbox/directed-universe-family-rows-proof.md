# Why a whole row fits

For [collection in a first signature](directed-universe-family-rows.md).
Two issues require proof. Pointwise smallness of each new
definition does not bound their collection. Even if the
collection fits, the comma interpretation of a later definition
has to land in the **first restriction**, not just the auxiliary
supply of triples. Here are the arguments, relative to the
same old presentation and readout results as in
[family gluing](directed-universe-family-gluing.md#3-inputs-to-the-relative-proof).

## 1. A uniform version of the ordinary size lemma

Fix the background presentation data. In the comma fix the
syntactic model of the finite proof under consideration,
including the object of points functor G on the required
syntactic data. Take a size δ bounding the background data
and, in this second case, all the syntactic presentations
and their G-values. As in the original proof these are chosen
before assigning semantic values to the new heads. Use the
inductive model and the small presentations and universe
enlargement of the [parameterized size argument](directed-universe-canonicity-review.md#1-the-size-test-with-nested-signatures).

For each object A use the least infinite cardinal bounding a
presentation up to equivalence, increased to at least δ.
Call it m(A). In the comma apply m to the semantic part.
For an inaccessible λ above δ and a cardinal m below λ, the
following have a **common bound strictly below λ**.

* All outputs of finite ordinary trees from inputs of size
  at most m, allowing transport.
* In the comma, all semantic parts of such outputs, allowing
  all compatible comparison maps and the indicated syntactic
  data. All term boundaries satisfying the old naturality
  result are allowed.

Here is the counting step. Objects presented at size at most
m have fewer than λ representatives by coding their small
presentations. Thin to representatives up to equivalence.
Maps into fixed G-values from those objects also constitute
fewer than λ choices up to presentation. Fix one finite
**shape of a derivation of the object grammar**, retaining
the entry types, nested signatures, slot positions, dimensions,
and the sizes of the finite diagrams for the entries. Erase
the actual terms in ends. There are fewer than λ such shapes
even allowing all finite arities and all finite heights.
Work on each shape by the parameterized induction just cited.

At a partial structure presentation already chosen, the source
and target of the next comparison have small accessible
presentations. Natural comparisons between them form a space
with a presentation of size below λ. Indeed choose a common
accessibility rank below λ. Restriction to the small full
category of compact generators at that rank is fully faithful
on filtered extensions, by the left Kan extension formula.
On the generators the relevant mapping spaces between small
values are small. Take the end with its simplicial comparison
data. A directed boundary can equally be recorded as a map
out of the prescribed finite walking-cell diagram with the
specified boundary. The same estimate applies in the relative
categories over the fixed G-values. It is not necessary for
the auxiliary data **used to write a term** to be bounded.
What must be small is the space of possible actions between
the already presented functors.

For each such choice the entry step and nested adjunctions
of the cited argument give another small presentation below
λ, with agreement on enlargement. Taking representatives of
comparisons suffices. Changing one along an identification
transports the remaining partial problem and its universal
solution, including boundaries. At a nested entry carry along
the whole parameter projection, so this count does not take
a product indexed by all possible large interpretations of
the outer sorts. Regularity and strong limit give fewer
than λ possibilities at each finite step. Repeat for the
outer tree of expressions. The union over the shapes has
size below λ, and so does the supremum of the sizes of its
results. Arbitrary transport changes no least presentation
size.

Choose **one** function b(m) dominating the resulting sizes,
monotone in m, with b(m) below every adequate inaccessible
above m. For example take the supremum of the least sizes
of the possible results for all inputs of size at most m,
including m itself, in the ambient interpretation. The
preceding count at each smaller inaccessible applies to
these ambient results by enlargement. For the ambient bound
itself use that same count there. Use one function for all
declarations in a proof, including declarations made later.
There is no requirement that the full and comma interpretations
use the same function. The assertion would fail for a rule
allowing an arbitrary variable object as a nullary output.

## 2. The full interpretation

Use the auxiliary separated family S of λ-small values as
in [full-model existence](directed-universe-family-gluing.md#2-full-model-existence).
On a pair A,B of values set

    R(A,B)    iff    m(B) ≤ b(m(A)).

This invariant condition defines a subobject. All targets of
a fixed input fit strictly below λ with a **common** bound.
The space of representatives, the space of equivalences and
the total therefore fit below λ as well, by the same counting
of presentations. Compute the three extra graphs on S.
For this step the **whole** row on S is used. Classify the
two new output families by S. Let T be the ordinary mixed
first predicate for all the graphs.

For every A in T the entire row on S lies in T by the first
extra constructor. Consequently restricting both variables
to T leaves each row at a retained input unchanged, including
its total. In applying the first test again inside T, all
three new graphs with inputs in a subobject of T give the
same outputs as on S. For the two packaged outputs this
uses the row at T, without recomputing it inside the test
subobject. This is the extra restriction lemma needed in
[family gluing §1](directed-universe-family-gluing.md#1-two-internal-restriction-lemmas).
The old restriction and run arguments prove the same (first)
and outside (last) as before.

Every later (formation) lands in the specified row of S by
§1, hence of T. On a common input of two answers the bounds
agree. Every target lies below both auxiliary cutoffs and
is retained in both by the constructor. This gives (agreement)
including transport over the parameter groupoid. This also
shows why choosing unrelated upper bounds separately at each
declaration would not prove agreement.

For the worked finite universe list the old least adequate
inaccessible still gives the answer in this model, provided
it exceeds the background data. Its segment inside S is an
algebra by §1 and the row count applied at that smaller
inaccessible. The converse inclusion is the old least-cut
argument on the finite rows. A new inaccessible for each
member of a universe is not needed.

## 3. Lifting the answer in the comma

Use the [auxiliary triples](directed-universe-family-gluing.md#4-a-supply-of-relative-values)
S over the actual syntactic answer F_s. For two triples take
the syntactic relation R_s on their syntactic labels. On
semantic labels take the subobject given by **both**

1. the image of G of the specified syntactic relation on
   the labels, with its comparison,
2. the inequality of §2 on the semantic decodings.

Equivalently pull G R_s back to the pair of semantic labels
and intersect with the inequality. G preserves the finite
limits in the monicity test. This gives a glued subobject
with the prescribed syntactic projection. Keep the maps w
of the triples. Discarding them destroys the relative
classification property.

For a fixed input triple the semantic row and total are
small. The choices of syntactic output and relation evidence
fit by δ. The choices of L, equivalences, and w into the
corresponding G-fibre are bounded by the common size estimate.
This assertion concerns an individual row, never the whole
supply. Its two packaged outputs have syntactic classifications
by (gen). The triple lemma now classifies them in S.
Use the old proof on the other graphs. Compute T in the
comma. The row restriction lemma of §2 holds internally
since it uses only the edge constructor and monicity.
Hence T passes its own first test. The projected calculation
is the actual syntactic first test, with its graph labels
identified by separation. Transport as in
[the mixed lift](directed-universe-family-gluing.md#5-lifting-the-mixed-problem),
including the relation by pullback along the equivalence.
The outside last proof needs no change.

## 4. Lifting the new uses

For (formation) the input is a **glued label** of T over
the parameter. In syntax the requested entry and separation
give a map into the indicated row with its comparison. Use
that syntactic map in the triple lemma for the proposed
output. At every semantic parameter the premise tree is
interpreted in the glued environment given by its comparison.
The bound of §1 shows that the semantic output fits the
inequality for that very input. Hence the resulting label
in S lies in the glued row. The syntactic part of this last
assertion is supplied by the syntactic map with its triangle.
The edge constructor puts it in T. This gives a section,
thus the required inverse of the image inclusion. Only the
syntactic half uses the new head under interpretation.

For (agreement) start with the family on the first row
pulled back to the overlap, with a further variable output
label of that row. Its syntactic map to the second row
comes from the specified syntactic agreement and separation.
Its semantic decoding fits the second auxiliary bound
because the inputs are identified and b is common. Use the
second triple lemma and its relation exactly as above. The
second answer may already have been interpreted long before
the first. Its edge constructor still sends this output
into the second restriction. This proves agreement in either
order. All conclusions are properties, so they lift with
the given witnesses. The two proofs add only closed entries
with the constant cylinders of the original readout proof.

This gives relative canonicity under the old hypotheses.
In particular the argument does not use full closure for
the unmodified finite solution, a least ordinary-expression
predicate on syntax, or a transfer of the sheaf countermodel
to the new rules.
