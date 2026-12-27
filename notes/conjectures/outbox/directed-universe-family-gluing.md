# Existence and relative canonicity for family carriers

For the [proposed rules](directed-universe-family-carriers.md) with
the [checked signature data](directed-universe-family-signatures.md).
This is a direct argument. Using a larger classifier to interpret
the syntax would prove a consistency result, but by itself would
give no way to return the comparison to a numeral to the original
syntax.

We distinguish the fixed ordinary theory, a full classical model,
the term model with the new closed heads, and the comma used in
the proof. A model may use a larger size than the chosen bound.
There is no hidden input object of the new rule containing all
possible values. The model construction below needs the full
classical semantics with choice and sufficiently many inaccessibles.
The relative argument uses the old paper inputs stated in §3.

## 1. Two internal restriction lemmas

Work for the moment over a separated family S, writing a family
name also for its groupoid of labels. Suppose Γ(S), O(S) and D(S)
land in S with decoding comparisons. Every summand of Γ thus gives
a graph on S. O,D do likewise with the parent as input. For a
subobject B write S|B for the restricted family. Use Run_S(B)
for the greatest part of S observing B and recurring in itself,
as in [the first test](directed-universe-family-carriers.md#4-the-first-test-uses-only-the-candidate).

**Restriction of productions.** Closure of B on the ambient graph
is equivalent to Γ(S|B) ≤ S|B. Indeed the object of premises on
the ambient graph is the locus where all inputs occur in S|B,
since the input labels are determined over their values. The
two [restriction proofs](directed-universe-family-signatures.md#2-productions)
identify the support of these outputs with Γ(S|B). This statement
applies to any subobject B of any intermediate separated carrier
T ↪ S. The proof compares outputs, without asserting that the
spaces of parameters are equal. For O,D the same statement follows
from their restriction equivalences.

**Restriction of runs.** Let T ↪ S be closed under O,D and contain
Run_S(T). For B ↪ T,

    Run_T(B) ≃ Run_S(B)   over S.

A T-run gives an S-run since its positions are unchanged. In
the other direction Run_S(B) lies in Run_S(T) by monotonicity.
So all its states land in T. Restrict the comparisons to T by
monicity and the base-change data of O,D. This gives a T-run.
Both answers are monic. It is crucial here that T has already
absorbed Run_S(T).

Let T be the ordinary mixed first carrier computed on the graph
of S. It is closed under the required operations. Its own
ordinary first test is invertible. Indeed the test gives a
subobject B of T closed for the restricted problem. By the two
lemmas this is an algebra for the original problem on S, so T
maps into B over S. As both are monic this is an inverse. Also
T ≃ Run_S(T): the generating O,D entries supply a coalgebra,
and the run entry is the reverse inclusion. All these arguments
use ordinary first and last operations on a fixed graph. They
work in the comma whenever the corresponding old constructions
are available there.

## 2. Full-model existence

Choose an inaccessible κ below the ambient cutoff containing the
fixed coefficients, the background presentation data and any
fixed bound family of a standalone last problem, including its
total. This choice is made for the proof. It does not enter a
signature. Use the replete groupoid S of κ-small objects with
tautological decoding. It is ambient-small by the presentation
calculation of [the classical model](directed-universe-coinduction.md#4-the-last-structure-generates-the-qualifying-family).
By the bound and restriction checks all production outputs for
S land in S, and O,D take S to values in S.

For a standalone last problem with bound R take the ordinary
last predicate on S with guard O landing in R and transitions
D. For a mixed problem take the ordinary T of §1. Take the
decoding restricted to the resulting subobject. The first test
for T holds by §1. For either case, an outside coalgebra has
κ-small observations by the fixed bound or by T ↪ S. Its
values are κ-small by the [hom detection check](directed-universe-family-signatures.md#3-observations-and-successors).
It therefore maps over decoding into S. Its image there satisfies
the guard and is closed under the specified successors. Indeed
these are inclusions into subobjects, verified after the state
cover and its restriction to the positions. It lands in the
ordinary last predicate, respectively Run_S(T) = T. The cartesian
comparison is unique with all identifications by separation.
This verifies (last) on all outside test families, regardless of
the size of their bases in the ambient model.

Changing the proof bound changes neither answer up to the
specified equivalence. For the standalone case compare both ways
by terminality. For the mixed case use the [absolute first comparison](directed-universe-family-carriers.md#5-absolute-first-comparison).
The argument does not require that an arbitrary solution supplied
as a competitor be small at the chosen proof bound. In particular,
one cannot establish independence just by checking firstness on
the one graph used in the construction.

For the universe example include ℕ, 2, the seed, components, powers
by 2, subsets by characteristic maps, dependent totals and pushouts.
The [least cut calculation](directed-universe-relative-last.md#5-instantiating-the-requirements)
applies to T on S, choosing κ above the first adequate bound if
needed. Thus the result contains exactly the categories below that
first bound. In particular, **the general existence rule costs at
least an inaccessible** in the stated full-model reading for a
single such solution. Directly, take the least missing discrete
cardinal of the solution. Downward closure, powers and sums make
it uncountable, strong limit and regular. The hom and component
operations force the seed to fit. This lower bound concerns the
full semantics. It is not a proof-theoretic lower bound in all
models. In a hierarchy take successive bounds above the already
constructed data. No internal infinite sequence follows.

## 3. Inputs to the relative proof

Use the [old comma and readout assumptions](directed-universe-gluing.md#inputs-and-scope)
for the inductive model. In particular the following facts are
needed.

* Ordinary first and last signatures, including nested sources,
  based carriers and property data, compute in the comma with
  prescribed syntactic projection. Finite limits, invertibility,
  products, groupoids and the walking-arrow hom calculation have
  the componentwise properties used in the [positive proof](directed-universe-positive-last.md#4-the-relative-gluing-argument).
  For a semantic point we can use its comparison to a syntactic
  point as a glued environment. The relative image of a glued
  representation gives mere semantic occurrence in the input
  direction. The relative size lemma applies to the old signature
  grammar, with all fixed coefficients small.
* Use the old interpretation of parameterized proofs at arbitrary
  environments and the old syntactic path and readout lemmas at
  the stipulated free shapes and ℕ. The old rules include no
  choice of representatives of covers. The constructions in §1
  need the old laws of groupoid images, including stability,
  and the ordinary computation of equivalence data over a base.
* Take the term model of the finite declaration list, closing
  it under the two mandatory last tests for each answer. These
  are the tests at the answer and at the enlarged source in
  [§3](directed-universe-family-carriers.md#3-why-the-last-comparison-suffices).
  They use only the already appended generating data. Use the
  separated-family proof before the ordinary first test. There
  is no use of an open instance on the variables of a signature.
  The size of the syntactic point objects is bounded as in the
  old proof before choosing the new semantic bounds.

None of these inputs says the new initial or terminal problem
already has a solution in the comma. In fact we only need to
lift the particular closed data of the syntax. An arbitrary
unspecified competitor in the comma need not have a syntactic
comparison to the answer.

## 4. A supply of relative values

Write F_s over K_s for the syntactic answer at a new block.
It is separated by the two tests. Its base and total have not
yet been lifted. Let G denote the old syntactic points functor.
Choose κ above the syntactic presentation, the semantic values
of the fixed coefficients and any fixed bound family. Form a
glued family S with syntactic part F_s and semantic labels

    (k in G K_s, L κ-small, w : L → (G F_s)_k)

and equivalences of triples. The semantic decoding is L with
comparison w. This is an auxiliary glued object, not the proposed
lift of the first answer.

Two consequences of the [relative representation calculation](directed-universe-closure.md#canonicity-for-the-revised-rule)
are worth distinguishing.

1. For a glued family X over I with κ-small semantic fibres,
   if X_s has a cartesian comparison to F_s then its glued
   representation projection for S is invertible.
2. S is separated internally. Apply (1) at S itself. Over its
   labels the identity is a section of that invertible projection,
   which is the diagonal criterion for separation.

Indeed the syntactic representation projection is invertible
because F_s is separated and a comparison was specified. Over
a semantic i and a point of G of that syntactic representation,
write X_i for the semantic fibre, u for its comparison, and e
for the equivalence on G-fibres obtained by evaluation. The
remaining data are

    L small,   w as above,   h : X_i ≃ L,   w h ≡ e u.

The triangle contracts the choice of w at fixed L,h. The pairs
L,h contract by semantic univalence. The calculation with a
groupoid parameter gives the relative comparison, since maps
and both inverse laws are tested with their triangles. It does
not assume G preserves all exponentials. In particular the
semantic family of bare L's need not be univalent. That would
forget k,w and give the wrong result.

## 5. Lifting the mixed problem

Use §4 to classify Γ(S), O(S), D(S) in S. In syntax these
comparisons exist by (gen) and separation at F_s. In the semantic
part all their values are small. For Γ this uses the bound at a
generic instance. Its inputs occur in S by the supplied old proof,
so the input direction of the image result applies. The semantic
total of S is never used as a small coefficient. Apply §4 also
to the family of input values. Occurrence gives semantic smallness
by the same image lemma and a syntactic comparison by separation.
This supplies the input map of the graph over all positions.

Use the ordinary mixed first signature **in the comma** on this
graph and call the resulting restricted family T. Its projection
in syntax is the ordinary first calculation on F_s. The maps into
F_s used to label the graph agree with the prescribed ones by
separation and classification of the same diagrams. Transport the
ordinary comparison along these identifications if necessary. By
the syntactic (first) test the inclusion T_s → F_s over decoding
is an equivalence. Thus T, unlike S, is a lift of the answer
satisfying both (gen) and its own (first) by §1.

To use exactly the requested syntactic projection, transport T
along that equivalence. Concretely keep its semantic base and
total, postcompose the comparison arrows by G of the two
equivalences and use their triangle. This is an equivalence
of glued families with the indicated syntactic part. Transport
the entries using the old path rule. They are properties, so
their syntactic components agree with the supplied witnesses.
The same observation applies to the initial two last tests
by separation and the specified comparisons into the answer.
This is transport of an interpretation, not a conversion on
expressions.

For a subsequent closed (last) instance X, its syntactic map
to F_s comes from that very instance in the term model. Its
semantic observations are small by their glued membership in
T. Its semantic homs satisfy the same detection test as in §2,
using glued generic points, the one-way image calculation and
the component argument. Thus X has small semantic fibres.
By §4 there is a glued classifying map to S. The image in S
has observations in T and recurs in itself. This assertion is
internal in the comma, since it uses the actual glued coalgebra
proofs and restriction along a cover. It follows that the map
lands in Run_S(T) = T. This gives a cartesian map into T.
Its space is contractible since T is separated. Consequently
the prescribed inverse data for Cart → 1 lift, including the
comparison with the syntactic witnesses. Choosing the entire S would
already suffice for (last) with premises lifted for S, by size
detection and §4. It is **(first)** that can fail. With only a
point production, identity observation and no successors, the
image of the point label is closed since Run is identity. But S
also contains the empty semantic decoding over that syntactic
label, using the empty comparison map. This cannot be in the
image, by the semantic image bound and the decoding comparison
at the point production.

## 6. Standalone last and readout

For fixed R classify just D(S) in S. The syntactic comparison
comes from successor closure of the answer. Use the proposition
O(S) ≤ R **fibrewise over the states**, without requiring that
all of S pass. Take the corresponding ordinary last predicate
in S. In syntax it is all of F_s because the answer is already
a coalgebra. The same transport and comparison as in §5 now
work. A closed competitor has small semantic observations by
the original choice of bound on R. Its semantic values are
therefore small and it maps into S, then into the last predicate.

In both cases each new head is closed. Its clause in the old
interpretation uses the fixed value at both ends of an environment
path and the constant cylinder, also for finite diagrams. There
is no new open (nat) case. Iterating the lift gives the old
relative readout in the syntax with the actual declarations,
under the inputs of §3. No saturation by temporary raw choices,
elimination of dependent presentations, or return translation
from a theory with an extra higher universe is used. This is
a proposed relative canonicity proof for the stated grammar.
It is not a mechanization or an independent validation of the
old gluing inputs.
