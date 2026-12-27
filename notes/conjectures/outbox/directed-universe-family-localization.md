# Two translations for carriers over substitutions

These are concrete cases of the
[restriction test](directed-universe-family-extensions.md#3-a-reduction-for-extensions-with-witnesses).
They use a single parameter telescope Δ with identification
as in that note. Finite lists of different telescopes work
by the same products. Every reference to Δ in a pullback
means matching specified families, never forming Δ as an
object. Work under the presentation and descent assumptions
there. In particular use the image of the family of grades
of **points** of a witness object.

## 1. First. Compute the grades by forgetting the witnesses

Give each operation a finite list of input grades and an
extension of that list by ordinary side parameters. Give
a result substitution into Δ on this extension. Require

1. The result has an input-relative bound for the monic
   rule, with the fixed coefficients of the declaration.
2. On a small part R of grades the side parameters have
   a small presentation J(R) → Rⁿ. On restricting grades
   this diagram pulls back, including the result substitution.
   Use parameters varying by identification. Require the
   presentation on the generic family, with its substitution
   proof. Fixed parameter objects of names and matching two
   grade fields are examples.
3. Instances use one witness at each of the n grades. There
   are no further tests on those witnesses.

Use a finite list of such operations, including n = 0.
First forget witnesses and take the first monic extension
R with those implications. On J(R) all input grades already
occur. Its result thus gives a map t : J(R) → R, unique
with its identification. Now use exactly

    W over R
    J(R) ×_(Rⁿ) Wⁿ → W     over t after projection.

The source is an ordinary open limit expression. Its map
to Rⁿ uses the earlier projection. All J(R), R and t are
fixed at this stage. The case of no inputs uses the terminal
power. If working with a finite interface, require the
occurrence at J(R) by the written entry in the generated
problem. This uses an instance on a previously formed family.

**Comparison calculation.** Let V → S be an outside model.
Put M = R ×_Δ S. The restricted total V_R is V ×_S M,
with map to R. On its operation source, substitution gives

    J(R) ×_(Rⁿ) (V_R)ⁿ
      ≃ J(M) ×_(Sⁿ) Vⁿ
      ≃ (J(S) ×_(Sⁿ) Vⁿ) ×_(Sⁿ) Mⁿ.

Here J(M) has its two maps by the pullback law. The outside
operation gives a witness in V. Its grade is identified with
the result in R by the same side parameters. Pair these to
obtain a witness in V_R. Conversely all instances on the
extension of W have exactly the displayed local source,
by the pullback law applied to their grade matches.
A map W → V over Δ is a map W → V_R over R by the
pullback property. Apply the same property to the two
operation composites with their common result match.
It identifies the preservation cells, including the cells
on the triangles. This is the equivalence of comparisons
needed for first. It works for **any** closed R with these
presentations. The map out of the ordinary first model
therefore has the full comparison property.

**Exact support in the full model.** The support of any
outside model is closed. Over an active instance, pull back
the covers of the input grades by points of V. Their finite
product is a cover, by repeated base change and composition.
There the operation supplies an output point. Membership
in the support descends. Thus R lies in every support, and
the ordinary first answer over R has support exactly R.
This does not choose sections of the input covers. Infinite
positions would require an extra product-of-covers theorem
for this last conclusion.

For example take grades (A : ⋆, B : ⋆) and witnesses of
arrows with those endpoint objects. Give an earlier family
of generating arrows by their endpoints, identities on a
specified family of vertices, and binary composition at a
match of the middle objects. The side parameter of composition
is precisely the middle match, with its automorphisms.
The result keeps the outside endpoints, hence uses one
input field for each bound. The first part computes
reachability up to matching. The second retains the paths
with their bracketings. Associativity can be imposed by
a cell between the two composites over the same endpoints
on matched triples. Its source is the corresponding fixed
matching diagram pulled back against W³. Pullback of
the two composites just calculated gives the required
restriction on its boundary and on the higher preservation
cell. This example uses a telescope with two independently
varying object fields.

## 2. Last. Include even the proposed successors

Take a fixed ordinary observation object D with a grade g
on its points. Take a fixed map N → D and demand one next
state for each element of C = N ↓ D over the observation,
with prescribed grade h on C. For simplicity take D and
C to vary by identification, for example use spaces of
observations and branches. The original state grade must
agree with g at its observation. Allow the proposed h
to be impossible for any observation.

Complete the union of g and h to obtain R. This uses only
two supplied small diagrams. Write their naming maps as
g′ and h′. The local last signature is

    p : W → R,   d : W → D
    p ≡ d followed by g′
    s : N ↓ W → W
    s followed by p ≡ (N ↓ W → C) followed by h′.

Here the extension uses d. Its map to C applies d to the
state and keeps the displayed arrow. The two cells start
at W and its permitted extension respectively. The grade
of every outside state factors through R by its observation.
The map on states with the restored grade has the same d,
hence the same comma source up to the canonical identification.
The successor equation restores the match for its target.
On comparisons the identification preserving d induces
the map of comma sources. The required squares are exactly
those for s and its equation. All extra choices of names
with their matches cancel by uniqueness. This proves the
last test of the restriction lemma.

For a two-grade check give only a red observation, with
one mandatory branch proposing blue, inequivalent to red.
The local signature is well typed. Any point of W would
supply a successor with both grades, so W is empty in the
full model. Adding a blue observation with no branch allows
a red root followed by a blue leaf. Restricting the list
of branches to ones landing among observations before
forming last would incorrectly permit a red leaf in the
first example. Enlarging the grades to include all proposed
successors avoids any viability test in the grammar.

## 3. Scope of the calculation

The two translations build the small part before invoking
ordinary §6. In first it is generated from the result
substitutions. In last the observation bounds it and we
enlarge it for typing. The operation instances in §1 have
a genuine small presentation on that part. The unrestricted
object-indexed constant in the
[counterexample](directed-universe-family-extensions.md#5-why-bounding-the-parameters-alone-fails)
fails exactly this test at n = 0. The universe uses only
the monic stage, where the presentation of all operation
instances on R is unnecessary. These are paper translations,
conditional on the indicated family constructions. They
give no general decision procedure for finding such data.
