# Calculating the request presentations

Applications of the [common test](directed-universe-family-admissibility.md).
These are full-model proofs. In particular a small external
diagram in the argument need not be named in the old syntax.

## 1. First over objects

Use the [four entries](directed-universe-family-extensions.md#6-universe-and-status)
of the proposed universe, including the projection cell.
Work in the full classical interpretation with the previous
[bound assumptions](directed-universe-family-unified.md#6-existence-and-the-conditional-intersection-proof).
Fix a working inaccessible λ above the seed and fixed data,
with room in the ambient model for the space R of objects
of size below λ up to equivalence, their decoding and small
powersets of the set of their components. R is a test part
in this proof. No universe parameter occurs in the signature.

**Restriction.** External-slot formation preserves R by
the ordinary size lemma. For the comma entry the
[identity pullback calculation](directed-universe-family-contexts.md#2-exactness)
gives precisely the required bound. A target restricted by
matching with R therefore has all the operations on the
restricted inputs. Conversely on an extension by empty
fibres an active input must lie in R. The output then lies
there too. Factoring a comparison through the restriction
keeps the matches. It preserves the operations and their
cells uniquely over the carrier comparison since the target
has the projection cell. This proves the first test against
arbitrary targets, including ones exceeding λ.

**Presentation.** Let I be the set of components of R.
For each permitted pointed instance on R retain just

    (S, i) in P(I) × I

where S is the set of components hit by all its input
positions and i is the result component. Take the subset J
of realized pairs, including the seed with empty S. This
uses external separation on a small set, with the same
quantification over actual instances as in the intersection
argument. No bound on the number of presentations of a
pair is needed. In particular different formation derivations,
large parameter spaces and arbitrarily repeated positions
are harmless here.

Why is passing to components legitimate? A local carrier
W → R with the projection cell is a subobject of a space.
Let U ⊆ I be its support. For any family of input positions
the space of lifts to W is contractible if S ⊆ U and empty
otherwise. This follows by pulling back a union of components.
The possible answer at the result is contractible if i ∈ U
and empty otherwise. Thus the space of operations on the
pair is inhabited precisely when

    S ⊆ U  implies  i ∈ U.

For a parameter family check this implication at **every**
point of its active locus. The answer subobject on that
locus then contains all components, so gives a section
uniquely with its identification. This step uses spaces
in the full model. It would be incorrect to test only
whether the entire original family of inputs has a section.
It would also be incorrect to take components of arbitrary
witness carriers by this argument.

**An ordinary small signature.** Choose a representative
r_i in each component in this external proof. Form the
discrete object P of pairs (j,k) with j in J and k in S_j.
Give P its maps to J and R, the latter by r_k. Give J its
output map b to R by r_i. On W over R form

    A(W) over J,    A(W)_j = ∏_{k in S_j} W_(r_k).

This is an open last expression. The last carrier A has
a leg to J and an evaluation A ×_J P → W over the
prescribed grade. Its projection equation starts at the
same permitted extension. The fixed map P → J is over
a space. This is the ordinary relative product test by
maps from arbitrary objects. The empty product is terminal.
The first signature on W over R consists of the usual
projection cell and

    A(W) → W    over the composite through J and b.

The projection W → R in the evaluation equation is the
earlier based leg. The occurrence of W is in the target
of the nested last entry. Products over all subsets are
therefore packaged by a single ordinary source.

The original and presented operations are properties with
the same truth condition on each such W. On a comparison
W → V the mixed requests use W-inputs and V-answers.
Their two prescribed answers are already given by the
two composites. The path between them is contractible
over the result boundary by the projection cell of V.
The cell preserving that cell is contractible too. Thus
the presentation works on comparisons. This verifies
the second and third tests. Ordinary first now gives the
full comparison against every competitor by §1 of the
common test. In particular the proof never assumes that
the least closed support exists in order to bound R.

Here the bound for a *schema* is simply the bound on its
output from the inputs plus a bound on possible subsets
of the input grades. The latter is automatic on a small
part in this model. The checker need never compute J.
Different sufficiently large working parts give equivalent
answers over the original parameters by their two absolute
comparisons. This argument concerns the full property.
It does not remove the [closed comparison issue](directed-universe-family-unified.md#8-what-closed-checking-does-not-force).

## 2. First with several distinct witnesses

Use the ordinary set condition of [§9](../../../spec/kernel-summary.md)
on W. Give three points a,b,c. For every external object X
choose a witness d_X in W and require d_X ≡ a. This whole
block is eliminable. At a given a the pair consisting of a
point and a path from it to a contracts, by induction on
the path. The same contraction in the comparison problem
pairs preservation of d_X with preservation of its equation.
Consequently even the set condition is unnecessary for
eliminating this block. Without further equations the
set example retains three points.

A different block requires genuinely the set condition.
For each external X ask for a cell a ≡ b, with no additional
equations on these cells. There is an instance at the
terminal object. Restrict to that one instance and extend
constantly. On sets the answer display is a proposition,
and so are the corresponding paths over the mixed boundary.
This is the cover test on requests. The ordinary first
answer now has two points, the common value of a,b and
the value of c. The map to the two-element set assigning
different values separates them. This signature contains
both unrestricted witness choices and a large equation
schema on the same carrier.

More generally take any fixed small diagram of named points
H → W and an external family of equations between pairs
of these names. Replace it by the image of the endpoint
pairs in H × H for discrete H. One ordinary cell between
the two composites out of this image suffices. Its ends
need not be a constant pair. On an arbitrary space of
names retain the image as a subspace with its matches.

**Sharp failures.** Erase the paths to a in the first
block. Independent d_X can now distinguish every equivalence
class of objects by maps to two points. The
[size obstruction](directed-universe-family-extensions.md#5-why-bounding-the-parameters-alone-fails)
applies even for sets. Instead keep the second block and
drop the set condition. In a one-object groupoid with
automorphism group of order two take a = b at its object.
Two requests indexed by a discrete pair admit four choices
of paths, while identifying the two requests leaves two.
Even for constant chosen operations and a fixed identity
carrier map, preservation of **point** operations indexed
by that pair admits two independent loops. Collapsing
their indices loses one loop. These tests distinguish the
boundary, the operation and its preservation.

## 3. Last with visible behaviour

Let D be a fixed set of observations and 2 the two-element
set. Take a state carrier W with d : W → D and s : W → W.
For every parameter t from a possibly large diagram require

    u_t d ≡ v_t d,     u_t,v_t : D → 2.

Here juxtaposition applies d first. The pairs are fixed
independently of W. Take their image J in the small set
of pairs of functions. One ordinary last cell with fixed
J beside W compares the two evaluations at (j,d(w)).
This is a permitted source. Agreement of evaluations on
a space of parameters reduces to the same pointwise test
since 2 is discrete. The section comparison and the mixed
preservation calculation are the cover test. An arbitrary
state comparison can carry real information on d and s.
Only the additional equations have been compressed.

Equivalently restrict the observation to the subset D′
on which every pair agrees. The ordinary last answer is
streams on D′. For D of size three and a pair excluding
just the third observation, both constant streams on the
remaining two observations are present and distinct.
The unrestricted state carrier has no uniqueness cell.
The same proof works with a fixed finite list of successor
iterates in the equations, using the tuple of observations
as input to the tests. In that version the constraints can
express conditions on adjacent symbols.

## 4. Other checks

The [tree, path and branching translations](directed-universe-family-localization.md)
use the identity presentation after matching with their
small parts. The ordinary based and unbased §6 problems
use the identity on both parameters and operations.
The unrestricted last problem allowing an arbitrary object
grade with no observation bound fails already at the first
test, by the one-state coalgebras at each grade. Nonlinear
last sources still have to pass ordinary variance even if
their request diagram is finite.
