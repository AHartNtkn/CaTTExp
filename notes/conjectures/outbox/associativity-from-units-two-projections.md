# Two projections of the triangle

The transport test in the triangle detection note can be replaced
by an actual projection, and the change of coordinates computed
there is the identity. Use the corrected naturality hypothesis.

Write V = ΣI for the square with its horizontal edges collapsed
separately. Its vertical edges are p,q and its generating square
is B. Use U with edges r : o → v, y : v → e, t : o → e and
generating square B_U with constant horizontal sides and
vertical edges r followed by y, and t. Equivalently U is the
pushout of the two-edge chain J and V identifying the composite
in J with p. The inclusion of V is denoted by j.

Consider these two maps.

* π : U → V collapses **y**. It sends r to p, t to q and
  B_U to B using the right unit.
* l : U → I collapses **r** and sends y and t to i. It takes
  B_U to the horizontal identity on i using the left unit.

Thus π j = id. In earlier notation l is the second edge
collapse after c : U → J. In particular π and l are defined
without choosing any family.

**Criterion.** B holds if and only if every endomorphism a of
U relative to the three edges satisfying

    π a = π,              l a = l

relative to those edges is an equivalence. Even the first
equality alone implies that pullback along a fixes all the
family classes of the all-families note. We do not prove
that the two projections detect equivalences.

## 1. Direct reduction to the two projections

Here is a proof of the criterion that bypasses classification
of families on a triangle. Let W be the square with the top
collapsed and H : W → U the equivalence of the triangle
detection note. Its edges are r,y,t in the order left, bottom,
right. On maps out, H simply reads the filler of the square,
using the units to pass between the two presentations of
a cell from r followed by y to t. In particular

    π H = the quotient W → V collapsing the bottom.

Indeed setting the bottom equal to an identity gives precisely
the presentation with both horizontal sides constant. The
unit on the first route changes r followed by an identity
back to r. The same unit is used to specify π on the attaching
edge. These identifications are relative to the surviving sides.

Let M = l H, considered on the uncollapsed square. It is a
minimum. Write H₀ for horizontal identity squares. Define
P : W → U by the grid

    (H₀(r) / M(y)) | B_U.

This is the comparison of the triangle detection note. The
symbols / and | compose vertically and horizontally in that
order of coordinates. Apply π. Since y becomes constant,
the first column becomes H₀(p) by the vertical unit. Thus
π P is the generating square of V by the horizontal unit,
so π P = π H. Apply l. The top of the first column is now
constant and the second column is H₀(i), giving M by the
two units. Thus l P = l H. These computations use the
corresponding units on the edges. On the composite side
the first computation uses the right unit at p and the
second uses the left unit at i. All unit paths on constant
pieces are induced from the point.

The criterion applied to P H⁻¹ therefore gives invertibility
of P. Precomposition with P on diagrams with fixed edges
is the comparison (6) in the chain comparison note. Its §3
and the rectangle argument give B. Conversely, under B every
edge-fixing endomorphism is an equivalence by §5 of the
triangle detection note. This proves the criterion.

## 2. The two ways to measure a crossing agree

Let d : U → V collapse r instead of y, sending y to p and
t to q. Thus d j = id too. Let G_I be the diagonal family
over V with initial fibre * and final fibre I, and let

    ρ : K_V(o,e) → I

be its transport from the initial point. We claim an equality
of maps with the universal crossing as parameter:

    ρ K(π) = ρ K(d) : K_U(o,e) → I.                            (1)

In particular z(a) of the triangle detection note can equally
well be read using π. It is i if π a = π.

For the proof work on W via H. Write Q for the original
square before collapsing its top. Over Q the pullback of
d*G_I has terminal top fibre and bottom family E₀ of the
point 0 : * → I. In the mapping cylinder presentation its
transition is a section of E₀ over I from the initial point
to the final point labelled 1. It therefore has the form

    λ followed by j₁ m,

where λ is the lift ending at 0, j₁ includes the last fibre
and m is an endpoint-preserving interval map. At this step
we need no information on m beyond its endpoints. This is
the cocartesian comparison with the identity continuation.
Let R : E₀ → I be the preserving comparison to the constant
family with fibre I, with the base coordinate suppressed.
It restricts to the identity at the final end and kills λ
by terminality of K_I(0,0). Hence R takes this section to m.

Now compare d*G_I with the family

    π* (Σm)* G_I

on U. On Q the latter has constant bottom family with fibre
I and transition m, because π H is the quotient to V. The
identity on top and the preserving comparison (base,R) on
the bottom form a map of the data in 6. We get a preserving
map on Q. It glues with the identity on the collapsed top
by 7, and stays preserving on W since the quotient Q → W
has the section of §5 of the triangle detection note. Indeed
pull back along the section to recover the glued map. At
the outer vertices its restrictions are the identities of
* and I.

Comparing transports from the initial vertex, and applying
§2 of the split-transport note to the map m : I → I, gives

    ρ K(d) = m ρ K(π).

Precompose with K(j). Both π j and d j are the identity,
so ρ = m ρ. But ρ admits the section η_I by construction.
Thus m = id. This is also an equality under the endpoints,
since both endpoint components of I are contractible by
the endomorphism note §1. This proves (1).

In particular the L coordinate of h*G_I from §2 of the
triangle detection note is i. Indeed d H collapses the
left edge of W and gives exactly h on that quotient. Thus
the substitution x in §3 there, previously proved invertible,
is also i. No correcting postcomposition by Σm is necessary.

## 3. Implication for the family tests

If π a = π, equation (1) gives

    z(a) = ρ K(d a)(B_U) = ρ K(π a)(B_U) = ρ(B) = i.

The endpoints of these measurements are fixed using the
contractible components at 0,1. The all-families argument
then gives a*D ≃ D over U for every family D, respecting the
identifications on y and at o. The specific endomorphism
P H⁻¹ of §1 already has this property and fixes l as well.
Thus replacing the first projection test by additional tests
of these family classes cannot exclude that endomorphism.
Its effect on the generating filler relative to the two
projections is the issue still to be decided.
