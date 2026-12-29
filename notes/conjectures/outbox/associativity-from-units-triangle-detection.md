# What the universal triangle comparison preserves

Assume the corrected naturality of 6. The following gives a
necessary obstruction to a negative answer to B in the universal
triangle itself. It uses two measurements, one by edge collapse
and the other by transport. The main point is that the transport
measurement of the comparison is **an equivalence of intervals**,
even before assuming B. The proof computes a change of coordinates
on families over the walking 2-cell.

Use the notation of the interval and split-transport notes.
In particular V = ΣI is obtained from the square by collapsing
the horizontal sides separately. It has two vertical edges p,q
and a generating square B. We use this presentation of the
walking 2-cell throughout. By 4 with units a map from V with
edges specified is a choice of 2-cell between them. Write
ρ : K_V(o,e) → I for transport in the diagonal family G_I,
so ρ takes the generating arrow B in the hom to i.

## 1. A detection statement

Let J have edges r,y. Form U by attaching V along p at r ; y.
Call its remaining edge t, and write B_U for the generating
arrow from r ; y to t in K_U(o,e), using o,e also for the
outer vertices of U. There are maps

    c : U → J,          collapse B_U to the identity on r ; y,
    d : U → V,          collapse r, retain y as p and t as q.

In defining d use the left unit on the glued edge. For an
endomorphism a of U relative to r,y,t consider

    z(a) = ρ K(d a)(B_U) : 0 → 1 in I,

where K of a map denotes its action on the indicated hom object.
We use ordinary function order for maps. The following criterion
is equivalent to B.

> If c a agrees with c relative to the three edges and z(a)
> is an equivalence I → I, then a is an equivalence.

In fact it suffices to impose this with z(a) equal to i. We
prove both forms. Thus in a separating example there is a
non-equivalence of this single shape fixing the edges, invisible
after collapsing the 2-cell, and **with z(a) = i**. We do not
assume that agreement after these measurements detects arbitrary
cells.

## 2. Families on two presentations of a globe

Let L be the square with top and left edges collapsed together.
Write p for the bottom and q for the right edge in this
presentation. There is an equivalence h : L → V under the two
edges. On mapping spaces into any object, read the filler of
a square with constant horizontal sides by 4, remove the units
on its routes, then insert the units for the presentation with
top and left constant. These are equivalences over the two edge
variables, natural in the target, giving h by Yoneda. In
particular we need no statement about what happens to a
composite of fillers.

Let M be the minimum obtained from h followed by the projection
V → I to the vertical coordinate. Thus it corresponds to the
horizontal identity on i under that change of presentation.
There is another map F : L → V given by the square

    M(p) | B.

Here M(p) means M followed by p. The edge identifications use
the right unit at the bottom. We compute F on families with
specified fibres * and I at the two vertices and with transport
0 and 1 along p and q respectively. Take equivalence classes
respecting the specified fibre identifications. The endpoint
components of I are contractible by the endomorphism note §1,
so the two point constraints introduce no choices of loops.

On V these classes are indexed by π₀ Map(*,K), for K = K_I(0,1).
Indeed the transition over the uncollapsed square is a section
from the identity family over the top to the product with I
over the bottom. Its fibre coordinate is an arrow g : 0 → 1.
The family (Σg)*G_I has this transition. Uniqueness with the
given end data in 6 and gluing of equivalences by 7 prove
classification as in §1 of the transport note. Conversely an
equivalence respecting the fibres identifies these transitions
by uniqueness of lift targets, with the horizontal parameter.

On L the classes are indexed by the same set, by a different
description. The top family is the identity and the bottom
family is the interval family E of 0 : * → I, with initial u,
final inclusion j and lift λ over i. The transition is a
section of E over I from u to j1. Such arrows over i are
equivalently arrows g : 0 → 1, by

    g ↦ λ followed by jg.

This is exactly the cocartesian comparison at the identity
continuation. The identification of E with the given end data
does not affect the answer. A self-equivalence of E over I
respecting the end identifications takes λ to a lift over i
ending at j0, and this space of arrows is contractible by the
comparison and K_I(0,0) terminal. It also fixes the last fibre.
Thus it acts trivially on the displayed classes.

For existence in the L description, use 6 on the section and
then 7 on the collapsed subdiagram. The left restriction has
both fibres terminal and is the identity family by 6, as is
the top. Their identifications with the identity on the union
agree at the common vertex and have contractible choices.
For uniqueness, identify the end families and the sections,
use 6 with these data, and glue equivalences by 7. In the
reverse direction an equivalence preserves the transition
up to path, so gives the same class. This calculation only glues
equivalences of families.

In these coordinates **F* is the identity on the index set**.
Indeed pull (Σg)*G_I back first to the two horizontally adjacent
squares before subdivision. Over the first the bottom family
is E and the transition is a section over i from u to j0,
hence λ. Over the second the bottom is the constant family
with fibre I and the transition is g in that fibre. The top
is terminal throughout. Transport along the vertical generator
with parameter the two-edge chain restricts to these sections
on its two edges. Pulling back along horizontal subdivision
therefore gives their composite. In the bottom family the
base path is the right unit, so in E it is exactly λ followed
by jg with the indicated identification. This proves the
assertion. In particular F* is bijective here, although we
have not shown F to be an equivalence.

## 3. The measured substitution is invertible

Put b = F h⁻¹ under p,q and let x = ρ K(b)(B). On the V
coordinates of §2 pullback by b is

    [g] ↦ [g x].

Indeed the transport on all crossings in (Σg)*G_I is g ρ by
the split-transport note §2, applicable since I has both tensor
contractions. Restrict the pullback along b to the generator.
This proves the formula. Pullback by h⁻¹ is bijective, as is
F* by §2. Hence right multiplication by [x] is a bijection
of the substitution monoid. Choose m with m x = i. Since
(x m) x = x = i x, injectivity gives x m = i as well. Thus
x and m are inverse equivalences under the endpoints.

## 4. The triangle endomorphism

Let W be the square with just its top edge collapsed. Its
three edges are r,y,t in the order left, bottom, right.
There is an equivalence H : W → U under these edges, by the
same change of presentation as for h. A square with this
boundary has filler from r ; y to 1 ; t, and removing the
unit gives precisely the datum of B_U. Make the choices by
these unit paths, so collapsing r reduces H to h by the
left unitor. Define P : W → U by

    (H₀(r) / M(y)) | B_U,

where H₀ denotes the horizontal identity square. Put a = P H⁻¹.
After collapsing r this construction gives F h⁻¹: more precisely
d a = b d under the three edges by substitution and units.
Thus z(a) = x.

Also c a = c. To see this compare c P and c H on W. For c P
the final horizontal identity drops out by units. Test the
resulting square and c H by the two edge collapses of J.
Collapsing r gives M(y) in both cases by the defining choice
of M. Collapsing y gives H₀(r) in both cases, since the
constant minimum factors through the point and the change of
presentation at y = 1 removes the same right unit at r.
The identifications on the long edge are the corresponding
left and right units in both calculations. These tests suffice
relative to the boundary by the chain comparison §1, since
the two routes go between the outer vertices. This proves
the assertion.

If the criterion in §1 holds, a is an equivalence. Even the
version with z = i suffices. Indeed postcompose a by the
automorphism of U which fixes J and uses Σm on the attached
V. It fixes t, commutes with c and after d gives Σm followed
in function order by no further change, that is, the composite
with d is (Σm)d. Therefore the new measurement is m x = i
by split transport. This automorphism can be cancelled.

Finally if a is an equivalence so is P. On mapping spaces
with specified edges precomposition with P is exactly
comparison (6) in the chain comparison note, now for all
r,y,t. Thus that comparison is an equivalence. Its §3 and
the rectangle note imply B.

## 5. Necessity

If B holds, K is terminal by the chain and rectangle notes.
The proof in the interval test §§4–5 then gives uniqueness
of square fillers in the free square between the two routes
from its first to its last vertex. This also holds in W.
Indeed W is a retract of the square by stacking a minimum
in the upper row with the universal square below it. More
explicitly the minimum is followed by the inclusion of the
top edge of the square. It has constant top and left and
traverses that edge at the bottom and right. The stack
therefore descends to W, takes the two outer vertices to
the first and last vertices, and becomes the quotient after
projecting back, by the vertical unit. On the fixed top
the identification comes from the point. Equivalently
the outer hom of W is a retract of that of the square,
so its arrow spaces between fixed ends are empty or
contractible. By 4 the same holds for the filler spaces
in question.

Transfer along H. Every endomorphism of U fixing its three
edges now agrees with the identity relative to them, since
its only remaining datum is such a filler. This proves
necessity for both versions of the criterion.
