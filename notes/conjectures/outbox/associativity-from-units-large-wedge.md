# A small-support argument without naturality of families

Use **only 1–10 of the original problem**. Write K = K_I(0,1)
and L = K_I(0,0), with parameters on the left. The following
implications do not assume the extra naturality of the follow-up.

* There is an endpoint-preserving k : I → I acting constantly
  on L by postcomposition. It is joined to the generator i
  by arrows in K in both directions.
* If K is terminal then L is terminal. In particular the
  fallback of the original question and Question A both hold
  in this case.
* If associativity holds then L is terminal, even without
  assuming K terminal. In this case the two-edge chain
  comparison and the substitution law for crossings hold.
* The two interval equations (Z) together with associativity
  are equivalent to terminality of K.

The point of the first assertion is that the family may be chosen
once on a large object. No comparison between two choices in
axiom 6 will be used.

## 1. Choosing an unused branch

Choose a regular infinite cardinal κ such that I is κ-compact,
using presentability (increase the accessibility rank to make
this one object compact). Take a set D of cardinality at least κ
and form the wedge Z of copies of I indexed by D with common
source z. Denote the branch inclusions by m_d and their terminal
points by x_d. Let f_d : Z → I retain branch d and collapse
all other branches to 0.

Z is the κ-filtered colimit of the subwedges on subsets of
cardinality less than κ, including the common point in each.
Indeed the union of fewer than κ such subsets has size less
than κ, and taking the colimit of their star diagrams retains
the common point and each leg with contractible indexing
category. Thus **every arrow I → Z is killed by some f_d**,
in the sense of a path to the constant map at 0. This uses
only factorization up to path, with no prescribed endpoint
identifications.

Take p : E → I with transition z : * → Z. Write u for its
initial point, j for its final inclusion and λ : u → jz for
the chosen lift over i. Let R : E → Z be the endpoint of
the lift of maximum as in §1 of the follow-up. Thus Ru = z
and Rj = ζ, with a cocartesian arrow a : id_Z → ζ over the
identity, obtained at the final fibre. We use the maximum
whose restriction at the initial endpoint is i, with the
same chosen lift at u. No cartesian factorization is needed.

Apply small support to Rλ. Choose d so that f_d Rλ is
homotopic to the constant 0. Put

    k = f_d R j m_d.

Its initial point is identified with 0 by the target of the
nullhomotopy of f_d Rλ. Its final point is identified with 1
since f_d a(x_d) starts at 1 and the monic endpoint family
forces any arrow starting there to stay there (partial answer
§1). We specify the endpoint paths more carefully below.

## 2. Killing all initial loops at once

For any parameter W and any t : W ⊗ I → I with both ends 0,
the space of lifts of t from u to u is contractible. Indeed
lift t cocartesianly from u. Its target is in the terminal
initial fibre. Apply 6 with final target u and continuation
the identity of 0. The continuation in the initial fibre is
unique, and the right unit identifies the base composite
with t. This argument does not require associativity.

Consequently for any two arrows b,b′ in E from u over i,
with possibly different final targets, we have

    b t = b′ t

as loops at u relative to both ends. Use the same source
identification at both ends for each substitution, and use
the same path p b = i at both copies of the source. In
particular take b = λ and b′ = λ followed by j m_d, using
the right unit in the base. After applying f_d R we get

    (f_d Rλ) t = ((f_d Rλ) followed by k) t.

The left side contracts and the right side reduces to k t
by the left unit. For clarity, let the nullhomotopy of f_d Rλ
give paths s and e on its source and target respectively.
Use s at both endpoints of the displayed equality and e to
identify the source of k with 0. This makes the replacement
of f_d Rλ by the constant a relative one in the transported
data. The unit is relative to endpoints as well. Taking W = L
and the universal t proves that k acts constantly at the
identity of 0 on L.

We can arrange also that k is joined to i in K in both
directions with these same endpoint choices. In choosing d,
avoid the supports of the two additional arrows a(z) and
s′(z), where s′ : ζ → id_Z is obtained by factoring the
identity through a in the final fibre. This factorization
uses the comparison at the identity continuation with
parameter Z, and gives a followed by s′ equal to the identity.
To keep the identifications simultaneous, factor the finite
diagram consisting of Rλ, a(z), s′(z), their common endpoints
and the last equality at z through a single subwedge. The
domains * and I are κ-compact after increasing κ if necessary,
and filtered colimits of spaces commute with finite limits.
Thus the diagram after projection is the constant diagram
with its compatible identifications. In particular the
identification at ζ(z) agrees with e and the one at z agrees
with s. At x_d the projected arrows have both ends at 1 and
are constant there by monicity. Now f_d a m_d and f_d s′ m_d
give squares with constant sides at the endpoints and edges
i,k in opposite orders. By 4 and units they give arrows
between i and k in K in both directions (exchange the two
presentations as in §2 of the endomorphism note). We make no
claim that changing presentations preserves their composite.

## 3. Two ways to conclude terminality of L

If K is terminal, k = i with the endpoint data just chosen.
Thus id_L is constant. This argument also works if all points
of K connected to i by arrows both ways belong to its path
component.

Alternatively assume associativity of arrows in all objects.
Now a is invertible with parameter Z by the cancellation
proof of Question A in the follow-up answer §4. One can
avoid any relative endpoint issue for this alternative.
Choose a path ζ = id_Z from that invertibility **before**
selecting d, and include its restriction at z in the finite
diagram, identifying ζ(z) with z. Equivalently first move
Rj by this path and regard Rλ as an arrow from z to z
with both specified endpoint paths. Factor this pointed loop
and its basepoint through a small subwedge. Projecting to
an unused branch makes it the constant pointed loop, and
now k is i by Rj = id_Z with exactly these identifications.
The argument of §2 gives terminality of L.

When K and L are terminal, the proof of §1 of the rectangle
note starting at the point-component calculation uses only
1–10. The endpoint family deals with 1 as source, 10 gives
the two components, 8 contracts them, and 4 and 9 give
discreteness and detection on vertices for maps into I.
Thus 5 gives cartesian minimum, and argument (a) of the
original question gives associativity. Question A follows
by cancellation and 8. This proves the second assertion
without using the follow-up's extra assumption.

## 4. Substitution under associativity alone

Assume associativity. By §3 the initial endpoint is fully
faithful and monic, using the copower argument for its point
component. Every map to I landing pointwise at 0 factors
through it, by the globe and cube argument of §1 of the
endomorphism note. In particular an arrow ending at 0 is
constant there, also with parameters.

Now use a **new** family p : E → I of the point 0 in I, with
u,j,λ and R as in §1. We have Rj = id by Question A and
Rλ = 1₀ by terminality of L. For a parameterized crossing t
from 0 to 1 lift it from u, ending at jv. The arrow λ t
factors through the lift with continuation over the identity
of 1, so v has an arrow to 0 in I. Thus v = 0, and R sends
the lift to the identity at 0. With final target j1 and the
identity continuation in the base, the cocartesian comparison
identifies arrows from v to 1 with lifts of t from u to j1.
Applying R is inverse by the unit law. Hence

    (p,R) : K_E(u,j1) → K × K

is an equivalence without an assumption on preservation by R.

Let J be the chain of two edges. The map J → E given by λ,j
has a left inverse by subdivision and R, as in §5 of the
partial answer. Thus the two projections to the single edges
give a split monomorphism K_J(0,2) → K × K. They also have
a section by composition and the units, hence give an
equivalence. Applying this to the subdivision δ yields

    δ t = (first edge applied to t) followed by
          (second edge applied to t)

relative to the ends, since both projections give t. This
proves substitution through binary composition in any object,
including a residual with additional slots on the right.

## 5. The two interval equations suffice with associativity

Use M,N, horizontal | and vertical / as in the interval test.
Assume associativity and (Z). Let t with arbitrary parameter W
be a crossing in I. We have two pairs of squares

    M₁ = t M,                 N₁ = t N,
    M₂ = M(t,–),              N₂ = N(t,–).

The first pair means postcomposition with the parameterized
arrow t. The second substitutes it horizontally into the
connections. In both pairs the minimum has constant top and
left, bottom t and right side v, and the maximum has top t,
left side v and constant bottom and right. Here v = t for
the first pair and v = i for the second. Both pairs satisfy

    M_j | N_j = V(t),         M_j / N_j = H(v).

For the first this is substitution in the target. For the
second the vertical equation is immediate, and the horizontal
one uses §4 in the residual with the vertical slot remaining.
The path in §4 is relative to the left and right edges.
On the top and bottom of the horizontal equation it may
change the chosen unit paths by loops at t. This is harmless
in the following use.

For any W-parameterized target w from 0 to 1, horizontal
composition M_j | (–) identifies the space of arrows v → w
in K at parameter W with the space of triangles with left
side constant 0, right side w, top constant 0 and bottom t.
The inverse up to equivalence is stacking N_j below the
triangle. Indeed the composite on arrows reduces using
M_j / N_j = H(v), and the composite on triangles by stacking
M_j | N_j below the input, as in the two grids of §1 of the
interval test with the continuation an identity. For the
latter reduction fix the top of M_j | N_j by appending the
reverse top loop on the vertically constant square. Only
the outside bottom then varies. Any discrepancy of boundary
paths is transport on the fixed boundary, independent of the
input. The vertical equation fixes top and bottom, with
unit paths on the sides, as in that grid argument.

Consequently each minimum factors through the other by a
vertical arrow, in the same space of triangles over t.
Associativity and cancellation show the two factors are
mutually inverse. More explicitly the rebracketing on the
bottom is the generic associativity at (t,1,1), normalized
to the two right units as in §5 of the follow-up answer.
The top is constant. Thus cancellation takes place over the
same right unitor, with no extra bottom loop. By 8 in K the
two targets t and i agree. Take the universal t to conclude
that K is terminal.

Conversely terminality of K gives associativity by §3 and
both equations by the last paragraph of the interval test.
This comparison still leaves open whether 1–10 force (Z)
and associativity. The small-support argument alone gives
arrows between k and i, not a path between them.
