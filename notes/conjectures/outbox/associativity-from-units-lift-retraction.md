# Splitting the universal lift would give both interval equations

Use the corrected naturality assumption. The following reduces B
to a retraction on **total objects**. It also constructs a candidate
retraction by descent and isolates its defect. In particular a
single vertical equation for the *correct* maximum suffices. The
cancellation needed for the other equation then comes from 4 and
6, without a pasting rule for the fillers of 4.

Use the notation of the two projections and interval test notes.
Let Q be the square with horizontal parameter and vertical time.
Let W collapse its top, V collapse top and bottom separately,
and π : W → V collapse the remaining bottom y. Write w for the
square of W, with left and right edges r,t. Write B = πw, with
vertical edges p,q. There is a map

    j : V → W,        p ↦ r followed by y,       q ↦ t

given by the change of presentation in 4. In particular πj = id.
For any target X, sending a square with constant top and other
edges r′,y′,t′ to its restriction along j is an equivalence onto
squares with constant horizontal sides and vertical edges r′
followed by y′, and t′. The edges on both sides are prescribed
and the spaces are homotopy fibres. This just removes the units
on the routes in 4.

Take the diagonal family G → V of the transport note with fibres
* and I and transition i. Lift B cocartesianly at the first
point with parameter I. The resulting square defines

    s : W → G

over π, with bottom the inclusion of the final I, by the
transition identification. The assertion is that B of the
follow-up holds if and only if **s has a left inverse in 𝒱**.
The inverse need not be over V. Below, B in formulas denotes
the square.

## 1. A maximum specified by the lift

There is a maximum N on I such that in G

    s j B = (s w) / N.                                         (1)

Here and below squares in the last fibre use its inclusion.
Indeed the left side projects to B. Use the cocartesian
comparison for s w with target the constant final point labelled
1 and continuation the identity at the bottom of B. Its inverse
gives a square in the last fibre from i to constant 1. Its left
side is i and its right side is constant at 1. On the left this
is because the prescribed edge is s r followed by the fibre
generator, and on the right because it is s t. Both assertions
follow by the same comparison at the two parameter endpoints.
More precisely take the fibre of the comparison over these
specified edge factorizations, using the right unit on the base.
Thus (1) holds with the edge paths, including the left
factorization and right unit. This uses πj = id with the
edge identifications from the change of presentation.

Suppose now that d s = id. Apply d to (1) and use this splitting,
including its restriction on y. We obtain in W

    j B = w / N(y).                                            (2)

This is relative to the prescribed edges. Indeed the path d s = id
acts on the entire W diagram, so on the composite edge it acts
by the two edge paths composed together. This step is the reason
for asking for a splitting. Equation (1) alone cannot be
substituted into arbitrary diagrams out of W.

## 2. Cancellation and the two equations

Let M be the square in I obtained from w by the map W → I
killing r, sending y,t to i and taking j B to H(i), the
horizontally constant square. It exists by 4 as above. Applying
this map to (2) gives

    M / N = H(i).                                              (3)

We claim the operation D ↦ D / N is an equivalence from squares
with top and bottom i and constant vertical sides to maxima,
all in I with prescribed boundary. To see this use the spaces
of squares in G over B, first with bottom i and sides s r,s t,
then with constant bottom 1 and sides s r followed by y in
the fibre, and s t. Both have constant top. The change along
j is an equivalence between them. Indeed it is an equivalence
on the spaces with fixed edges in G and in V, so also on the
fibres at B using πj = id. In these two spaces the cocartesian
comparison for s w identifies the squares respectively with
D and with maxima, by prefixing s w vertically. This is the
same restriction to the edge fibres as in §1. By (2) the
change takes s w / D to

    (s w / D) / N = s w / (D / N).

The association uses the follow-up answer. Boundary changes in
this calculation depend only on the prescribed edges, since the
substitution uses (2) relative to those edges and the associator
restricts to the associators of the edges. Transport by any such
fixed boundary loops is an equivalence. This proves the claim.

Put D = M | N using horizontal composition. The grid gives

    (M | N) / N = (M / N) | N = H(i) | N = N,

where the lower row on the left is N followed horizontally by
the constant square at 1. All paths use (3) and the units on
the sides. In particular the left side of the first column
reduces by the left unit on i, the top row by the same left
unit and the bottom by units at 1. Equivalently use the grid
itself to identify the composite sides with i. The vertically
constant square V(i) also gives N under the operation. Hence
M | N = V(i), as needed. Even allowing the top identification
to trace a loop gives the invertibility used in §6 of the
interval test. Thus the interval test and rectangle argument
give B of the follow-up.

## 3. Subdivision constructs a candidate

Let C be Q with only its bottom collapsed. Pull G back to C
by the further quotient to V and denote the total object by F.
There is a map

    R : F → I

restricting on the top copy of I to i and on the last fibre
to the identity. Indeed contract C to its bottom vertex by
keeping the horizontal coordinate and using any maximum on
vertical time and an extra time on the right. This descends
since the bottom remains the bottom. Take the target of the
lift of this contraction at the universal point of F. On top
this is transport along B, hence i. At the last vertex it is
transport along an identity, hence the identity by comparison
with the identity lift using associativity and 8.

Write L : Q → F for the map with components the quotient to C
and s w. The only square to check for this construction is

    D₀ = R L : Q → I.

Its horizontal edges are i,i. Its vertical edges are loops at
0 and 1, hence constant by the endomorphism note §1. If D₀ is
invertible in vertical time with those constant sides held fixed,
then s splits.

Indeed replace vertical time by the two-edge chain and collapse
the outer horizontal ends separately. The result is W glued
to C along I. Map it to V by collapsing the first interval
and retaining the second. By 7 the total pullback of G is

    W ⊔_I F.

Map this pushout to W by the identity and y R. They agree by
the top restriction of R. Vertical subdivision gives a map
from G into the pushout by the right unit for subdivision
(collapse of the first interval after subdivision is the
identity). Denote the resulting composite to W by d₀.

On the generating square the composite d₀ s is

    w / D₀(y).

To check this before subdivision, on the first piece the map
to G is the constant initial point and on the second it is
s w, with base coordinate the quotient to C. Their restrictions
at the joint agree in the terminal initial fibre. Subdividing
recovers s w by the unit relative to the ends. Applying the
two pushout maps gives the displayed formula. If D₀ is
invertible deform it to the constant-in-time square on i,
fixing its top by reversing the source path on constant
squares. The bottom may vary. The vertical unit now gives
d₀ s = id on W, which requires only the top collapse.
Sections 1–2 apply.

Conversely B gives terminality of the crossing hom of I by the
chain comparison. Then D₀ is invertible by 4 with units, as in
the interval test §6. This proves both the stated criterion
and its version with D₀.

The unresolved step is invertibility of D₀. Although s w is
cocartesian with horizontal parameter I, applying a maximum
to its time slot introduces a new parameter *inside* that
slot. Stability under changing the horizontal parameter alone
does not justify treating the resulting arrow as cocartesian.
