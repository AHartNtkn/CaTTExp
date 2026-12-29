# Subdivision across a suspension

Use 1–10 and the corrected naturality hypothesis of the follow-up.
Sections 1–3 do **not** assume that the interval has terminal hom
K = K_I(0,1). They separate the problem of computing the hom of
one suspension from that of stringing suspensions together.
Section 4 proves the single-suspension calculation conditionally,
without assuming descent for maps of families.

Write K_X(a,b) for the object with T-points the arrows T ⊗ I → X
with those ends. All retractions below come with paths, and all
gluing uses homotopy pushouts.

## 1. A free first suspension

Use either cylinder S(A) = A ⊗ I or S(A) = I ⊗ A. Write B for
its quotient collapsing the two ends separately to points o,e,
and c : B → I for projection to the interval. For a pointed
object (Z,z), form W = B ∨ Z by identifying e with z. For any
point x of Z the two collapses induce an equivalence

    K_W(o,x) → K_B(o,e) × K_Z(z,x).                            (1)

The inverse composes the arrows. In particular this holds when
B is a globe with the two outer vertices distinguished.

Use the family p : E → I of the point z with source point u
and final inclusion j. The comparison R : E → Z of the chain
calculation gives Ru = z, Rj = id and

    (p,R) : K_E(u,jx) ≃ K × K_Z(z,x).

Choose b : u → jz over i with Rb = 1_z as in that calculation.
Pull p back along c to get F over B. There is a map s : W → F
which on B has components (id,b c) and on Z has components
(constant e,j). We show it has a left inverse.

Write J for the two-edge chain, r for collapse of its first
edge, and δ for subdivision. Replace I by J in S(A), obtaining
two copies of S(A) joined along A. Over these two pieces use
the map to I given by r on the interval coordinate. By 7 the
pullback of E has total object

    S(A) ⊔_A (S(A) ×_I E),

since the first piece lies over 0. Subdivision in the interval
coordinate, with rδ = id, thus gives a map from S(A) ×_I E into
this pushout. Map the first piece to B by the quotient and the
second to Z by R on the E coordinate. They agree at the joint
since Ru = z. The result restricts to o on the initial A and
to Rj on the final A × Z, independently of A. Applying 7 to
the quotient presentation of B now gives a map F → W, with
the point piece sent to o and the final fibre sent by Rj to Z.

For the composite on B one can check the subdivision before
taking the quotient. Along the section b the first piece is
the quotient S(A) → B and the second is Rb in Z, independent
of A. This follows by naturality of the subdivision pullback
with respect to the section I → E over I. Its gluing path is
the unit rδ = id. Replacing Rb by the constant arrow at z,
relative to its ends, leaves the other subdivision unit, collapse
of the second edge after δ. It gives the identity on B relative
to o,e. On Z the composite is Rj with the same identification
at z. This proves the splitting.

Taking homs in the pullback F gives the pullback of the homs
over K. The displayed equivalence for E therefore identifies
the map on homs induced by s with (1). Thus (1) has a left
inverse. It has a right inverse by composition in W with the
common parameter, since the projections recover the inputs
by the two units. This proves (1).

## 2. The other vertices and strings

The part of S(A) over 1 is its final copy of A. Here is a
proof that does not assume tensor preserves pullbacks. Subdivide
as above and pull back the endpoint family 1 → I along the
collapse r on the J coordinate. The whole pullback lies on
the second piece by 7 and the empty initial fibre. Projection
from the doubled cylinder to the single cylinder by collapsing
the second piece therefore sends this pullback through the
last copy of A. After subdivision the same projection is the
identity, while rδ = id identifies the subdivided pullback with
the part we wanted. Hence its inclusion factors through the
last copy of A. The inverse is projection to A, since the
inclusion is monic. The trivial category can be handled
separately.

Pulling back the endpoint family in the presentations of B and
W now shows that the parts over 1 are respectively * and Z.
In particular all arrows between points of Z in W belong to Z,
also with parameters: project to I and use the endpoint lift,
then use monicity. There are no arrows from Z to o in the
nontrivial case.

The inclusion of B in W also induces an equivalence on the hom
from o to o. Indeed (p : E → I) induces an equivalence
K_E(u,u) → K_I(0,0): over any parameterized loop at 0, apply
the cocartesian comparison with continuation the identity at 0.
The continuation is entirely in the terminal source fibre.
Hence the projection F → B induces an equivalence on this hom.
The split map s then gives a split monomorphism from the hom
in W to the hom in B, and inclusion supplies a section.

Consequently in a string of such suspensions, between vertices
in increasing order the hom is the product of the intervening
outer homs. At a nonfinal vertex the endomorphism object is
that at the initial point of the next suspension. At the final
vertex it is terminal. These statements follow by successively
removing the first suspension, using (1) for a crossing and the
final-fibre calculation when both vertices are later.

## 3. Retractions onto pasting shapes from cubes

There is also a direct construction of the bipointed cube
retractions in 𝒱. This avoids translating strict retractions
through an assumed identification of cells in the weak shapes.
It uses only the binary units, the two connections on the tensor
square from 4, and the colimit and tensor rules.

For a cube Q there are arrows of maps from the constant first
vertex to id and from id to the constant last vertex, with the
interval on either side. For an interval on the right, turn on
coordinates from left to right. Each step retains the earlier
coordinates, uses minimum on the current coordinate and time,
and sets the later ones to 0. The unused inputs are discarded.
To go to the last vertex, set coordinates to 1 from right to
left, using maximum and retaining the earlier ones. For time
on the left reverse the coordinate orders. Compose the steps
in the time slot. Restriction at the corresponding fixed vertex
is constant since every step there is constant.

The suspension of Q is a retract of S(Q). To construct the
section, compose three arrows with parameter Q. Move along the
initial face from its first vertex to the identity of that
face, traverse the universal interval at that parameter, then
move in the final face to its last vertex. The composite has
constant ends, so factors through the suspension. Projecting
back to the suspension kills the first and last steps, leaving
the quotient map by units relative to the ends.

For the wedge of I and a cube Y, map I ⊗ Y to I ∨ Y by first
traversing I independently of Y and then using the contraction
from the first vertex to the identity of Y, with time on the
left. This composite restricts to the first edge at the first
vertex of Y, and to the inclusion of Y at time 1. These are
the section pieces, with the unit at the joint. Inductively
write X = I ⊗ X′ and map X ⊗ Y to I ⊗ (X′ ∨ Y) by the preceding
retraction for X′,Y. This last object is glued from X and
I ⊗ Y along I at the last vertex of X′. Use the inclusion
on X, and the just-constructed map on I ⊗ Y with its first
edge included there in X. The two restrictions to X at the
first vertex of Y and to Y at the last vertex of X are the
inclusions by induction. The joint identifications in this
construction use the indicated unit paths, with their vertex
restrictions induced from *. This supplies a bipointed retraction
for X ∨ Y, starting with the trivial case X = *.

Wedge and suspension preserve bipointed retractions by functoriality.
Globular pasting shapes are built recursively by these two operations
on *, using I ⊗ A for the suspension convention of 2. Thus their
realizations, and by tensoring also products of them under ⊗, are
retracts of cubes. This conclusion alone does not make the cubes
gaunt or prove the requested equations.

## 4. Conditional computation for the suspension with time on the right

Assume now that K is terminal. Write ΣA for the quotient of A ⊗ I.
Suppose A has chosen points a,d and arrows with time on the right
from constant a to the identity and from the identity to constant d.
Then

    η : A → K_{ΣA}(o,e)

given by the universal cylinder is an equivalence. Moreover the
endomorphism object of o is terminal. The hypotheses on A hold,
in particular, for every bipointed retract of a cube by §3.

First η has a left inverse. Use 6 over A with initial family
id_A and final family A × A → A and transition the diagonal.
By 7 glue this family to the families with fibres * and A on
the collapsed points, using the given end identifications.
Transport from the unique initial point along the universal
arrow of K_{ΣA}(o,e) gives a map to A. Its restriction along η
is the identity by the prescribed transition, since pullback
preserves cocartesian lifts and their targets are unique up to
path, also for a parameter. This part does not require K terminal.

For the other inverse use the grid and retract arguments of
§§1–2 of the interval test. Set X = A ⊗ I, with inclusions
f₀,f₁ of its rows. Take C = f₀(a)↓X with restrictions C₀,C₁
and transport h. We construct a preserving map R → C.

* Let R₀ = a↓A, with projection π to A. Applying f₀ gives
  j₀ : R₀ → C₀ preserving the grid lifts.
* Take R₁ with objects (r in R₀, g : π(r) → t in A), projecting
  to t. It is the pullback of the tensor arrow object of A
  along π on sources. Its lift over b keeps r fixed and uses
  H(g) / M(b) on g. The proof is exactly the two grids of the
  interval test. The top edge of the continuation square is
  now the projection of an arrow of R₀. Keep this arrow in
  both maps of the comparison. Each grid reduces its top by
  units, with the paths in A images of the same units in R₀.
  Thus the inverse calculation respects the pullback, also
  with parameters.
* The transition k : R₀ → R₁ inserts the identity. Write
  w(r) for the arrow from f₀(a) to f₁(π(r)) given by h j₀.
  Define j₁(r,g) = w(r) ; f₁(g). Then j₁ k = h j₀ by units.
  On the specified lift, j₁ gives the vertical stack of
  H(w(r)) with H(f₁(g)) / M(f₁(b)), since r stays fixed.
  By associativity this is the grid lift at j₁(r,g), after
  the edge identifications. The top path comes from * and
  the bottom path comes from A: the three bottom arrows are
  two identities and f₁(b), so the associativity path there
  is f₁ applied to the same generic path in A. Thus this is
  a path of arrows in C₁, allowing the projected arrow to
  vary along that path. Cocartesianness is invariant under
  such transport. This checks preservation without needing
  A to have discrete mapping spaces.

Apply 6 with its naturality to k and these two maps. As in the
interval test, evaluation of a preserving map R → C at the
chosen object over f₀(a) gives the identity there. Therefore
C is a retract over X of R. In particular on the fibre at
f₁(d) the map

    (r,g) ↦ w(r) ; f₁(g)

is a split epimorphism onto K_X(f₀(a),f₁(d)). The same conclusion
holds if we choose as w(r) the arrow r in the first face
followed by the vertical generator at π(r): this is precisely
the target of the grid lift over that generator, hence agrees
with transport by the uniqueness comparison, uniformly in r.

Now project from X to ΣA. On these homs the projection is a
split epimorphism by the three-step section of §3, which used
only the two contractions assumed of A. The composite of the
two split epimorphisms factors through η: both face arrows
are killed and only the vertical generator at π(r) remains.
Consequently η has a right inverse as well.

At f₀(a) the analogous fibre of C is a retract of K_A(a,a)
via the row inclusion. After projection to ΣA that inclusion
is constant. Again projection is split by the section, so the
identity on K_{ΣA}(o,o) factors through *. This proves the
endomorphism claim.

The order of the factors in §4 matters. Its proof uses 6 with
A as the base of the end families. We make no exchange of A and
I for an arbitrary A. The subdivision result (1) and the geometric
retractions of §3, by contrast, work in both orders.
