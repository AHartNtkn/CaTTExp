# Comparing the incoming arrows at the subdivision defect

Assume the corrected naturality of the follow-up. Use the
associativity result and the notation of the lift retraction note.
Choose the maximum in §3 of that note by the following rule.
On the square with top and left i and remaining edges constant
at 1, take the filler of H(i) after moving the two routes by
the units. Call this maximum P. It need not be the N in §1 there.

Let d : I ⊗ I → I be D₀ for P. Thus d is an arrow from the
map i to itself, with parameter I on the left. Write [A,X]
for the residual with maps into it represented by maps out of
A ⊗ –. Given x : I → X and z : I → X, put

    L = K_[I,X](x,z).

Points of L are arrows x → z with parameter I. Write x d for
the endomorphism of x obtained by postcomposing the square d
by x. There is a map S : L → J to a mixed arrow object, an
equivalence, with

    K_L(h, (x d) followed by k) ≃ K_J(S h,S k) ≃ K_L(h,k).                (1)

This holds over variable h,k as an equivalence of objects.
In the case X = I and x = z = i the identity of d gives a
specific arrow S d → S 1. The pasting law holds if and only
if this arrow has a left inverse and a right inverse in J.
Thus the test takes place on the mixed side of (1). The
parameter order matters for identifying this object.

## 1. The two factorizations

First work more generally over a base Y with points u,v and a
family E → Y with last fibre X at v. Suppose a is a point over
u and b : A ⊗ I → Y an arrow u → v with parameter A. Let
s : a → x be a cocartesian lift with this parameter. In this
section x,z are maps A → X. Squares have parameter A on the
left, then a horizontal slot and a vertical slot in that order.

Take the square P(b) formed by substituting P in the time slot
of b. Lift its vertical arrow at the top s with parameter A ⊗ I.
Write Λ for this cocartesian lift and e for its bottom arrow in
X. Its left side is s and its right side the identity of x by
uniqueness of lifts at the two ends. We use those identifications
on e, making it an endomorphism of x.

Use L = `K_[A,X](x,z)` in this section. Let J be the fibre
over b of the map of fixed-end hom objects

    K_[A,E](a,z) → K_[A,Y](u,v).

Here z in E uses the fibre inclusion. Define S : L → J by
prefixing s with the right unit on b for the base path.
At parameter T this composes with s projected to parameter
A ⊗ T. This defines a map by naturality of composition.
In fact S is an equivalence. Pull the chosen lift back along
A ⊗ T → A. By uniformity this is a cocartesian lift at the
new parameter. Its comparison with identity continuation
on **spaces** is precisely the map on T-points of S. Taking
all T proves the assertion. Use chosen lifts throughout, or
identify with them by uniqueness before reparameterizing.

Fix arrows h,k : x → z with parameter A. Consider squares in E
over P(b) with the following four edges.

    top       s
    left      s
    bottom    h
    right     k

The bottom and right are included from X. Use the homotopy
fibre, including the given projection of each edge. This space
has two descriptions.

* Factor vertically through Λ with continuation over the
  identity at the constant v. What remains is a square in X
  with top e, left the identity of x, bottom h and right k.
  Indeed at the left endpoint the prescribed factorization
  of s through s is by the identity and at the right endpoint
  that of k through the identity is by k. Restricting the
  cocartesian comparison to these fibres gives the assertion.
  By 4 and units this space is the space of arrows from h to
  e followed by k in `K_[A,X](x,z)`. Here a filler between
  routes is read as a square with constant horizontal sides
  by a second application of 4.
* Instead read the original square directly by 4. Its routes
  are s followed by h and s followed by k. After removing
  units in the base the prescribed filler there is the
  horizontal identity on b, by the choice of P. Thus we get
  an arrow between these two composites **in the object of
  arrows over b** with source a and target z. To spell this
  out, the object is the fibre over b of the fixed-end hom in
  [A,E] mapping to that in [A,Y]. An arrow in the fibre has
  constant horizontal sides at a,z and projects to the
  constant arrow at b in the base hom. Applying 4 to this
  presentation uses exactly the base filler just specified.
  The right units on b identify the projections of the two
  composites with b. Thus this is the space of arrows
  S h → S k in J.

The same argument with A ⊗ T throughout gives the equivalence
of objects over h,k. In fact the lift used for the first
description is Λ pulled back along the projection

    A ⊗ T ⊗ I → A ⊗ I.

It is still cocartesian by uniformity, and its bottom is e
at the new parameter. Both applications of 4 use left parameter
A ⊗ T. These are precisely the T-points of the indicated hom
objects in L and J, with the definitions of residuals above.

The parameter order in this argument matters. Merely testing
an equivalence of objects in the residual with parameters
before A would give T ⊗ A instead of A ⊗ T. Here we use
uniformity twice, for the pullback of s along A ⊗ T → A
and for the pullback of Λ along the displayed projection.
Neither step substitutes into the time slot of a lift.

## 2. Identifying e

Use A = I, Y = V and b = B, the square of the lift retraction
note considered as a parameterized crossing. For the diagonal
family G the lift s of §1 here is the square denoted s w there.
The bottom e is exactly d. Indeed the contraction used to define
R there, restricted along L of that note and projected to V,
is B with P in its time slot. The source in G is s w.
Pullback preserves cocartesian lifts, so their targets agree.

For a general x : I → X take the family over V with initial
fibre * and last fibre X whose transition on the defining
cylinder is x. There is a preserving comparison from G with
last map x. On the cylinder the end maps are the identity and
the product map with x on the fibre. These preserve lifts and
commute with the transitions. Use naturality in 6 and glue by
7. Preservation follows by pulling back along a section of
the cylinder quotient, as in the split transport note §2.
The comparison takes both successive lifts in §1 to lifts
for this family. Thus e = x d with the indicated endpoint
identifications. Substitution in §1 proves (1).

## 3. A single arrow in the mixed object

Specialize to X = I and x = z = i. Take k to be the identity
of i and h = d. Using the right unitor at d, the identity
of d in (1) determines

    α : S d → S 1.

Concretely in the first description use the square in the
final fibre with top d, bottom d and identity vertical sides
whose filler is the horizontal identity on d after the unit
change of 4. Compose below Λ and read the resulting square
by the second description. This prescription avoids assuming
that the two presentations of a degenerate square have the
same filler before the interval problem is settled.

If α has the two inverses in the statement, 8 in J gives a
path S d = S 1. The equivalence on point spaces gives d = 1
in L. This is a path relative to the prescribed horizontal
edges. The two vertical edges are loops with contractible
choices by the endpoint lemmas. Consequently the lift
retraction note §3 gives the pasting law.

Conversely under the pasting law the crossing hom of I is
terminal by the chain comparison. In particular L has
contractible point and arrow spaces. Indeed with arbitrary
cube parameter T its points are maps I ⊗ T ⊗ I → I with
fixed outer time ends i. The projection to the first
coordinate provides a diagram. Maps into
I on a cube are determined by the vertices by iterating 4
and the thinness argument of the rectangle note. All vertices
are prescribed, so 9 gives terminality of L. By (1) every
hom in J between images of S is then terminal too. Thus α
has both inverses.

## 4. The missing compatibility

On components of ordinary arrows, use both equivalences in
(1) and the right unit with k = 1 to write

    Φ_h : Hom(h,d) → Hom(h,1)

in the homotopy category of L. Put a = Φ_d(id_d) and
b = Φ_1⁻¹(id_1). Thus S a = α on components. In particular
we get an arrow back, S b. The following two instances of
compatibility with precomposition would suffice, writing
composites in diagram order.

    Φ_1(b)        = b followed by Φ_d(id_d),
    Φ_d(a then b) = a followed by Φ_1(b).

The first gives b then a equal to the identity. The second
gives a then b equal to the identity by injectivity. Conversely
under the pasting law both equations hold by terminality of L.

These equations would follow for a natural isomorphism of
ordinary representable presheaves. What §1 gives is an
equivalence of objects of incoming arrows over their sources.
Its compatibility with changing an external parameter and
with paths in the data does not directly establish compatibility
with precomposing by an arrow of L. In particular the change
of presentation in 4 between the two factorizations would
need to respect the relevant compositions. This remains open.
