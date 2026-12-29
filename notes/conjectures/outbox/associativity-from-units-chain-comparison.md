# Arrows across a free first edge and a criterion for pasting

Use the corrected naturality assumption throughout. We use the
associativity proof in the follow-up answer and the grid and retract
arguments in the interval test. This note gives a computation for
chains and a converse to the interval test. It does not establish
the interval equations unconditionally.

Write K_X(x,y) for the object of arrows x → y, with W-points
represented by W ⊗ I → X and the two specified ends. A triangle
in u↓X is a square with constant top edge. We use | for horizontal
composition, / for vertical composition and H(r) for the horizontal
identity square on the vertical edge r.

## 1. Crossing a free first edge

Let z be a point of Z. Write W = I ∨ Z, gluing 1 to z, with new
point o, and let l : W → I and r : W → Z collapse Z and the first
edge respectively. For every x in Z the comparison

    (l,r) : K_W(o,x) → K_I(0,1) × K_Z(z,x)                  (1)

is an equivalence. Its inverse composes in W. No claim about the
size of K_I(0,1) enters this computation.

First take p : E → I, the family from * to Z with transition z,
and R : E → Z from the comparison to the identity transition in
§1 of the follow-up answer. Write u for the source point, j for
the final inclusion. Then

    (p,R) : K_E(u,jx) → K_I(0,1) × K_Z(z,x)                 (2)

is an equivalence. To see the extra quantifier beyond the earlier
mixed-arrow argument, fix a parameter S and **any** S-point t
of K_I(0,1). Lift t at the constant u, ending at jv for a map
v : S → Z. The comparison to the product carries this lift to
a cocartesian arrow (t,d) by naturality. For both families take
the cocartesian comparison with final target jx or (1,x) and
prescribed continuation the identity at 1. Both resulting spaces
of continuations are the space of arrows v → x between maps
S → Z. The induced map between them is the identity up to the
specified final restriction. Both horizontal maps to the spaces
of lifts over t are equivalences, using the right unit of t.
Thus R gives an equivalence on the fibre over every t. This proves
(2) by the mapping-space criterion. Naturality here concerns
chosen lifts with parameters, as in 6.

Choose b over i with Rb the identity of z, by (2). As in §3 of
the follow-up answer, the map s : W → E given by b and j has
a left inverse obtained by subdivision followed by id ∨ R. Thus
s induces a split monomorphism on the indicated hom objects.
Its composite with (2) is (1) with the indicated identifications
on the two pieces. But (1) also has a section. Include the first
arrow in W, include the second in Z inside W and compose, with
the given common parameter. The two projections recover the
inputs by the unit laws. Hence (1) is an equivalence.

In particular for a string of n edges the object of arrows from
the first to last vertex is K_I(0,1) to the n-th cartesian power.
The projections are the n edge collapses. For n = 2, by 4, the
same two projections jointly detect equality of fillers of squares
with prescribed sides whose two routes go from first to last.
Indeed 4 identifies fillers with 2-cells between these routes,
and a 2-cell space is an arrow space in the hom object by 4 with
constant top and bottom and the units. These identifications are
natural under the projections.

## 2. A composition law for triangles

Choose any minimum M with the prescribed boundary and let M(y)
be its image along y. Put

    L(r,y) = H(r) / M(y).                                      (3)

Then for any pair y,b there is an equality of squares relative
to their sides, using unit paths,

    M(y) | L(y,b) = M(y ; b).                                  (4)

Take the generic chain y,b. Collapsing y gives M(b) on both
sides by L(1,b) = M(b) and the horizontal left unit. Collapsing
b gives M(y) on both sides by L(y,1) = H(y) and the horizontal
right unit. Indeed M(1) factors through the terminal object.
The reductions on the two occurrences of the long edge are
the same left unit in the first case and the same right unit
in the second. All reductions at constant vertices come from
the terminal object. Thus (1) for the two-edge chain compares
the fillers relative to their boundaries. Now substitute.

Stacking H(r) above (4) and using interchange
and associativity gives

    L(r,y) | L(r ; y,b) = L(r,y ; b)                          (5)

with the right side transported on its final vertical edge by
associativity. More explicitly first rewrite the second factor
as H(r) / L(y,b). The top row is H(r) | H(r), and the lower
row is M(y) | L(y,b). The boundary path on the right is the
one induced by the two rebracketings, so one can use this path
itself to identify the final edges.

## 3. An equivalence suffices in the triangle test

For fixed r : u → x, y : x → v and t : u → v consider the map

    B ↦ L(r,y) | B                                             (6)

from vertical arrows r ; y → t over 1_v to triangles r → t
over y, moving the bottom by the right unit. It suffices that
(6) be an equivalence of spaces, for every such datum in every
object. In fact it suffices to check I with all left parameters,
meaning squares S ⊗ I ⊗ I → I for arbitrary S on the **left**,
including the corresponding parameterized sides.

Indeed fix the continuation b and final t in the cocartesian
comparison of L(r,y). The source of the comparison is the space
of triangles with bottom b, and the target the one with bottom
y ; b. Use (6) for (r ; y,b) on the source and for (r,y ; b)
on the target. Under these equivalences the comparison is just
transport of the source of a vertical arrow along associativity,
by (5) and horizontal associativity. As in the grid argument any
difference of boundary paths induces an equivalence by transport
on a fixed boundary. Hence L(r,y) is cocartesian. For the test
in I alone, this proves that 0↓I is a family. The section and
retract of §3 of the interval test give K_I(0,1) terminal.
The rectangle note, §§1–3, then gives B without the assumption
on vertical composition flagged in review P-1.

## 4. Necessity and the universal endomorphism

Conversely suppose B. Use M(y) = [y; 1] at r = 1, moving by
units. The horizontal identity H(r) has unit filler. Indeed if
its filler in the notation of B is μ, compose H(r) with [1; 1].
The left unit gives [1; 1] and B gives [1; μ] by the unit for
vertical composition. The paths over the base agree since both
unitors at a constant arrow are induced from the terminal object.

For this M we have L(r,y) = [y; 1]. Check on the generic chain
r,y by (1). Collapsing r gives M(y) on both sides. Collapsing y
gives H(r) on both sides by the preceding paragraph. The edge
reductions are the same units as in (4). Thus B gives (6) as
an equivalence, since on fillers it acts by composing with the
identity. This proves that B implies terminality of K_I(0,1)
and hence both interval equations.

For a version independent of any prior identification of the
identity filler, take the universal triangle T of §5 of the
follow-up answer. Replace its filler k by the filler of

    L(r,y) | [1; k]

over the right unitor. This defines an endomorphism of T relative
to its edges. For the indicated M it suffices to show that the
endomorphism is an **equivalence**. Indeed precomposition on
diagrams with any prescribed edges gives exactly (6) under 4.
Conversely B makes this endomorphism the identity relative to
the edges by the preceding paragraphs.

The computation (1) does not apply directly to this endomorphism.
Its target is a chain with a new 2-cell attached, and the two
edge collapses of the chain no longer supply (1) for that target.
