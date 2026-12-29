# The triangle test against every family

Assume the corrected functorial naturality of the follow-up.
Use U, J, V, W, H, c, d and z from the triangle detection note.
Write the edges of U as r : o → v, y : v → e and t : o → e,
and write G = d*G_I for the pullback of the diagonal family
on V. Its three vertex fibres are *, *, I.

**Claim.** If a is an endomorphism of U relative to the edges
and z(a) = i, then for every family D over U there is an
equivalence

    a*D ≃ D

over U respecting the given identification on y and at o.
Here the star on a map denotes pullback. There is no restriction
on the vertex fibres. We do not claim a coherent choice of all
these equivalences as D varies.

Consequently B is equivalent to the following statement. Every
endomorphism of U relative to its edges which preserves c up to
a relative path and fixes the equivalence class of every family
in this sense is an equivalence. In particular a negative answer
would require failure of detection by **all** these families,
even with the collapse to J held fixed.

## 1. The comparison for G

First a*G ≃ G relative to J. Indeed on the attached V the two
families have ends * and I, and their transitions on the
defining cylinder are z(a) and i respectively. The classification
in §2 of the triangle detection note identifies them by an
equivalence respecting the two vertex fibres. On J use the
given edge identifications.

These equivalences match on the common interval p of the
pushout U = J ⊔_I V. Here is why there is no unrecorded
automorphism at the joint. The common family is the one for
0 : * → I. By the mapping cylinder note it is the two-edge
chain over I with first edge over i and second edge over the
identity of 1. Maps from it to itself over I with the given
end restrictions are determined by the image of the first
edge, with its two ends specified. This space is contractible
by the cocartesian comparison and terminality of K_I(0,0).
Thus the restrictions match with their end identifications.
Glue the equivalences using 7.

## 2. A universal map into D

Write X,Y,Z for the fibres of D at o,v,e. We construct a
preserving map over U

    X × G → D                                                   (1)

whose component at o is the identity of X. Products here adjoin
a constant fibre. No universal property about uniqueness of
(1) will be needed.

Work via H on W, the square with top edge collapsed. Before
collapse the top family of D is the constant family X and
the bottom family E is over I with transition l : Y → Z.
The transition down the square is a map over I

    f : X × I → E.

Write r₀ : X → Y and t₀ : X → Z for its end maps. We will
compare such maps by restricting to X ⊗ I. A path there between
restrictions lifts to a path on the product by 5. More precisely
one takes the fibre over the time projection on both sides.
Restriction on both ambient mapping spaces is the inclusion
of a union of components by 5, so the same path assertion
holds over I.

For G the top family is terminal and the bottom is E₀,
the family of 0 : * → I. Its transition over I is a section
of the form

    λ followed by jm,

where λ is the first edge in the mapping cylinder, j the final
inclusion and m : I → I an equivalence fixing the endpoints.
Indeed d H collapses the left edge and induces h : L → V of
the triangle detection note. Thus m is the L coordinate of
h*G_I. In the notation of §§2–3 there, F* is the identity on
coordinates and (h⁻¹)* takes [g] to [g x]. Hence m x = i and
m is inverse to x. The choice of λ over i with these ends
is immaterial by §1.

We need a preserving bottom map b : X × E₀ → E over I
carrying the transition of X × G to f. The following details
ensure that a loop in the space of maps X → Z does not get
inserted at the middle of the composite.

Use F(l) for the family of l given by 6 at terminal base,
identified with E. Write j_Z for the last inclusion. Let
k₀ : X → X × I insert 0. Compare the transitions

    id_X → k₀ → l.

The first square has end maps id_X and k₀. The second has
end maps r₀ and k : X × I → Z, with k k₀ identified with
l r₀. The composite square is canonically identified, by
that same path, with the fixed square (r₀,l r₀). Identify
F(id_X) with the product. Write s for its comparison to
F(k₀) and s_r for its comparison to E by the fixed square.
The mapping cylinder identification of F(k₀) can be made
using precisely s and its final inclusion, as in the mapping
cylinder note. This identifies it with X × E₀ by distribution
of products over the pushout. In that presentation s supplies
the product of X with the first edge. By functoriality in 6
the comparison b_k : F(k₀) → E has b_k s = s_r, with the
final-end identification given by k k₀ = l r₀. This is the
place where we use functoriality on composable data, including
the specified identifications at the ends.

To choose k, let R : E → Z be the comparison to the identity
transition of Z. The restriction of R s_r to X ⊗ I is
invertible, since s_r carries the product lift to a lift
and R preserves lifts. Consequently there is a path

    R s_r = constant in time at R j_Z l r₀

fixing the final end, first on X ⊗ I by 2 and then on the
product by 5. Write u for its restriction at the initial end,
using R j_Z = id. Thus u goes from R of the initial inclusion
at r₀ to l r₀. Choose k by taking R f precomposed with
id_X × m⁻¹ and use u for the initial identification k k₀ = l r₀,
with the endpoint path of m⁻¹ understood. Use the given
identification R j_Z = id at the last end as well.

We verify that b_k takes the product transition to f. Upon
restriction to X ⊗ I the image is s_r followed by the last
inclusion of k evaluated along m, with the joint just specified.
Applying R gives the same arrow as R f relative to both ends:
replace R s_r by the constant at its final end using the
preceding path. Its initial trace u cancels the identification
used at the joint, and m⁻¹ m cancels relative to the endpoints.
Equivalently this is the ordinary left unit transported along
u, with inverse transport at the start of the second arrow.

On arrows over i with source r₀ in the initial fibre and
target t₀ in the last fibre, R induces an equivalence to
arrows from R of that source to R of that target in Z.
Compare the cocartesian lift at r₀ with its image under
(p,R) in the product and take the identity continuation at
1. The map on the continuations is an equivalence by R j_Z = id.
This is uniform in X. Thus the two arrows agree already in
E over i. The path assertion for product maps over I gives
the required comparison of transitions over the bottom base.

Now use 6 over the horizontal I with the identity top map
and bottom map b_k. This gives a preserving map over the
square. It glues with the identity at the collapsed top by
7. It remains preserving over W: the quotient from the square
has the section described in §5 of the triangle detection
note. Pull the preserving map back along that section, using
the identification of the glued map on the square. This
gives (1).

## 3. Recovering the family

Pull (1) back along a and use §1 on its source. There are
now preserving maps from X × G to D and to a*D. They have
the same restriction to y under the given identification,
and both are the identity at o. Pass back to the square
presenting W. The top and bottom maps therefore agree.
Since both comparisons preserve the lifts down the square
with their full parameter, the two transitions agree as
maps over the horizontal I. Indeed each is obtained by
following the very same source transition by the common
bottom map. This uses only uniqueness of the targets of
cocartesian lifts, as in §2 of the interval test.

Uniqueness with data in 6 gives an equivalence on the square
with the indicated end identifications. Glue along the top
using 7 to obtain the claim on W and hence U. This last step
requires only an equivalence relative to the bottom and the
first vertex, with no assertion of compatibility on all
three edges simultaneously.

Finally, if B fails, §4 of the triangle detection note gives
a non-equivalence with c fixed and z(a) = i. By the claim it
fixes all the stated family classes. Conversely under B every
edge-fixing endomorphism is an equivalence by §5 there. This
proves the criterion. It does not say that pullback is the
identity on arbitrary maps of families. Even maps between
constant families over U can involve arbitrary maps out of U,
which is exactly the distinction one would need to bridge.
