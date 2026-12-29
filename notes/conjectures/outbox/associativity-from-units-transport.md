# Transport on suspensions and an injectivity test

Use 1–10 with the naturality hypothesis of the follow-up. No
interval condition or pasting law is assumed. Let ΣA be the quotient
of A ⊗ I by its two ends separately, pointed at o and e. Write

    Ω(X,u,v) = K_X(u,v),       T A = ΩΣA,       K = T *.

Thus Σ is left adjoint to Ω, with unit η and evaluation ε. Write
μ_A = Ωε_{ΣA} : T T A → T A. The equations below are paths of
maps. We make no higher coherence claim for choices of transports.

The first multiplication μ_* : T K → K has two sections which
are distinguishable even on ordinary endomorphisms if B fails.
In fact the n-fold product of the endomorphism object at i is
a retract of a single endomorphism object in Tⁿ *. We first
record the transport calculation behind the distinction.

## 1. A transport algebra on each object

For a family on ΣA with initial fibre * and final fibre Y, let

    b : T A → Y

be transport from the initial point along the universal arrow.
We use the comparison of targets from §2 of the interval test,
which uses associativity from the follow-up answer but neither
interval equation. Thus transport commutes up to path with
pullback and equivalence of families, including for the universal
parameter.

On each Y there is a map ρ_Y : T Y → Y such that

    ρ_Y η_Y = id_Y,             b = ρ_Y T(b η_A).                (1)

Take the family G_Y of §4 of the suspension note. Over the
uncollapsed cylinder use 6 with initial family id_Y, final
family Y × Y projected onto the first factor and transition
the diagonal. Glue at the endpoints by 7 with fibres * and Y.
Transport from the initial point gives ρ_Y, with the first
equation by restriction to the defining cylinder.

For the second equation put f = b η_A : A → Y. The original
family and the pullback of G_Y along Σf restrict to equivalent
families on A ⊗ I. Indeed both have ends id_A and A × Y over
A and transition a ↦ (a,f(a)), so use uniqueness with the
specified data in 6. Glue this equivalence to the identities
on the point pieces using the given end identifications.
By 7 both total objects are pushouts, so this is an equivalence
over ΣA respecting the end fibres. Computing transport by
pullback proves (1).

Apply (1) to the pullback of G_Y along ε_{ΣY} : ΣT Y → ΣY.
Then b = ρ_Y μ_Y and b η_{TY} = ρ_Y by the adjunction. Hence

    ρ_Y μ_Y = ρ_Y Tρ_Y.

In particular these are algebra structures for the induced
monad on the homotopy category. We have not assumed that
every map f : A → Y is an algebra map. The formula in (1)
uses ρ_Y T f. Replacing it by f ρ_A would require more.
For example, a comparison from G_A to the pullback of G_Y
obtained by gluing preserving maps on the pieces would still
need to preserve lifts of arbitrary crossings.

For a point a : * → A we do have the special identity

    ρ_A T a = constant a : K → A.                              (2)

Indeed pull G_A back along the arrow Σa. In this interval
family the transition is the point a. Compare from the
identity transition of * by naturality in 6. Its identity
family over I maps preservingly to the pullback, so the lift
of the universal t : K ⊗ I → I ends at the constant a.
This is the parameterized version of Lemma K1 of §4g of the
connection note.

## 2. Two independent factors on endomorphisms

Write L(X,x) = K_X(x,x) and put D = L(K,i). There is a split
epimorphism of objects

    L(T A,η_A(a)) → L(A,a) × D.                               (3)

Use the maps p = ρ_A and q = T(! : A → *). They have sections
s = η_A and d = T a respectively, based using d(i) = η_A(a).
The diagonals ps and qd are identities up to path. Both
off-diagonals are constant by (2) and naturality of η.

Here are details about the passage to endomorphism objects.
Choose paths on the distinguished points to induce based maps.
On L the diagonals are equivalences, even if the chosen paths
differ by loops from those of the two splittings. This follows
by transport in the hom objects. Both off-diagonals factor
through * up to path, by the constant factorizations and
endpoint transport. Their constant values are identities since
the maps preserve identity arrows. Correct the two induced
sections separately by the inverses of the diagonal equivalences.
Now compose their two outputs with the common product parameter
in T A. Applying either projection gives the corresponding input
by the units. This proves (3). The section is a map of objects,
with no claim that it preserves multiplication.

Starting at A = *, iterate with basepoints a₀ = * and
aₖ₊₁ = η(aₖ). It follows that

    D^{×n} is a retract of L(Tⁿ *,aₙ),

where the power on the left is cartesian.
For instance if D has at least two point components there
are at least 2ⁿ such components on the right.

## 3. Detecting B by a single multiplication

The following criterion involves no condition on the size or
truncation of any of the objects. Question B holds if and only
if the map on components of ordinary endomorphisms

    π₀ Map(*,L(T K,η_K(i))) → π₀ Map(*,D)                      (4)

induced by μ_* is injective. We use the point identification
μ_* η_K(i) = i. The source records endpoints, so paths in
this test are relative to the specified ends.

In fact take A = K and a = i in §2. The two maps s and d
are now η_K and Tη_*. Both are also sections of μ_* by the
two unit laws of the adjunction. On endomorphisms both
composites with μ_* are therefore equivalences, allowing
endpoint transport as before. Correct the two sections this
time by the inverses of these latter equivalences. Each then
gives a preimage in (4) of any chosen component c in the
target. Projection by p sends the first preimage to the
image of c under a bijection fixing the identity component,
and sends the second to the identity component by (2).
Thus **every nonidentity component has at least two preimages**.

If (4) is injective every endomorphism of i in K is the
identity up to a relative path. The endomorphism test gives
B. Conversely B gives K terminal by the chain and rectangle
notes. Then T K is equivalent to T * = K, and both sets
in (4) are singletons.

This identifies a necessary failure of faithfulness of
evaluation in a countermodel. The algebra equations in §1
alone do not establish injectivity in (4).
