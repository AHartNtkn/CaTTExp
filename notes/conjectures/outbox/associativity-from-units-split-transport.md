# A section suffices to compare all crossing transports

Assume 1–10 and the naturality of the follow-up. This supplies
the missing preservation argument in §1 of the transport note
for a class of domains including I, K, all cubes and all
globular pasting shapes. It also gives a natural operation
A ⊗ K → A for arbitrary A. No pasting law is used.

Keep the notation ΣA, T A = ΩΣA, η_A, ρ_A and K = T * of that
note. Time is on the right. In particular ρ_A : T A → A is
the transport of the diagonal family G_A and ρ_A η_A = id.
Write q_A : A ⊗ I → ΣA for the quotient.

## 1. A formula before taking the quotient

Let F be a family on ΣA with fibres U,Y at the two points.
Its transport from the first to the last is a map

    b : U × T A → Y.

Use the product projections as the initial object and crossing
arrow with a common parameter. Write f : U × A → Y for
b(id_U × η_A), so the transport on the cylinder has fibre
component f(u,a).

For any parameter W, take an arrow c in A ⊗ I from (a,0)
to (d,1), with a,d : W → A allowed to vary. Also take
u : W → U. Then

    b(u,q_A c) = f(u,ρ_A(q_A c)).                               (1)

Indeed compare the pullbacks of G_A × U and F to A ⊗ I,
where the first product means adjoining the constant fibre U.
Over the two copies of A both families have product ends. The
map on the initial end is the identity on the U coordinate.
The map on the final end keeps the base point d and sends
(u,a′) to f(u,a′). Both preserve lifts over A by the product
description. They commute with the transitions, since the
first transition inserts the current base point in the a′
coordinate. Thus 6 with naturality gives a preserving map over
the cylinder. We have used uniqueness with given data to
identify the cylinder families, and comparison of lifts as in
the interval test §2. Apply this map to the lift of c. Its
image target agrees with transport in the second family,
proving (1). No map over the quotient is needed.

In particular the map

    σ_A : A ⊗ K → A,         σ_A = ρ_A w_A,

where w_A : A ⊗ K → T A is adjoint to

    A ⊗ K ⊗ I → A ⊗ I → ΣA

by evaluation and q_A, is natural in A without any section
hypothesis. Indeed for g : A → B use F = (Σg)*G_B and take
as c the evaluation arrow in A ⊗ I with parameter A ⊗ K.
Here f = g, and (1) says precisely

    σ_B (g ⊗ id_K) = g σ_A.

Restriction at i is id_A. At each fixed point a of A the
result is constant a by naturality at *.

## 2. Passing to arbitrary crossings

Suppose q_A has a section carrying the distinguished points
to points of the indicated rows, with the splitting relative
to those points. Apply the section to the universal crossing
of ΣA and use (1) with parameter U × T A. This proves

    b = f (id_U × ρ_A).                                         (2)

Thus all transports with arbitrary initial fibre identify exactly
the same crossings as ρ_A does collectively. More precisely
ρ_A itself is one such transport, and every other one has
the factorization (2), with f recovered by restriction along η_A.

For any map g : A → B, taking F = (Σg)*G_B again gives

    ρ_B T g = g ρ_A.                                            (3)

There is no condition on B. Taking B = T A and g = η_A gives,
in particular, ρ_{T A} Tη_A = η_A ρ_A. This should be distinguished
from μ_A Tη_A = id, for μ the adjunction multiplication. For
A = * the first map is constant at i and the second is id_K.
Replacing one by the other would already require the desired
interval conclusion.

For completeness, a preserving comparison on the cylinder which
glues to a map over ΣA does preserve lifts globally in the split
case. Pull back the comparison on the cylinder along the section.
The two successive pullbacks recover the original map over ΣA
up to equivalence. Preservation survives pullback by the
factorization test in 6. Thus this argument does not infer
preservation merely from a pushout presentation.

## 3. Domains and substitution

The section hypothesis holds if A has arrows of maps from a
constant a to id and from id to a constant d. Compose these
in the first and last rows with the generating cylinder arrow
in between, as in the suspension note §3. The composite descends
to a section since its ends are constant. The quotient kills
the row steps, and the units are relative to the two points.

These contractions exist for K by the endomorphism note §3,
and for cubes and their bipointed retracts by the suspension
note. They are closed under tensor product. For the first
contraction on A ⊗ B first turn on A keeping B at its initial
point, then retain A and turn on B. For the second, first move
B to its final point and then A. These orders keep time on
the right throughout. Retracts inherit contractions by
precomposition and postcomposition, so suspending also
preserves this class by the section just constructed.

Here is a substitution consequence. Give K its tensor monoid
law m : K ⊗ K → K by successive evaluations on I, the second
input acting on I first. This is associative and unital by
adjunction. For A with the two contractions, σ_A satisfies the
right action equation up to path

    σ_A (id_A ⊗ m) = σ_A (σ_A ⊗ id_K).                          (4)

To see this put B = A ⊗ K. Let j : ΣB → ΣA be the adjoint
of w_A, so Ωj η_B = w_A. By (2) for j*G_A,

    ρ_A Ωj = σ_A ρ_B.

Compose with w_B. Successive evaluation gives the left side
of (4), and the right side becomes σ_A σ_B. By naturality
of σ at the map σ_A : B → A, this is the required right side.
In particular the equations hold for A = K itself. No claim
of coherent action data is needed here.

The section argument gives (2) on these domains even when
a crossing has no presentation by a single generating interval
at a fixed parameter of A. It does not express the crossing
itself as that generator. At A = * this distinction is precisely
between all families being insensitive to a crossing and all
crossings being equal.
