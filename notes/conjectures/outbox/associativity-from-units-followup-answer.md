# Question A via comparison with the identity family

**Yes to A under the follow-up's naturality assumption.** This also
proves associativity for every object, including residuals. We use a
different arrow over the generator from the one initially supplied.
We do not have to identify transport along identities first.

Write * for the terminal object, i for the generator of I, and F(h)
for the family of axiom 6 with A = * and transition h. All fibres and
comparisons below are homotopy coherent. In particular spaces of arrows
with prescribed data include the identifications with those data.

## 1. The naturality used

For a point z of Z use the square

    *  ──z──► Z
    │         │
    z         id
    │         │
    ▼         ▼
    Z ──id──► Z

of transitions (read vertically). We use that it gives a map
F(z) → F(id_Z) over I with the indicated end maps taking the
specified lift at * to a cocartesian lift at z. This is naturality
of the construction **including the lifts** for a single square.
Naturality just among pointed objects with fixed source * would
not supply this square.

The family I × Z → I has transition id_Z by lifting with the
identity in Z. Its cocartesian comparison is an equivalence by the
unit laws applied in the second coordinate. By uniqueness with the
specified data in 6 we can identify F(id_Z) with this product over
I and with the indicated end identifications. Any such equivalence
preserves cocartesianness by the defining comparison. We do not
require that it preserve a cleavage.

Thus for p : E = F(z) → I, with initial point u, final inclusion
j : Z → E and specified lift λ : u → jz, we have

    (p,R) : E → I × Z,     Ru = z,     Rj = id_Z,

and (i,d) with d = Rλ is cocartesian. There is no assumption
that d is the identity or even invertible.

## 2. Replace the lift

For x in Z write M(x) for the space of arrows u → jx over i.
The following square commutes by preservation of composition,
using the right unit i ; 1 = i on both sides.

    Ar_Z(z,x)  ── λ ; j(–) ──► M(x)
        │                        │
        id                       R
        │                        │
        ▼                        ▼
    Ar_Z(z,x)  ─── d ; (–) ──► Ar_Z(z,x)

Both horizontal maps are equivalences. For the top, take the
cocartesian comparison of λ at target jx with prescribed base
continuation the identity of 1. On the left one gets arrows in
the final fibre and on the right arrows over i ; 1. For the
bottom do exactly this for (i,d) in the product. In particular
R on the right is an equivalence, using only the two comparisons,
without any reassociation.

Choose b in M(z) above the identity of z under R. Then for each
x the map

    Ar_Z(z,x) → M(x),    m ↦ b ; jm

is inverse to R, since R(b ; jm) = 1_z ; m = m. We have proved
precisely the cancellation property needed for b. There is no
need to prove that b is cocartesian for arbitrary continuations.

## 3. Associativity

For m : z → x and n : x → w the two arrows

    (b ; jm) ; jn,       b ; j(m ; n)

are equal in M(w). Indeed R takes both to m ; n by units.
To put an arbitrary prefix in place of b, take C = I ∨ I with
r collapsing its first edge, and δ : I → C the binary composite.
The pullback of E along r has total object I ∨ E by 7, since
the source fibre is *. The pair (δp,id_E) with rδ = id gives

    D : E → I ∨ E.

This is subdivision from §5 of the partial answer. It restricts
to the inclusion on j and sends b to the new edge followed by b.
For the latter assertion the two projections of the composite
are δ and 1_u ; b. The gluing path over I is the left unit of i,
the image of the left unit of b under p. This works for every b
over i, independently of any lift choices.

Follow D by id ∨ R to I ∨ Z, writing q for its new edge.
The resulting map sends b to q ; 1 = q and j to the inclusion.
Applying it to the equality in M(w) gives

    (q ; m) ; n = q ; (m ; n).

Taking Z to be the free pair of composable arrows with z its
initial vertex gives the generic path relative to endpoints.
Substitution proves associativity everywhere. In particular
currying the parameters into residuals gives it in any tensor gap.

## 4. The arrow in A

By the equivalence in A, with the target held fixed at f, take
s : g → f with a ; s = 1_f. Now

    a ; (s ; a) = (a ; s) ; a = a = a ; 1_g.

Cancel using the equivalence at target g. Thus s ; a = 1_g.
Axiom 8 applies with the original parameters and gives the
factorisation in axiom 2. This includes a : id → ζ, so ζ is
indeed equivalent to the identity.

For the original problem without added naturality, the precise
extra input in this argument is the comparison in §1. Uniqueness
of a family for fixed data does not directly give a map between
families for different data.

## 5. Question B reduces to a single triangle

Here is a reduction, **not a proof of B**. In addition to the
associativity path of §3, we need its compatibility at two trailing
identities. One can arrange this without a pentagon.

Write ρ for the chosen right unitor and α for the generic
associativity path from the left bracketing to the right. At
(p,1,1) identify both bracketings with p, on the left by two right
unitors and on the right by first reducing 1 ; 1 and then applying
ρ. This turns α into a loop L(p) of p relative to the two ends.
It is natural under every map since the construction uses generic
paths. Change α(p,q,r) by following it with the loop obtained by
applying (–) ; (q ; r) to the reverse of L(p). At q = r = 1 this
loop reduces to the reverse of L(p) by naturality of the unit
homotopy on the space of arrows with fixed endpoints. The modified
associator now induces the constant loop under the two reductions.
The unit at an identity here is the image of the one in *, so
the two unit choices there agree.

Take the object T obtained by attaching D² to the chain
u → x → v along the source face of D² mapped to the composite
of the two generating arrows r,y. Write k : r ; y → t for the
attached cell. It suffices to prove in u↓T that

    [y; 1] ; [1; k] = [y; k]                     (†)

over ρ(y). In fact every instance with first filler an identity
is its image under a map out of this pushout. In the general
case use (†) first with μ and then with μ ; κ to obtain

    [y; μ] ; [1; κ]
      = ([y; 1] ; [1; μ]) ; [1; κ]
      = [y; 1] ; ([1; μ] ; [1; κ])
      = [y; 1] ; [1; μ ; κ]
      = [y; μ ; κ].

The third step is composition in the fixed-target fibre, whose
inclusion into the comma object preserves composition. For the
projection of this calculation, the first step reverses the
reduction of the inner y ; 1 in (y ; 1) ; 1. The normalized
associator identifies the two complete reductions to y. The
last two steps perform the reduction of y ; (1 ; 1). Hence the
whole path projects to ρ(y), as required.

Equivalently, the test can be made in I ⊗ I. In the generating
square take r,y along the source route, t along the target route
and k the generating filler. This instance follows from (†) by
the pushout. Conversely map the square to T using r,y on the
source route and t followed by an identity on the other route,
transporting k along the right unitor of t. Axiom 4 gives the
map and the resulting instance reduces to (†). This test keeps
both r and y arbitrary. Testing only r = 1 would require a
further argument.
