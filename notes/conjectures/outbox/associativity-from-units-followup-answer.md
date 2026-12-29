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
