# A sequence of quotient classes need not lift, even when its join exists

**Result.** Consider the following two effective quotients.

* q sends a binary stream to the proposition that it has a 1. Two
  streams are identified iff those propositions are equivalent.
  Write D₁ for the quotient and T for the descended predicate.
* p sends a fast rational approximation to its class under equality
  of limits. Write A₁ for this quotient, using the explicit rate below.

There are two locally cartesian closed pretoposes with natural numbers
and the initial algebras of the question in all slices, with the following
behaviour. “Lifts” always means *merely*, equivalently after a cover.
Even this weak meaning fails.

| Property | Finite-fibre covers | Coordinate covers |
|---|---|---|
| q raised to ℕ is epi | No | No |
| p raised to ℕ is epi, even for values in the unit interval | No | No |
| D₁ computes all countable existential joins | Yes | No |
| A₁ has all the required Cauchy limits and bounded dyadic averages | Yes | No |
| One more stage of joins and limits suffices | Yes | Yes |

The first column separates **computing the output** from **presenting
all the inputs at once**. In the second, even the output can be missing
from the first quotient. The companion on the second stage proves the
last row. Both examples are Grothendieck toposes. In particular they
satisfy (∗), meaning ⊥ ≠ ⊤ and ⋁ s = ⊤ ⇒ ∃n sₙ = ⊤ in the
initial join poset, and (∗∗), meaning rat 0 ≠ rat 1 in the initial
complete premetric space. They refute using simultaneous lifting for
these particular quotients as a consequence of the hypotheses.

## 1. The two sites

Work externally in ordinary classical set theory with choice. Write
I for the closed unit interval, H = I^ℕ for the Hilbert cube,
C = 2^ℕ for Cantor space and

    b : C → I,     b(d) = Σₙ 2⁻ⁿ⁻¹ dₙ.

The map b is a continuous surjection with at most two points in each
fibre. In both sites take a small skeleton of compact metrizable spaces
Y equipped with a continuous map a : Y → H, with all continuous maps
over H. The terminal probe is H with the identity. Use one of these
two pretopologies.

1. **Finite-fibre covers.** A finite family over Y covers if its map
   from the disjoint union onto Y is surjective with a uniform finite
   bound on the sizes of the fibres.
2. **Coordinate covers.** Use finite clopen partitions and, for any
   finite list F of coordinates, the single cover

       Y_F = {(y,(dᵢ)) | b(dᵢ) = a(y)ᵢ for i in F} → Y.

   Take the generated topology. Lists can repeat coordinates, in
   which case use a separate stream at each occurrence.

Both admit the empty covering of the empty space. The first coverage
is closed under pullback and composition. For the second, pullbacks
of the generators have the same form. Every covering sieve contains
a finite clopen partition of some Y_F over Y. Indeed this class of
refinements is closed under composition. Combine the finitely many
lists used over the pieces into one longer list and pull the partitions
back along the projections forgetting unused streams. Repetitions
can also be filled by the same stream via the diagonal. This proves
the assertion for the generated topology, including local existence
statements using sieves.

In either case the finite disjoint union of a basic cover maps by a
quotient map of compact Hausdorff spaces. Continuous maps into a fixed
space therefore glue when they agree on the kernel pair. This also
proves subcanonicity. A point of Y is tested by the corresponding
one-point probe over H.

**Scope of the axioms.** Sheaves on either small site form a
Grothendieck topos, as do their slices. Here is also why the
initial-model assumption applies. In a small site presentation of
a slice, use sorts for sections over each probe, with restrictions
and gluing of matching families. These are set-sized limit-sketch
data. For indexed sorts use total spaces and projections. A domain
of tuples over a fixed object is described at a probe by a compatible
family over all generalized elements of the pulled-back index object
(a small limit). Context extension uses tuples with their projections,
finite limits impose the domain equations, and fixed parameters can
be indexed externally by their sections. Operations on these domains,
naturality, and the stated term equations thus give a small essentially
algebraic presentation. Its category of models is locally presentable,
hence has an initial object. This uses the small-limit-sketch
characterization in Adámek and Rosický, *Locally Presentable and
Accessible Categories*, chapter 3, especially Theorem 3.36;
for limit sketches, Corollary 1.52
(<https://www.cambridge.org/core/books/abs/locally-presentable-and-accessible-categories/algebraic-categories/433ABE7FF2240F903A1F052022E3477C>).
The construction uses external smallness of the site. It assumes no
internal choice in the topos.

## 2. Exactly what the quotients see

Sections of a constant discrete set are locally constant maps. Such
maps have finite image on each probe, so they come from finite clopen
partitions, and they glue along covers as above. In particular ℕ is
the coproduct of countably many copies of 1. A sequence over Y is
an actual external sequence of sections over Y. A binary stream over
Y is a continuous map Y → C.

For a binary stream d on Y let O(d) be the open union of the clopens
where an entry is 1. A map Z → Y forces “there is a 1” exactly when
its image lies in O(d). For the reverse direction use compactness of
Z and refine a finite clopen cover to a partition. The forward
direction uses joint surjectivity. Consequently equality in the
truth quotient is precisely equality of the opens, as can also be
tested on points.

Sections of D₁ on Y are thus exactly the open subsets U of Y whose
inverse images on some cover are countable unions of clopens. Indeed
saturated opens descend along a quotient map, and local presentations
of the same open agree as classes. The same description of forcing
holds for T(U) by descent. For any sequence of such opens the
proposition ∃n T(Uₙ) corresponds to their union. To see the nontrivial
direction on a test Z, if its image lies in the union, a finite open
subcover of Z has a finite closed shrinking. In the first topology
this yields a cover. In the coordinate topology that argument alone
does **not** suffice. For a finite list of indices in the subcover,
refine their individual presentation covers simultaneously. On the
resulting compact probes their inverse images are unions of clopens,
so a finite clopen partition suffices there. This proves the assertion
in both topologies without taking a common refinement for all n.

For the real quotient, use rational streams r with

    |rₙ − rₘ| ≤ 2⁻ⁿ + 2⁻ᵐ   for every n,m,

and identify r,s if |rₙ − sₙ| ≤ 2 · 2⁻ⁿ for every n. At each probe
these tests are pointwise. Such a stream is a sequence of locally
constant rational functions with a continuous uniform limit f and
|rₙ − f| ≤ 2⁻ⁿ. The stated identification is exactly equality of
those limits. Thus A₁ consists of continuous real functions which
**locally on the site** admit these approximations. The represented
functions glue by quotient descent. In particular a representative
is constant in value along any connected subset of its domain, since
every rational coordinate is. The same obstruction applies to bounded
rational streams interpreted by their geometrically weighted sum.
On the unit interval ordinary binary streams suffice for all positive
representation assertions below.

We use the usual uniform premetric on A₁. At a fixed positive rational
ε, closeness on Y means |f−g| < ε everywhere, equivalently a uniform
strict bound by compactness. This is stable under pullback and local
for the covers. It also agrees with testing a strict bound by rational
approximants with a positive margin. Variable rational tolerances
reduce to finitely many clopen pieces.

## 3. Increasing sequences fail to lift, even on cofinal subsequences

On H take the coordinate functions x ↦ xᵢ. Each is a section of A₁
because the one-coordinate cover provides binary digits. Use the
following two sequences, indexed from zero,

    sₙ(x) = Σ_{i<n} 2⁻ⁱ⁻¹ xᵢ,       Uₙ = {x | sₙ(x) > 0}.

Each sₙ is in A₁ and each Uₙ in D₁. Reveal the first n coordinates
and use the clopen basis on the finite product of Cantor spaces.
Both sequences are increasing, and |sₘ−sₙ| ≤ 2⁻ⁿ for m ≥ n.
A simultaneous lift of the sₙ yields one of the Uₙ. Given a rational
stream of error at most 2⁻ᵏ at k, test whether entry k exceeds 2⁻ᵏ.
Some test succeeds exactly when the limit is positive. For bounded
digit sums use the corresponding finite partial sum and tail bound.

Suppose there were a local lift of the Uₙ, even in the more generous
finite-fibre topology. Allow also a local choice of strictly increasing
subsequence indices m₀,m₁,… before the lift. Combining a finite family
by disjoint union gives a compact metrizable space Y and a continuous
surjection a : Y → H with fibres of size at most k, together with
locally constant mᵣ : Y → ℕ with mᵣ ≥ r. The lift implies that each

    Vᵣ = {y | a(y)ᵢ > 0 for some i < mᵣ(y)}

is a countable union of clopens in Y. Indeed a representative over
Y is a single continuous stream there. For lifting the whole sequence
just take mᵣ = r.

**Freeze k tests.** Each mᵣ has a finite upper bound Mᵣ by compactness.
Pick k coordinate numbers i₁,…,iₖ and k tests r₁,…,rₖ with

    i₁ = 0,    rⱼ = iⱼ + 1,    iⱼ₊₁ > M_{rⱼ}.

Restrict the base to the closed cube where only these k coordinates
can be nonzero and restrict Y to its inverse image. Write t₁,…,tₖ
for the coordinates in this cube. On the restricted Y, V_{rⱼ}
is exactly the inverse image of

    {t | t₁ > 0 or … or tⱼ > 0}.

This works even though the chosen subsequence may vary over Y.

**Cut out a box, starting at the last coordinate.** Choose positive
side lengths bₖ,…,b₁ in that order, starting with bₖ = 1. Once bⱼ
is chosen, the compact inverse image of the face tⱼ = bⱼ is in
V_{rⱼ}. Cover it by finitely many of the clopens in that union.
Their union Kⱼ is clopen and misses the inverse image of the set
where the first j coordinates vanish. Its compact image therefore
satisfies max(t₁,…,tⱼ) ≥ cⱼ for some cⱼ > 0. At each subsequent
step choose the earlier side length smaller than every c already
obtained. On the resulting box 0 ≤ tⱼ ≤ bⱼ, the test Kⱼ is true
above the entire upper j-face and false above the entire lower
j-face. Indeed on the lower face the first j coordinates are all
strictly below cⱼ.

**The contradiction.** Rescale the box to a unit cube. Partition
its inverse image by the k clopen tests. The images of the pieces
are closed sets Fᵥ indexed by bit vectors v in {0,1}ᵏ. They cover,
at most k contain any point by the fibre bound, and Fᵥ misses the
face tⱼ = 1−vⱼ for every j. This contradicts the covering dimension
of the cube. Here is the short argument to make the bound explicit.

Thicken the nonempty Fᵥ to relative opens retaining the missed faces
and multiplicity at most k. This is possible by compactness and the
finitely many empty intersections of k+1 members. Take a partition
of unity subordinate to the opens, for example by normalizing distances
to their complements. The average g of the vertices v with these
weights maps every face into itself. It hits each interior z by
Brouwer's fixed point theorem applied to the coordinatewise clamping
of t+z−g(t) to the cube. No fixed point can be on a face, so at the
fixed point g(t) = z. But the image lies in the finite union of convex
hulls of at most k vertices each, which has empty interior in
dimension k.

Hence neither sequence lifts, even after a cover and passage to a
cofinal subsequence. This disproves the internal universal lifting
assertion at the terminal probe. It does not assert an internal
negation at every point. The same argument rules out lifting a fast
subsequence of the sₙ with its exact values retained, as distinct
from selecting approximations to those values.

## 4. The output behaves differently in the two sites

**Finite-fibre covers.** Every open U of Y is the positivity locus of
a continuous function Y → I, for instance truncated distance to its
complement, with the constant 1 for U = Y. Pull back b along that
function. This one cover has fibres of size at most two and reveals a
stream for U. Likewise every continuous real function is bounded on Y
and has a fast rational presentation after scaling to I and pulling
back b. The scale can be an integer and the binary precision increased
by a fixed amount. Thus D₁ consists of all opens and A₁ of all
continuous real functions. Countable union and the uniformly convergent
sum Σₙ 2⁻ⁿ⁻¹ fₙ for |fₙ| ≤ 1 are natural operations. A Cauchy
approximation converges uniformly by its prescribed rate, and its
limit satisfies the required closeness estimates by taking limits
pointwise. All these constructions commute with restriction.
One can reveal digits of an output without revealing digits of every
input. In particular the next stage adds no values here. Constant
sequences already present every value at that stage and hence lift
entire sequences of such values as well.

**Coordinate covers.** On H a section of either quotient depends
on only finitely many coordinates. Indeed refine a presentation cover
by a clopen partition of H_F and glue the representatives there.
With the finitely many chosen digit streams fixed, the remaining
cube of unrestricted coordinates is connected. The representing
bits or rational entries are constant on it. Any two points agreeing
on F admit the same choices of these finitely many streams. This
proves finite dependence. Conversely any open or continuous function
depending on a finite set of coordinates can be presented over H_F,
by using the clopen basis of the corresponding finite product of
Cantor spaces. For real functions use finite clopen partitions of
arbitrarily small oscillation with rational values.

In particular, the union of the Uₙ of §3 depends on infinitely
many coordinates. It has no truth code in D₁. Even a **least upper
bound** of this sequence in the implication order on D₁ cannot
exist internally as an operation. Such a bound, restricted to each
point, must compute the ordinary Boolean join there. At a point the
given sequence evaluates to ordinary truth values and every basic
cover of a one-point probe has a member with a section. Equivalently, at a point
outside the union, bottom bounds the entire restricted sequence.
So a least upper bound would represent exactly that union.

Likewise the partial sums

    sₘ(x) = Σ_{n < m} 2⁻ⁿ⁻¹ xₙ

belong to A₁ and satisfy |sₗ−sₘ| ≤ 2⁻ᵐ for l ≥ m. For rational δ > 0
use sₘ at the least m with 2⁻ᵐ < δ. This gives a Cauchy approximation.
Its only possible limit is the weighted sum, which varies in every
coordinate. There is no such section of A₁. No bounded averaging
operation on this interval can satisfy even the shift law, since
iteration leaves a remainder bounded by 2⁻ᵐ. This is an obstruction
to the actual operations on these particular quotients.

## 5. Applicability to tree codes

For ordinary well-founded trees with leaves true and false and
countable existential nodes, truth is equivalent to reaching a true
leaf along a finite address. The implication from truth follows by
tree induction, and the converse by following the address. The
address test is decidable by finite traversal, using a failed test if
the path goes past a leaf. Enumerate all finite addresses to obtain
a binary stream from a tree. Conversely a stream gives one node with
the indicated constant leaves. Thus the truth quotient is D₁ and
any lift to these trees would give a lift to streams. The same applies
to finite conjunctions by using finite evidence trees. No claim here
concerns a larger vocabulary of leaves carrying arbitrary predicates.

**Changing the congruence does not help on these trees.** In either
model let L be any bounded countable-join poset with ⊥ ≠ ⊤ internally.
Let w range over ordinary trees on the two constants, binary joins
and countable joins, and write e(w) for evaluation in L. Then

    e(w) ≤ z    ⇔    (T(w) ⇒ z = ⊤).

Indeed this holds at the constants, and at a join the least upper
bound test on the left and existential elimination on the right give
exactly the same conjunction of tests on the children. Consequently
equivalent truths imply equal evaluations. In these sites the converse
holds too. Restrict to each one-point probe. There T(w) is either true
or false, since it is represented by a stream there. The displayed
test gives e(w) = ⊤ or e(w) = ⊥ respectively. Equality of evaluations
thus gives the same open on the original probe, hence equivalent
truths by §2. Only truth opens are being tested pointwise here.
No pointwise detection of equality in L is assumed.

Thus the image of evaluation is canonically D₁, by equality of
kernel pairs and the stream-to-tree construction. In particular the
map from trees to L fails the lifting test even for an increasing
sequence **in its image**. Use the image of the Uₙ, which is increasing
by the displayed test. A lift would give streams for those opens.

In particular there is no infinitary congruence on these trees
containing the bounded countable-join equations, separating the
constants, and with quotient projection surjective after raising to ℕ.
Otherwise the operations would descend, because their input maps
would be covers and pointwise related families have related joins.
All the laws descend by lifting their variables, which comprise
finite products of individual and sequence variables. The quotient
would then be such an L with evaluation the quotient projection.
This rules out even that route to **mere noncollapse**, without
requiring the quotient to compute truth. Additional leaves with
arbitrary assigned values are outside this conclusion.
