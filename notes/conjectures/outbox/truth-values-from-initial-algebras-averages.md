# A separate test for noncollapse of the Cauchy reals

Let R be the initial separated complete premetric space with a short
map rat from ℚ, in the setting of the question. A Cauchy approximation
has xδ ∼_{δ+η} xη at all positive rational indices. The required limit
satisfies xδ ∼_{δ+θ} lim x for every δ,θ > 0.

The next condition on a single operation is **equivalent to**
rat 0 ≠ rat 1. The sufficiency proof uses no initial poset, choice or
predicate classification. In particular one could address the real
numbers even if noncollapse of the initial join poset resists.

## The condition

There exist a rational vector space G, a symmetric convex subobject
B of G containing 0, a point e in B different from 0, and a map
M : B^ℕ → B with the following equations in G, where S drops the first
entry of a sequence.

    2 M(x) = x₀ + M(Sx)
    M(x/2) = M(x)/2.

Here convexity is closure under binary rational convex combinations.
B need not absorb G. There is no order or metric in the condition.
This is related to midpoint iteration in Escardó and Simpson,
*A Universal Characterisation of the Closed Euclidean Interval*
(<https://martinescardo.github.io/papers/interval.pdf>). The proof below
only uses the two displayed equations for this particular ball.

## From the equations to separation

Write rB for {r b | b ∈ B} for positive rational r. Membership is
equivalently v/r ∈ B, so no choices of representatives will be needed.
Convexity gives rB + sB ⊆ (r+s)B and rB ⊆ sB for r ≤ s.

**Separation lemma.** If v belongs to 2⁻ⁿB for every n, form the single
sequence xₙ = 2ⁿ v in B. Then x = (Sx)/2, whence
2 M(x) = M(Sx). Subtraction in the shift equation gives v = 0.
In particular the two identities enforce the separation property
even if B was given without any assumption on its infinitesimals.

On G put u ∼_ε v when u−v ∈ rB for some 0 < r < ε.
Symmetry, reflexivity and the triangle inequality follow from the
ball laws. Closeness at every tolerance implies equality by the lemma.
The map q ↦ q e is short by symmetry and rational convexity, and
distinguishes 0 and 1.

**Completeness.** Given a Cauchy approximation a, put

    tₙ = 2⁻ⁿ,     xₙ = (a(tₙ₊₁) − a(tₙ)) / (3 tₙ/2).

This is a sequence in B since tₙ + tₙ₊₁ = 3 tₙ/2. Define

    L = a(1) + 3 M(x).

For every n one has L = a(tₙ) + 3 tₙ M(Sⁿx). The base case is the
definition. The shift equation splits the correction at n into

    (3 tₙ/2) xₙ + 3 tₙ₊₁ M(Sⁿ⁺¹x),

whose first term is the increment of a. Given δ,θ > 0 take n with
4 tₙ < θ. Then

    L − a(δ) ∈ 3 tₙ B + (δ + tₙ) B ⊆ (δ + 4 tₙ) B.

This gives exactly the required strict tolerance. Thus the map
q ↦ q e extends along rat by initiality. Equality of rat 0 and rat 1
would give 0 = e.

## From separation to the equations

Use the established algebraic properties of R in the question. It is
an Archimedean lattice-ordered ring with the rational operations,
|u−v| < ε characterizes closeness, and the order is closed under
limits. Under rat 0 ≠ rat 1 the rational inclusion reflects order.
Take G to be its additive rational vector space, B the interval
from −1 to 1, and e = 1. Put

    pₙ(x) = Σ_{k < n} 2⁻ᵏ⁻¹ xₖ.

Then |pₙ| ≤ 1 − 2⁻ⁿ, and |pₘ − pₙ| ≤ 2⁻ⁿ for m ≥ n, by the
finite geometric sum. For each rational δ > 0 take the least natural
number n with 2⁻ⁿ < δ. This is decidable search with a bound obtained
from the rational denominator. The pₙ so selected form an approximation,
so their limit M(x) exists and belongs to B. For every fixed n,

    |M(x) − pₙ(x)| ≤ 2⁻ⁿ

by the tail inequality and closedness. The equalities
2 pₙ₊₁(x) = x₀ + pₙ(Sx) and pₙ(x/2) = pₙ(x)/2 therefore pass to
the limit. Equivalently their errors at M are bounded by
2 · 2⁻ⁿ and 2⁻ⁿ respectively, for all n, which forces zero.

## How this differs from the join test

In any such G the shift equation determines M uniquely. For two
solutions the difference of their values lies in 2⁻ⁿ(2B) for every n
by iteration and symmetry. Apply the separation lemma to half the
difference. This uniqueness does not supply existence.

On R, positivity of M on a nonnegative sequence is equivalent to
positivity of some term. One positive term gives a positive lower
bound. Conversely take a positive rational lower bound on M and a
tail smaller than half that bound. The resulting finite sum has a
positive rational lower bound. A positive term follows constructively,
for instance by approximating the finitely many terms by rationals
to within a quarter of that lower bound and taking a largest rational
approximant. The total of the weights is at most one.

Consequently averaging supplies an existential truth computation on
actual nonnegative inputs. Its value depends on the amplitudes and
positions. A sole 1 in positions zero and one gives respectively
1/2 and 1/4. The equations of a join poset do not follow. Conversely
an arbitrary sequence in the quotient by equivalence of positivity
is not given with amplitudes. The result above is an exact algebraic
reformulation of (∗∗). Existence of the required G from the
initial-algebra axioms remains to be proved or refuted.
