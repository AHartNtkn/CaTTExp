# How much of a real representative is needed?

In the locally cartesian closed pretopos of the question put eₙ = 2⁻ⁿ.
Take P to be the object of rational sequences r with

    |rₙ − rₘ| ≤ eₙ + eₘ,

and p : P → A the effective quotient by
∀n |rₙ − sₙ| ≤ 2eₙ. Write D for the quotient of binary streams by
equivalence of having a 1, q for its projection. All existences
of representatives below are **mere** and allow parameters.

There is a difference between selecting approximations of a sequence
and selecting an approximation **to every precision at every term**.
The first can characterize completeness exactly. The second is
equivalent even to a particular binary selection principle. The
distinction persists for increasing sequences.

## 1. Elementary metric conventions

For a class x = p(r) and a class y = p(s), read |x−y| ≤ c as

    ∀k, |rₖ − sₖ| ≤ c + 2eₖ,

and |x−y| < c as the same bound with some smaller nonnegative rational
in place of c. For a rational argument one can use its constant
stream. Non-strict one-sided comparisons use the corresponding
one-sided inequalities. For example x < b for rational b holds iff
some rₖ + eₖ < b. Here are the needed checks.

* A bound with any fixed multiple of eₖ in place of 2eₖ implies the
  displayed bound. Compare the entries at k through the entries at
  arbitrarily large l. The resulting upper bound is c + 2eₖ plus
  a fixed multiple of eₗ, hence ≤ c + 2eₖ by rational arithmetic.
  This proves transitivity of the equivalence, independence of
  representatives, and triangle inequalities by adding bounds.
* |x − rₙ| ≤ eₙ follows by comparing to every rₖ. Conversely,
  |x − tₙ| ≤ eₙ for all n makes t a name for x by the triangle
  inequality. Distance at most every positive rational implies
  equality by the quotient test.
* Rational affine combinations of finitely many classes have the
  usual estimates. On representatives, for coefficients aⱼ, read
  entries k+d where 2ᵈ ≥ Σⱼ |aⱼ| to get the required rate at k.
  Equivalent inputs give equivalent outputs. Maximum and minimum
  with constants act entrywise by the Lipschitz inequality. In
  particular clipping to the unit interval is available. These
  constructions descend because **finite** products of covers are
  covers. The same argument shows that a chosen name can be
  transformed by any of these operations without further choices.

No order comparison on A is assumed decidable.

## 2. The exact diagonal test

**Theorem.** A is Cauchy complete with the specified approximation
operation iff the following holds.

> For each sequence x in A with |xₙ − xₘ| ≤ eₙ + eₘ, there merely
> exists a rational sequence t with |xₙ − tₙ| ≤ 2eₙ for every n.

For necessity sample x at the least n with eₙ < δ for tolerance δ.
This is an approximation. Its limit L satisfies |L−xₙ| ≤ eₙ by the
triangle inequality at arbitrarily small tolerances. Take just **one**
representative t of L. This gives the assertion.

Conversely, |tₙ − tₘ| ≤ 3(eₙ+eₘ), so rₖ = tₖ₊₂ is a name. Its class
L satisfies |L − xₙ| ≤ eₙ. Indeed compare through tₖ₊₂ and xₖ₊₂,
obtaining the bound eₙ + eₖ + 3eₖ₊₂ for every k. Such a class is
unique, so existence of the operation follows without choosing t
as a function of x. For an arbitrary rationally indexed approximation
a use xₙ = a(eₙ). Then |L − a(δ)| ≤ δ + 2eₙ for every n, as required.

In fact it suffices to test **increasing** fast sequences with any
one fixed positive integer error multiplier in place of 2, provided
that multiplier is at least 2. For a general fast x use

    yₙ = (xₙ − 3eₙ)/4.

One has xₙ₊₁ − xₙ ≥ −3eₙ/2 and 3(eₙ − eₙ₊₁) = 3eₙ/2, so y
is increasing. The triangle bound gives |yₙ − yₘ| ≤ eₙ + eₘ.
An approximation u to y with error K eₙ gives 4uₙ + 3eₙ for x
with error 4K eₙ. Any fixed larger multiplier in the converse
proof is absorbed by reindexing with d such that 2ᵈ ≥ 4K+1.
The argument also gives a test just on increasing fast sequences in
the unit interval. Locally choose one rational within 1 of x₀.
This bounds the whole sequence y by a known rational, so translate
and divide by a fixed positive integer ≥ 1 to fit the interval.
Undoing this scale only changes the reindexing constant.

## 3. Full lifting is a binary selection principle

The following are equivalent.

1. p^ℕ is a regular epimorphism.
2. Every increasing fast sequence in the unit interval of A merely
   has a simultaneous lift to P.
3. For every sequence xₙ in the unit interval there merely is a bit
   sequence d such that

       dₙ = 0 ⇒ xₙ < 2/3,       dₙ = 1 ⇒ xₙ > 1/3.

Statement 1 implies 2. From 2, given **arbitrary** unit-interval
values xᵢ, take the partial sums sₙ = Σ_{i<n} 2⁻ⁱ⁻¹ xᵢ.
These are increasing and fast, with s₀ = 0. The operations on
finite lists are defined by recursion in A. Simultaneous names for
the sₙ give names for xᵢ = 2ⁱ⁺¹(sᵢ₊₁ − sᵢ) by the explicit rate
change of §1. In particular take an entry with error < 1/6 and
compare to 1/2 to obtain 3.

For 3 ⇒ 1, let xₙ be arbitrary, with no common bound. Apply 3 once,
using an explicit enumeration of all triples (n,a,b) with a < b
rational, to

    clip((xₙ − a)/(b − a)).

The bit supplies a correct choice of xₙ < b or xₙ > a respectively.
With these bits as data, for each n first search a positive integer
m until the tests for (−m,−m+1) and (m−1,m) give xₙ > −m and
xₙ < m. This decidable search terminates. Indeed xₙ is merely
bounded by a rational, and m sufficiently large forces both answers.
Least successful indices are unique, so this uses no countable
choice. Now trisect the current interval, testing the pair of interior
division points. Keep the left two thirds or the right two thirds
according to the bit. The intervals still contain xₙ, with lengths
decreasing geometrically. Their rational midpoints at lengths
≤ 2eₖ give a simultaneous family of names. No compatibility between
answers to different tests is required. Equivalently one can index
by the rational pairs directly using a fixed coding into ℕ.

Finally **q^ℕ epi implies p^ℕ epi**. For each xₙ the propositions
xₙ < 2/3 and xₙ > 1/3 have canonical classes in D. On a single
rational representative enumerate the successful strict rational
tests of §1. The class is independent of that representative, so
the construction descends before forming the sequence. Lift the
interleaved sequence of classes along q^ℕ. For each n search the
two resulting streams for the first success, breaking ties in a
fixed direction. One must succeed, since these two rational open
intervals cover the unit interval, as witnessed by a sufficiently
accurate approximation. The unique first-success rule gives 3.

The converse fails. In the example of *No fixed ordinal bounds the
stages of countable disjunction across all models*, §5, every sequence of real
classes has names locally but the countable power of q fails to
be epi. Thus the implication just proved is strict.

## 4. The bounded rational streams in the averaging construction

Take streams d with |dₙ| ≤ 1 and the quotient by equality of
Σₙ 2⁻ⁿ⁻¹ dₙ. This quotient is canonically the interval [−1,1] in A.
Moreover the two presentations convert to each other **on codes**.
In one direction use the n-term partial sums. The tail from n on has
bound eₙ, and equality is exactly the fast-sequence equivalence.

Conversely start with a name r for x in that interval. Maintain the
residual z₀ = x, zₙ₊₁ = 2zₙ − dₙ in the same interval. Approximate
zₙ within 1/8 by the rational obtained from rₙ₊₃ using the preceding
n affine steps. Choose dₙ = 1 if the approximation exceeds 1/4,
−1 if it is below −1/4, and 0 otherwise. In the first case zₙ is
positive, in the second it is negative, and in the third |zₙ| ≤ 3/8.
Thus the invariant holds and

    x = Σ_{i<n} 2⁻ⁱ⁻¹ dᵢ + eₙ zₙ.

All choices are decidable on the given code. The quotient map for
bounded streams therefore has epi countable power iff p does, by
§3 and restriction to the interval. The same goes for rational digits
in [0,1] with outputs in [0,1], by the affine change of interval.
This last assertion allows the digit 1/2. It does not require selecting
a binary expansion at a dyadic boundary.

Consequently in the finite-fibre site even the bounded quotient admits
the averaging operation on arbitrary sequences of classes, while some
increasing fast inputs have no simultaneous codes. In the coordinate
site the shift law already fails as an existence requirement for
that operation. The unit-interval partial sums from the companion
work for either convention on the digits.

## 5. The strict difference and its scope

Full lifting implies the diagonal test by taking one entry from
each name. In the finite-fibre site of *A sequence of quotient
classes need not lift, even when its join exists*, A is complete,
so the diagonal test holds. But §3(2) fails there, even allowing
a cofinal subsequence. Thus the diagonal test is strictly weaker
under the stated categorical assumptions. In the coordinate-cover
site even the diagonal test fails, by the explicit partial sums.

These are tests for A, the **first** quotient. Completeness of A
implies (∗∗), that rat 0 ≠ rat 1 in R, by its short rational
inclusion. Failure of the diagonal test does not imply equality of 0 and 1 in the initial
complete space. In the coordinate-cover model the second quotient
already supplies that space.
