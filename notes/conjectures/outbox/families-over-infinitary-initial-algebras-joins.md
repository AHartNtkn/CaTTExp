# Countable joins and separation of the rational points

Work in a locally cartesian closed pretopos with a natural numbers object
and the initial algebras of the question in each slice. All element
arguments below are internal. Write Σ for the initial bounded poset with
countable joins, and put

    T(x) := (x = ⊤)                 D := (⊥ = ⊤).

There are two separate tests. The first asks whether the least upper
bound realizes a particular existential quantifier. The second asks only
whether the bounds are distinct. **The second alone suffices for
rat 0 ≠ rat 1.** In particular, an equality of the two rationals
would force *every* bounded poset with countable joins to collapse,
even one with no specified interpretation of truth.

## 1. What initiality already gives

For any bounded poset L with countable joins, let h : Σ → L be the
unique homomorphism. For every x in Σ and a in L,

    h(x) ≤ a    iff    (T(x) ⇒ a = ⊤).

The forward implication uses preservation of top. For the reverse, induct
on x with a universally quantified. Bottom and top are immediate. For a
join, each T(xₙ) implies T(⋁ x) by the upper bound inequality. Hence each
h(xₙ) ≤ a by induction, and their join is ≤ a. This uses only induction
for a subobject. For example, the subobject of x satisfying the assertion
for every a is closed under all operations and inherits all equations.

Take L = Σ. Then x ≤ y iff T(x) implies T(y). Thus **T is already
extensional**. This proof gives no primeness of top. Indeed, for
s : ℕ → Σ write Q(s) for ∃n T(sₙ), with ∃ interpreted by image.
Applying the test twice gives

    T(⋁ s)  ⇔  ∀y : Σ, ((Q(s) ⇒ T(y)) ⇒ T(y)).

For the reverse implication take y = ⋁ s. For the forward implication,
Q(s) ⇒ T(y) gives sₙ ≤ y for every n. This is an exact formula for
the least represented upper bound of Q(s). In particular,

    Q(s) ⇒ T(⋁ s) ⇒ ((Q(s) ⇒ D) ⇒ D).

Even under ¬D the last proposition is only ¬¬Q(s). Also ¬D itself
cannot be inferred from the order test, which works for the singleton
poset as well.

## 2. An exact test for the join fragment of Questions 1 and 2

The following statements are equivalent.

1. D is false and T(⋁ s) implies Q(s) for all s. This is (∗).
2. Σ has a subobject satisfying the truth clauses for its constants
   and joins.
3. Some object of extensional truth values contains true and false
   and represents countable existential quantification on its own
   sequences.
4. D is false and the **single family** Q over Σ^ℕ is representable
   as equality to top in *some* bounded poset L with countable joins.
   That is, there is a map p : Σ^ℕ → L with p(s) = ⊤ iff Q(s).
   There is no requirement that p preserve any operations.

Indeed 1 gives 2 and 3 by §1, and 4 by taking p(s) = ⋁ s.
For 2, if the subobject is P, induction proves P(x) ⇒ T(x), using
the upper bound inequality in the join step. The converse follows by
substitution at top. For 3 order the object by implication of its truth
predicate. Extensionality gives antisymmetry and the clauses give least
upper bounds. Apply initiality and pull back truth to obtain 2.
For 4 apply §1 to h : Σ → L. Each h(sₙ) ≤ p(s), since T(sₙ) implies
Q(s). Thus h(⋁ s) ≤ p(s), giving 1. The proof of this last implication
even allows a separate L and a for each s in its parameter context,
provided the initiality test is available there.

More generally take any fixed finite list of arity families Bᵢ → Iᵢ,
including binary joins. Use bounded posets with joins for each fibre.
These have a presentation by equations. Use a binary join semilattice
with bounds and impose the following inequalities as equations
(u ≤ v means u ∨ v = v).

    x_b ≤ J(x),     J(const z) ≤ z,     J(x) ≤ J(b ↦ x_b ∨ y_b).

Then J(x) ≤ J(const z) ≤ z when z is an upper bound, by taking
y constant at z. Empty fibres cause no problem. The same induction
and representation test work with b in a fibre in place of n. In
this generalization let Σ denote the initial poset for that list
through the end of this section.

**Finite conjunction comes for free.** For y in Σ take the interval
from bottom to y. It has the same joins, computed in Σ, and top y.
The homomorphism to that interval, composed with inclusion, gives
m(x,y). To obtain it jointly in x and y, use the homomorphism to the
poset of sections of the intervals over y, ordered pointwise, then
evaluate. Clearly m(x,y) ≤ y. Induction on x gives m(x,y) ≤ x,
since all joins are computed in Σ and the inequality holds at both
constants. As m(⊤,y) = y, this proves

    T(m(x,y)) ⇔ T(x) ∧ T(y).

Thus for clauses built from truth, falsity, finite conjunction and
these disjunctions, the scheme for all equational algebras with
ordinary polynomial input tuples and independent truth decorations
is equivalent to 3 for these arities. Necessity uses just the presented poset. Its equations
hold on propositions because disjunction is a least upper bound for
implication. For sufficiency decorate each sort by the representing
object (take the initial poset with T by 3 ⇒ 2 ⇒ 1), interpret the
clauses on the decorations and take the initial section. Extensionality
turns each stipulated logical equivalence into equality of decorations.
This argument does not turn a universal quantifier into a
disjunction. In particular the induction in §1 has no corresponding
step from T(⋀ x) ⇒ T(y) to an upper bound on each x_b.

## 3. A complete premetric space from order alone

Let L be any bounded poset with countable joins. Use the object Y of
maps U : ℚ → L satisfying

    U(q) = ⋁_{r < q} U(r).

The displayed join can be indexed by all rationals with bottom in the
other positions, using decidable rational comparison. The rational and
positive rational index sets have explicit countable enumerations.
Repeated entries do not affect a least upper bound. Every such U is
monotone by the upper bound inequality.

Put U ∼_ε V when some rational 0 < c < ε satisfies, for all q,

    U(q) ≤ V(q+c)       and       V(q) ≤ U(q+c).

Symmetry is built in and two witnesses add for the triangle inequality.
If U ∼_ε V for all ε, take r < q and ε = q − r. Then
U(r) ≤ V(r+c) ≤ V(q). Take the join in r to obtain U(q) ≤ V(q)
and use symmetry for equality. No simultaneous selection of c is needed.

For an approximation U with U_δ ∼_{δ+η} U_η define

    V(q) = ⋁_{δ > 0} U_δ(q−δ).

This is monotone. For each δ, roundedness expresses U_δ(q−δ) as the
join of U_δ(t) for t < q−δ. Each of these is ≤ V(t+δ), so V is
rounded. To prove U_η ∼_{η+θ} V use c = η + 2θ/3.

* For every δ, the approximation inequality with a shift smaller than
  δ+η gives U_δ(q−δ) ≤ U_η(q+η) ≤ U_η(q+c). Take the join.
* With δ = θ/3 it gives U_η(q) ≤ U_δ(q+η+δ) ≤ V(q+c).

Thus V is a specified limit. The proof uses elimination of joins by
**upper bounds**, with no inference from a join being top to one of
its terms being top.

Send r to the function f(r) taking value ⊤ when r < q and ⊥ otherwise.
Rational density gives roundedness. For |r−s| < ε a shift strictly
between |r−s| and ε witnesses closeness. At q = 1 the values for 0
and 1 are respectively ⊤ and ⊥. Initiality of the complete premetric
space R therefore gives

    rat 0 = rat 1  ⇒  ⊥_L = ⊤_L.

Taking L = Σ gives ¬D ⇒ (∗∗). In turn D implies collapse of
every such L by the homomorphism from Σ. This argument does not
construct L from separation in R.

## 4. An equivalent test using only increasing sequences

In fact D holds exactly when **every internal poset with suprema of
increasing sequences has discrete order**. Read the forward statement
as a scheme, one assertion for each object, and the reverse statement
just at Σ. In particular *any* such poset with two provably distinct
comparable elements suffices for (∗∗). No binary join operation on it
is needed.

Here is the construction. For a bounded poset X with increasing
sequential suprema let M be the subobject of X^X consisting of
inflationary monotone maps preserving those suprema. It is closed
under composition. It also has pointwise suprema of increasing
sequences. Indeed, for increasing fᵢ and xⱼ, both iterated suprema of
fᵢ(xⱼ) are the supremum of the diagonal fₙ(xₙ), by taking n = max(i,j).
This proves preservation for the pointwise supremum. Composition
preserves these suprema in each variable.

Inside M take L consisting of idempotents commuting with every member
of M, ordered pointwise. Identity and constant top are its bounds.
The latter commutes because every member fixes top. Composition gives
binary join in L. It is a commuting idempotent above each factor by
inflationarity, and f,g ≤ h implies fg ≤ hh = h for h in L. Suprema
of increasing sequences stay central by separate preservation, and
idempotence follows from the same diagonal calculation applied to
fᵢ fⱼ. Thus finite prefix joins followed by an increasing supremum
give countable joins in L. If D holds, the bounds in L agree.
Evaluation at the bottom of X identifies its bounds.

For arbitrary X and x ≤ y apply the construction to the interval
from x to y. To avoid any assumption about stability of initiality,
one can take the single bounded poset of sections of the family of
these intervals over all comparable pairs, with pointwise order and
increasing suprema. Equality of its two bound sections says exactly
that every x ≤ y gives x = y. Conversely Σ itself has increasing
suprema and ⊥ ≤ ⊤, as required.

The same construction sharpens the test in §2(4). It suffices to have
a poset X with increasing suprema and two maps u ≤ v from Σ^ℕ to X
with u(s) = v(s) iff Q(s). Use the family of intervals from u(s)
to v(s), indexed by s. In each fibre use the central idempotents
above. The poset of their sections has pointwise countable joins, so
there is a homomorphism from Σ to it. Evaluating this homomorphism
at the parameter s gives a homomorphism to the fibre there. By §1,
the image of each sₙ in that fibre is ≤ its bottom, since T(sₙ)
implies Q(s), which makes the interval a singleton. Consequently
T(⋁ s) forces the fibre bounds to agree and hence Q(s). Here §1
with a parameter is just the same induction with the parameter
universally quantified. Conversely under (∗) take X = Σ, u(s) = ⋁ s
and v(s) = ⊤. As in §2(4), ¬D is a separate premise.

## 5. Scope

The order test, the equivalences and the cut construction use neither
a universe nor choice. They reduce the two examples to different
obligations. One still needs to rule out D for the sufficient condition
in §3, and to represent Q for the remaining implication in (∗).
Extensionality of T alone settles neither obligation.

For comparison, Martín Escardó's Agda development
*QuasiDecidable* (<https://martinescardo.github.io/TypeTopology/NotionsOfDecidability.QuasiDecidable.html>)
defines τ by σ-recursion with target Ω and uses τ for both
nontriviality and reflection of top. That application of σ-recursion
requires initiality against the larger target. The test in §1 uses
only targets in the given category.
