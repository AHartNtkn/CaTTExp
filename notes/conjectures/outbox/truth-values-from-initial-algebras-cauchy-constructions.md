# What cannot give a uniform bound on Cauchy tests

There is an obstruction beyond the failure of simultaneous lifts to
rational sequences. **No fixed construction from discrete objects
by the following operations gives a uniform coding object for the
rational lower tests, even up to double negation.**

* Subobjects, finite limits, sums over a constructed base and
  ordinary function objects into a constructed object.
* Dependent products, including along arbitrary maps into a
  constructed base, as specified below.
* **Effective quotients by arbitrary equivalence relations.**
* Ordinary W-types with constructed object of shapes and arbitrary
  arities.

These operations may alternate. The result also covers externally
specified set-indexed products and coproducts of such constructions.
The qualification “fixed” is important. Each construction has a
rank estimate. The example is chosen after that estimate. The
theorem does not rule out an initial algebra whose **recursive**
definition uses equations, an essential distinction in applying
it to the question.

## 1. Setting and the test on an object

Use the sites of *How far up the Cauchy hierarchy can the rational
tests occur?* Briefly, probes are subsets of products of countably
many coordinates. Rank zero means discrete rationals and each
positive ordinal up to Λ labels a real coordinate. Arrows select
coordinates of equal or lower rank or use constants. Covers split
a rational coordinate, restrict a real one along open intervals covering its range,
lower a nonzero limit rank to all positive smaller ranks, or adjoin
all approximants of a successor coordinate simultaneously, of rank
one lower and errors strictly below 2⁻ⁿ. Also cover the empty
probe by the empty family. Write J_a for an open interval of rank a.
All statements about sections mean sections of sheaves, evaluated
on the indicated probes.

For 1 ≤ b ≤ a ≤ Λ say X satisfies C(b,a) if for every parameter
probe U and open interval J, every section of X on U × J_a
restricts on U × J_b to a section pulled back from U. In particular
it agrees there with its value at any specified t in J. We may
use any sheaf as parameter, since probes generate. This is equality
of sections with parameters, **stronger** than constancy on points.
C(b,a) implies C(b′,a′) for b′ ≤ b ≤ a ≤ a′, with b′ positive.

A bound function for X assigns to each positive ordinal b an ordinal
f(b) ≥ b such that C(b,f(b)) holds whenever the labels fit. Use
nondecreasing functions, and increase a bound whenever convenient.
They are external estimates on a construction, independent of Λ.

Why test for this? At rank f(1)+1 consider the coordinate t on
(−1,1). By the companion this is a generated Cauchy value with
positivity exactly t > 0 at points. Suppose a predicate P on X
represented even the double negation of this test locally. Restrict
a witnessing cover around 0 to an interval of rank f(1), by the
restriction lemma. The witness there must be constant on points by
C(1,f(1)). The two signs give a contradiction since double negation
is ordinary Boolean double negation at the singleton probe. This
rules out *every* predicate on X, even predicates chosen after
seeing the example.

## 2. Simultaneous restriction on a compact segment

The following strengthening of the restriction lemma is useful for
quotients. A pointwise argument alone would be insufficient since
quotient sections need not be determined by their values on points.

Let 1 ≤ c < a. Given a covering sieve on U × J_a and a nonempty
compact interval K inside J, one can cover U by U_i so that for
each i finitely many open intervals H inside J cover K and

    U_i × H_c → U × J_a

belongs to the sieve for each of them. The finite list can depend
on i.

Use the same induction on a well-founded tree of basic covers.
Maintain the parameter factor separately. On the interval side
the original variable t still has label > c. Some direct approximants
are still equal to t, with labels ≥ c and no children depending on
them. Every other coordinate is a constant. The assignment is valid
on an open interval containing the compact interval under consideration.

* At a parameter step take the parameter cover and apply induction
  separately on its pieces.
* At an open split on t, cover the compact interval by finitely many
  smaller compact subintervals, each with an open neighbourhood
  lying in a chosen member. Use that member on each. At a lowering
  step on t choose label c+1. For an approximation step on t
  give the new coordinates value t, as their labels permit.
* Before acting on a still variable approximant of t, subdivide
  into finitely many compact subintervals on which it can be fixed
  at a constant, for instance its value at a centre point. Choose
  the pieces small enough that the strict error bound continues to
  hold on an open neighbourhood of each. As this approximant has
  no dependents, no other constraints change. These assignments
  need only preserve the original parameter and t.
* For a constant select a permitted value, lower label or constant
  sequence of approximations as appropriate.

For each finite subdivision apply induction on the relevant
subtrees and take a common refinement of the finitely many parameter
covers obtained, using pullback of covering sieves. This last
refinement is what allows a fixed parameter piece for a chain of
overlapping intervals. At a leaf restrict to the neighbourhood
already constructed. This proves the assertion. Open subintervals
covering J induce a cover of J_b by the site rule, which asks
the intervals to cover the range of the coordinate on the current
probe.

## 3. Closure estimates

**Discrete objects.** C(b,b) holds for each discrete constant object
by the discrete case of the restriction lemma. Subobjects inherit
any bound by comparison with the restriction at a fixed t. Products
inherit a common bound by projections, so take the pointwise supremum
of the bounds for an external set of factors. For a coproduct, the
summand index in the discrete indexing object comes from the
parameter alone. Locally on the parameter it is a fixed summand,
so again a common bound works. For X^D use D as an additional
parameter, with no restriction on D.

**Families.** For Y → B assume the base has bound f. Suppose with
base parameter fixed the fibres have bound g, uniformly. This means
that for a map U → B and a lift of its pullback to U × J_{g(b)}
into Y the lift becomes independent of the interval at b.
A bound on the total object Y implies this fibre assertion.
Then the total object has bound f(g(b)). First make the base
independent at g(b) and then the lift independent at b. This also
treats a dependent sum. For a dependent product along D → B,
a uniform fibre bound for the family over D suffices. After fixing
the base, use U ×_B D as an extra parameter and apply the fibre
condition to evaluation. Curry back. Thus the same composite bound
works on the total product. The intermediate parameter can be any
sheaf. No assumption that arbitrary fibres have a common bound
merely from individual bounds is used.

**Quotients.** For a cover X → Y and X of bound f, use

    g(b) = f(b) + 1.

Take a section of Y on U × J_{g(b)}. On a covering sieve it lifts
to X. Apply §2 with c = f(b) on any compact segment K in J.
On each resulting interval and parameter piece there is an actual
lift, hence at rank b the section of Y comes from the parameter.
On overlapping intervals the constants agree by evaluation at any
point of overlap. Discard intervals missing K. The overlap graph
on K is connected, so these sections on each parameter piece
all agree with the value at any fixed point of K. Equality descends
over the parameter cover. By taking K containing a fixed t₀ of J
and a neighbourhood of any other specified t, then covering J by
these neighbourhoods, this proves C(b,g(b)). The proof uses no
choice of a lift on the whole interval and no test of Y by points.

**Ordinary well-founded trees.** Let W have shapes B with bound f
and positions D → B. Use

    g(b) = sup_{n < ω} fⁿ(b).

Here f⁰(b) = b. No bound on D is required. For clarity, compare
trees to depth n recursively. At depth zero every pair agrees.
At depth n+1 require equal root shapes and depth n agreement of
the children at every position of this common shape. Each depth
is a fixed external finite construction.

A tree over U × J_{fⁿ(b)} agrees at rank b to depth n with its
value at any fixed t₀. For the step n+1, the shape becomes
independent at fⁿ(b). On that interval the children are a family
of trees with the positions pulled back from U. Apply the depth n
claim with those positions as extra parameters. This proves the step.
A tree at g(b) can be restricted to every one of the required
starting ranks, giving agreement at every finite depth at rank b.

In this sheaf topos the intersection of the depth relations exists.
Agreement at all depths implies equality by W-induction on the
first tree with the second universally quantified. The root shapes
agree, and the children agree at every depth by using depth n+1
of the parents. Apply induction and extensionality of the constructor.
This proof uses neither a bound on the heights of the trees nor a
representative of the whole tree at all depths simultaneously.

These calculations are external to the example. Starting from a
specified expression, use the estimates recursively and then take
Λ large enough. Equivalently perform the estimates with ordinals
before choosing Λ. For a set-sized well-founded expression, evaluating
one bound uses a set of subcalculations. There is no need for the
kernel itself to have arbitrary products, classes of functions on
ordinals or a chosen sequence of representatives.

## 4. Consequences and limitations

The same obstruction applies to any object covered by one of the
constructed objects. For example one may put arbitrary equivalence
relations on tree codes, take powers of the resulting objects and
take further quotients. A single W-type with shapes of bound b ↦ b+1
has bound b ↦ b+ω. Thus the obstruction allows arbitrarily complicated
shapes and arbitrarily many levels of finite inspection inside a tree.

It is also relevant to the criterion stated with a bound only on
zero tests in **generated** objects. The interval coordinate used
in §1 belongs to a generated object in the model. A local code for
its zero test must work also on the smaller interval mapped into
its witness cover. Taking arbitrary equivalence relations on codes
cannot evade this restriction.

In contrast, applying these formulas to an inductive definition
which uses a quotient of the recursively generated sort would
require bounding the output in terms of itself. For instance the
quotient estimate asks for one more rank. The argument does not
supply such a bound, and the actual initial real object in the
topos must escape the estimates. Thus the result locates a need
for constructions beyond the listed ones, while leaving the
original question about initial algebras with equations open.
