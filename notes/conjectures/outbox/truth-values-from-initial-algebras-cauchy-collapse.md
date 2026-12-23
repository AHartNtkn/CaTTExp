# Effective quotients, W-types and the two particular initial algebras do not suffice

**Result.** There is a nondegenerate locally cartesian closed pretopos
with natural numbers and W-types in which both of the following
initial objects exist and are singletons, stably in every slice.

* Σ, the initial bounded poset with countable joins.
* R, the initial separated complete premetric space with a short
  rational map.

In particular both (∗) and (∗∗) fail. Even every poset with suprema
of increasing sequences is discrete. The category has **effective**
quotients and even external countable coproducts. The rational lower
test criterion fails there.

**Scope.** This is a counterexample to the weakening that asks for
these particular initial objects instead of every signature. It
is not a counterexample to the full question. Section 6 exhibits a
specific finite indexed signature with no initial algebra here.
In particular the construction isolates a further use of initiality
that a positive proof must make, beyond having Σ, R, inductive
predicates and ordinary W-types.

## 1. The category

Take the sheaf topos E from *How far up the Cauchy hierarchy can
the rational tests occur?*, with all positive **countable** ordinal
labels. There is a set of labels. Equivalently take the same site
with the upper bound ω₁ excluded. All constructions and proofs
on the site only require smaller labels when taking a cover.
Use ordinary classical set theory with choice externally.

For reference, probes use countably many coordinates, rational at
zero and real at positive labels. Arrows select coordinates without
increasing rank on substitution, or use constants. Covers reveal
rational values, restrict real coordinates along open intervals,
expose a sequence of one-rank-lower approximants at a successor or
lower a limit label to any positive smaller label in a covering
family. Write J_a for the probe of one variable in a nonempty
open interval J at rank a. A smaller label b ≤ a gives J_b → J_a.

Take the replete full subcategory B of sheaves X satisfying

    for each 0 < b < ω₁ there is b ≤ a < ω₁ such that C_X(b,a),

where C_X(b,a) means the following. Every section over U × J_a
restricts over U × J_b to one pulled back from U. Here U is any
parameter probe and J is arbitrary. Equivalently this holds with
any parameter sheaf by testing on probes. It is equality of sections,
not a comparison only on points. For fixed b the permissible a are
upward closed. We can take a nondecreasing bound f_X(b), for example
by taking least possible labels and then the supremum over all
positive labels ≤ b.

We recall three site facts proved in the two companion notes.

1. Constant discrete objects satisfy C(b,b). Covers split at the
   singleton. In particular the topos and B are nondegenerate.
2. For a cover over U × J_a, a lower rank c < a and a compact
   subinterval K of J, cover U so that on each piece finitely many
   open subintervals covering K lift into the sieve at rank c.
   To see the reason for strict decrease, approximate the original
   variable t by repeating t at the lower label. Before any individual
   approximant is inspected, hold it constant on a small interval,
   using its strict error margin. Induction on the covering tree
   and finite subdivision of K give the assertion.
3. For every a the coordinate t on J_a belongs to A_a, the a-th
   family of cuts obtained from rational constants by Cauchy limits.
   Its strict positivity belongs to D_a, the a-th family of truths
   obtained from decidable propositions by countable disjunction.
   At a point the two observations are the ordinary real t and
   the Boolean t > 0. These are calculations in E.

## 2. Closure and inherited structure

The estimates of *What cannot give a uniform bound on Cauchy tests*
apply within this single site. Every ordinal used by an estimate
at countable inputs stays countable.

* Subobjects keep a bound. Countable products and coproducts take
  the pointwise supremum of the bounds. For coproducts the index
  is discrete and can first be fixed locally on the parameter.
  In particular finite limits, disjoint finite coproducts and the
  natural numbers object are inherited from E.
* An ambient epi image of X has bound f_X(b)+1. Lift a section on
  a cover, apply fact 2 at c = f_X(b), then restrict to b. On
  overlapping intervals the resulting parameter sections agree at
  any point of overlap. Connectedness of the compact segment and
  descent on the parameter give the same section across it. Such
  segments suffice to compare with any fixed t₀ in J.
* For a dependent product over B₀ along D → B₀ with total input
  Y over D, use f_{B₀}(f_Y(b)). After the first restriction the
  base is fixed. Evaluate with the appropriate fibre of D as an
  extra parameter and restrict again. The argument also gives
  ordinary exponentials into members of B with any ambient domain.
* For a W-type with shapes X and any positions use the supremum
  of the finite iterates of f_X starting at b. Each finite depth
  can be compared after that many restrictions, making the shapes
  constant before comparing the children. Agreement at every finite
  depth implies equality by W-induction. In a slice the trees with
  matching base labels form a subobject of the ordinary trees on
  the total shape object. Equivalently impose on every edge that
  the child's base label is the required one. This gives the sliced
  W-type by the usual tree induction.

Thus B is locally cartesian closed. Ambient images, quotients of
equivalence relations and their pullbacks are inherited. Indeed the
quotient is an epi image and the universal property restricts by
fullness. Regular epis agree on these objects by factoring through
the ambient image. Monos agree by the diagonal test. Hence B is a
pretopos. The subobject posets of its objects are unchanged, as are
reindexing and therefore quantification along its maps. Least subsets
defined by closing a **fixed** carrier under the rules used here
can also be computed in E and are in B, since every subobject is.

Ordinary finitary equational theories on fixed sorts also retain
their usual term construction. Form ordinary term trees, take
the least congruence containing the equations in E, then take its
effective quotient. The congruence is a subobject on the trees,
and finite products of covers are covers, so operations and laws
descend. The quotient and its universal property restrict to B.

The same observations apply in slices over objects of B. In
particular a poset or a complete premetric structure in B is one
in E. Its sequence domains, approximation domains, relations and
mere existences have their ambient meanings.

## 3. Every increasing-sequence-complete poset in B is discrete

Work first in E. Fix a poset Y with the indicated supremum operation,
a pair u ≤ v, and parameters as needed. For each p in D_a and
u ≤ z ≤ v there is a unique element j(p,z) of [u,v] with

    j(p,z) ≤ w    ⇔    z ≤ w and (p ⇒ v ≤ w)        (u ≤ w ≤ v).

Prove existence through the stages, universally in z. For false use z,
for true use v. At a countable union of pₙ use the supremum of

    z₀ = z,       zₙ₊₁ = j(pₙ,zₙ).

Each step is inflationary by the displayed test, which also proves
the formula at the supremum. The operation on the previous level
is a map by uniqueness, so the sequence is defined by recursion.
At limits and on local presentations the formula gives unique
descent. This proof does not assume arbitrary binary joins in Y.

Now let Y be in B, possibly a family over a base in B. Use the
total object of Y to choose a with C_Y(1,a). On J_a for
J = (−1,1), apply the formula with p the positivity of t and
z = u. This gives a section of Y, with the comparable pair as
parameter. Its values at −1/2 and 1/2 are u and v. Restriction to
J₁ preserves these two evaluations and makes the section independent
of t. Hence u = v, also for generalized pairs. This last use of
parameters is essential.

A bounded poset of this kind is a singleton. Thus the singleton
with its unique operations is initial among bounded countable-join
posets. The argument works in every slice, so the initial object
is stable. Its bottom equals its top even though 0 ≠ 1 in ℕ.

## 4. Every short rational map to a complete space in B is constant

Here are the details avoiding any assumption about a real object
inside B. In E a rounded lower cut L satisfies

    L(q) ⇔ ∃r > q  L(r).

Write B_d(L,M) for mutual translation of the predicates by −d,
for example L(q) ⇒ M(q−d). These bounds add. Strict closeness
at ε means some B_d with 0 ≤ d < ε. A₀ consists of the cuts
of rationals. At a successor keep old cuts and adjoin the cuts

    L(q) ⇔ ∃δ > 0  L_{x_δ}(q+δ)

for approximations from the preceding stage, using positive rational
indices. Such a cut satisfies B_δ with x_δ. At a limit take unions.
Each cut at these stages is within B_η of some rational for every
positive η. This is by induction, approximating an entry of a
limit and adding the two errors. For rational cuts B_d means the
ordinary rational distance is at most d.

Let γ : ℚ → Y be a short map to a separated complete premetric
space in E. There is a unique interpretation h(L) at each of these
stages satisfying

    B_d(L,q)  ⇒  γ(q) ∼_{d+θ} h(L)     for every rational q,
                                             d ≥ 0 and θ > 0.   (1)

For precision in using tolerances, one may work throughout in the
subspace of reflexive points, those y with y ∼_ε y for all ε > 0.
This contains the rational images and is closed under limits by
comparison to a sufficiently close entry and back. On it closeness
is monotone. Any candidate for (1) is reflexive by the same comparison
to its rational approximants.

Uniqueness follows by comparing two candidates through the same
arbitrarily close rational. If candidates for L,M exist and B_d(L,M),
then h(L) ∼_{d+θ} h(M) for every θ > 0. Indeed approximate both
cuts by rationals within η, so the rationals differ by at most
d+2η. Use (1) twice with tolerance 2η and shortness between the
rationals at d+3η, taking 7η < θ.

At a rational use its image. At a limit head the interpreted entries
form an approximation by the comparison just proved. Take its limit.
If B_d(L,q), then B_{d+δ}(x_δ,q). Hence γ(q) is within d+2δ
of the interpreted entry at δ, and the entry is within 2δ of its
limit. This gives (1) since 4δ can be made smaller than θ.
At all steps existence descends by uniqueness. This constructs h
in E without choosing a sequence of representatives.

For Y in B take C_Y(1,a). On an interval J containing two given
rationals, interpret the coordinate t of rank a using h. At rational
points this evaluates to γ of those rationals. Restricting to J₁
shows that their images agree. This holds with arbitrary parameters
as in §3. One can use a single interval ℝ to include all rationals,
and ℚ is the coproduct of its ordinary rational summands.

The singleton with full closeness relations, constant rational map
and unique limits is therefore initial. The only possible map to
Y selects the common image of the rationals. This is a reflexive
point, and the constant approximation at it has that very limit
by separation, so the map is a homomorphism. This proves the claim
about R, also in slices.

## 5. Failure of the rational test bound inside B

Each D_a and A_a for countable a belongs to B. At successors use
subobjects of the appropriate tuple objects, sums and effective
quotients, and at limits countable coproducts and images. The
ambient inclusions and operations at each pair of levels therefore
exist in B. In particular A_a with its rational observations is a
generated Cauchy fragment **in B**. Its relative induction holds
in E and the subobjects and all the operations of the generation
test agree.

Given any proposed predicate on K in B take C_K(1,c) and use
A_{c+1}. The coordinate at rank c+1 gives an element whose positivity
cannot have even a local code up to double negation. Indeed a
witnessing sieve would restrict around 0 to an interval at rank c,
and the code would have equal values at both signs there. Singletons
detect the contradiction. This test of failure in E refutes the
formula in B because the objects of the formula, images, pullbacks
and quantifiers are inherited. It does not require all probes to
belong to B.

## 6. Exactly where the full signature hypothesis fails

Take the discrete object of all countable ordinals I = Δω₁ in B,
with its strict order. Consider this **one finite indexed signature**.

* A bounded poset X_i at each i, monotone maps e_{ji} : X_j → X_i
  for j < i preserving bounds and composing transitively.
* Operations J_{ji} : X_j^ℕ → X_i for j < i. Require J_{ji}(s)
  to be the least upper bound of the e_{ji}(sₙ).
* For j < i < k require e_{ik} J_{ji} = J_{jk}.

Use a relation sort over pairs with subsingleton fibres and
reflexivity, transitivity and antisymmetry rules. Upper bounds use
a coordinate parameter and leastness uses a tuple of inequality
proofs. The index, pairs and triples of indices are fixed objects.
Only finitely many rules and the fixed tuple arity ℕ are needed.

Suppose there were an initial model in B. Its restriction to any
segment through a countable α would be initial there. Any test model
on the segment extends by singleton posets above it, and maps to
the extension correspond exactly to maps on the segment. This
extension exists in B using the complemented segment and a binary
sum, with unique operations at higher targets.

On that segment the actual ambient stages D_i with implication order
form an initial model in B. Their total object is in B by countable
coproducts. Here is a direct verification. Given a model Y define
h_i : D_i → Y_i by induction so that for all k ≥ i in the segment
and z in Y_k,

    e_{ik}(h_i(p)) ≤ z    ⇔    (p ⇒ z = ⊤_k),                 (2)

using the identity when k = i. At constants use the bounds. At
an earlier value use its image by e. At a join from j < i apply
J_{ji} to the h_j-images of the inputs. Formula (2) follows at
every later k by preservation, the least upper bound property and
existential elimination. Every p locally has such a head. Antisymmetry
at k = i gives uniqueness among candidates satisfying (2), so
the choices descend. It also gives monotonicity by implication and
forces preservation of the given operations. A homomorphism must
agree on all these heads. This proves the initiality assertion.

The hypothetical total carrier X has C_X(1,a) for some countable a.
Its fibre at a must therefore have that same property, since it is a
subobject. By the segment calculation this fibre is isomorphic to
D_a. But t > 0 on (−1,1) of rank a is a section of D_a with different
values at −1/2 and 1/2. This contradicts C_X(1,a).

Thus even though every separate countable segment exists, the
indexed initial algebra over I cannot be assembled in B. The
quantifier over signatures in the original problem rules out this
model. Any use of this example as a countermodel to that full
question would overlook exactly that quantifier.

## 7. Size checks and lifting in the example

B has a small separating family. In fact it contains every sheafified
probe. First, maps from a probe to the product of its separate
coordinate probes are jointly monic even after passing to sheaves.
A section of a sheafified probe is locally represented by a site
arrow. Two such representatives with the same coordinate sections
agree on all points, since at the singleton sheafification changes
nothing. They are equal as site arrows, which are actual functions.
This proves the claim by descent without supposing that sheafification
commutes with countable products.

For a single coordinate use induction on the label. At zero use the
split into rational values. At a successor the probe adjoining all
the approximants embeds in the product of their coordinate probes
alone. On points the approximants determine the original coordinate
uniquely, so the preceding proof still applies. This product is in B
by induction, and the original coordinate probe is an epi image.
At a countable limit use the cover by earlier labels, again an epi
from a countable sum. Thus the small family of probes generating E
also separates arrows in B.

On the other hand B does not even have the external coproduct of
the D_a for all positive countable a. Each injection would have
a retraction by using bottom on all the other summands. The
coproduct's single estimate C(1,a) would therefore be inherited by
D_a itself, the same contradiction as in §6. There is no conflict
with the presence of every discrete constant object. Coproducts
of copies of the terminal object alone do not assemble these
varying objects.

Finally the quotient of Cauchy names at each countable stage is
effective in B, yet its countable power fails to be a cover, even
with the weakened diagonal conclusion in §6 of the companion on
ranks. All objects and quantifiers in each such assertion are
inherited from E. So this example combines actual failure of
lifting, effectiveness of equivalence relations and collapse of
the **initial** reals. Proving noncollapse under the full hypothesis
requires using something which B lacks.
