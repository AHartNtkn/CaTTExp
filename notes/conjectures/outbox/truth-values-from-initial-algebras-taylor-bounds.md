# A bound on partial constructions, and exactly what rat 0 ≠ rat 1 needs

There are two different size questions in the coalgebra approach.
One concerns all the elements of a **given** partial construction.
The other asks whether one family of predicates can describe the
observations from **every** generated partial construction. The
second question admits the following exact answers.

| Goal | What one family of predicates must represent |
|---|---|
| A separated truth algebra for a fixed vocabulary | Truth in every generated fragment, up to logical equivalence |
| (∗∗), meaning rat 0 ≠ rat 1 in the initial Cauchy reals R | Rational lower tests of every generated Cauchy fragment, even just up to double negation |

For countable disjunction with the two constants, the first goal is
(∗), meaning ⊥ ≠ ⊤ and ⋁ s = ⊤ ⇒ ∃n sₙ = ⊤ in the initial bounded
countable-join poset Σ. The second row makes no assumption about Σ.

The family in either row need have **no operations, no closure
property and no induction principle**. Its predicates need not
themselves arise in fragments. No object indexing the fragments, no
uniform choice of presentations and no assignment of ordinals to
their elements is required. The cost is the quantifier over all
fragments. The proof below is a reduction, not a derivation of the
bound or a proposal to add a rule.

## 1. Representing a predicate

Work in the locally cartesian closed pretopos with the initial
algebras and stable effective quotients of the question. A bound is a
single object K and a subobject P ↪ K. A predicate Q on an object A
is represented when

    ∀a:A  ∃k:K  (Q(a) ⇔ P(k)).

Use mere existence with parameters. For representation up to double
negation replace both sides of ⇔ by their double negations. The same
K,P must work for every fragment. The quantifier over fragments is
a scheme. One may include fragments in arbitrary slices with K,P
pulled back there. The necessity proofs below work in that form,
and sufficiency only needs the fragments constructed in the base.

Form D by dividing K by logical equivalence of P, or of ¬¬P in the
second case. The corresponding predicate descends to D. A represented
test has a **unique** class in D. Thus a family of tests gives a map
into D even though there may be no map to K. We use this distinction
twice, for the observations and for the values they determine.

## 2. The argument common to both rows

Present a value by observations on a fixed object J. An object of
values X comes with a subobject of X × J. Require that equal
observations imply equal values. Use J = 1 for truth, J = ℚ for
cuts. A map preserving all observations in both directions is unique
if it exists and is mono. Write X ⊆ Y for existence of such a map.

The following constructions will be explicit in each case.

* S(X) contains the old values and the results of one round of
  operations on X, identified by equality of observations.
* In any ambient object B of values form C ⊆ B by the **least**
  predicate closed under all operation results that are represented
  in B. More precisely, include b if an operation on a tuple in C
  has the observations of b. Include nullary results in the same
  way. A fragment is generated if this predicate is the whole object.

These are predicative constructions. For S use an effective quotient
of a sum of domains, with equivalence given by ∀j:J. For C take a
subsingleton proof sort over B with the displayed introduction rules.
The tests for matching observations, and the domains of legal
operations on B, are fixed subobjects **before** forming this sort.
The premises for a tuple are indexed by its given arity. Identity
operations may be included and do not affect generation.

Three facts explain why a bound suffices.

1. C is generated. A subset closed relative to C is closed relative
   to B, since any relevant result in B belongs to C by closure.
2. If C is generated, S(C) is generated. Pull a closed subset back
   along C → S(C). The pullback is closed, so it contains C. The
   remaining heads are then included, by elimination of a single
   quotient cover.
3. Suppose B represents all values of every generated fragment.
   In particular S(C) ⊆ B by 1 and 2. On C this inclusion agrees
   with the given one by uniqueness. Each new result thus belongs
   to B and hence to C by its very definition. So C is closed under
   **all** operations. It contains every generated fragment A.
   Indeed the elements of A represented in C are closed in A.
   Each input represented in C has a unique match there, giving the
   tuple of matches without choice.

The argument only needs the operations and their domain conditions
to depend on observations. At no point does an operation on a tuple
of classes require representatives of the whole tuple. Step 3 uses
the bound also on the **next** generated object. A bound on a
previously specified list of fragments need not do that.

## 3. Logical operations

Here the observations are truth. For each logical symbol use its
stated interpretation on the truth of the arguments, including
quantification along any of the fixed maps in the vocabulary.
Use the first quotient D in §1 as B. The first row follows at once
from §2. Equal truths give equal elements, so all valid identities,
including nested ones, hold. Conversely a separated algebra bounds
every generated fragment by the last induction in §2, using the
algebra itself for K,P. This argument needs no common choice of
indices, even for general arities.

For just the two constants and countable disjunction, order a
separated algebra by implication. The operation is a least upper
bound. Pulling truth back along the initial map out of Σ gives
equality to top by induction, since a true input forces the join
to be top. The reverse implication follows at top. Conversely (∗)
makes Σ such an algebra. Separation follows from

    x ≤ y   ⇔   (x = ⊤ ⇒ y = ⊤),

by induction on x, using the least upper bound law. For other
vocabularies the conclusion concerns **separated** algebras. Existence
of an algebra for a short list of equations alone is not used to
infer this bound.

## 4. Cauchy fragments and their one-step extension

Use rounded lower predicates L on ℚ, by which we mean

    L(q)  ⇔  ∃r > q  L(r).

This implies downward closure. We do not require arbitrary lower
predicates to form an object. On a given family define B_d(L,M),
for nonnegative rational d, by

    ∀q  (L(q) ⇒ M(q−d)) ∧ (M(q) ⇒ L(q−d)).

Bounds add under composition, increase with d, and B₀ is equality
of predicates. If B_{d+θ} holds for all positive θ then B_d holds,
by first rounding q upwards. Write L ∼_ε M if B_d holds for some
0 ≤ d < ε. This is a separated premetric on an extensional family.

A Cauchy fragment has such a family as its values. Its operations
for the generation test are the rational constants L_a(q) = (q < a)
and the following rule. Given an approximation x indexed by positive
rationals with x_δ ∼_{δ+η} x_η, its result has observations

    L(q)   ⇔   ∃δ > 0  L_{x_δ}(q+δ).                           (1)

This is rounded. Moreover B_δ(L,L_{x_δ}) holds. One direction uses
the δ summand. For the other, from L_{x_η}(q+η) use B_{η+δ} to
obtain L_{x_δ}(q−δ). This also proves uniqueness of any limit with
the required estimates, by composition with δ arbitrarily small.
The formula gives S(X) as in §2 by quotienting old values, rational
constants and approximation heads. Only the family of input tests
and quantification over rationals are used.

**A rational margin recovers the exact test.** Every value L of a
generated fragment satisfies, for all q < r,

    ¬¬L(r) ⇒ L(q).                                             (2)

For rational constants use decidability. At a head (1) take a
fixed δ with 2δ < r−q. The bound B_δ gives ¬¬L_{x_δ}(r−δ).
Apply the induction hypothesis at q+δ < r−δ and use (1).
This is induction on the generated subset. In particular

    L(q)  ⇔  ∃r > q  ¬¬L(r).                                  (3)

There is no general elimination of double negation in this proof.

## 5. Sufficiency for the Cauchy reals

Assume K,P represent the tests L_x(q) up to double negation for
every generated Cauchy fragment. Use the second quotient D of §1,
with descended predicate H. For d : ℚ → D put

    L_d(q)  ⇔  ∃r > q  H(d(r)).

This is rounded by density of ℚ. Take B to be D^ℚ modulo equality
of these L_d. Each generated fragment maps to B. Indeed at (x,r)
the class representing ¬¬L_x(r) is unique. These classes give d_x
and (3) proves that the resulting cut is exactly L_x.

Apply §2. The generated part of B now contains the rational cuts and
has limits for all its approximations, with the required estimates
by §4. The rational map is short and distinguishes 0 from 1 by the
test at 1/2. Initiality gives rat 0 ≠ rat 1 in R.

Even bounding **only the tests at zero** suffices when the bound
works for fragments in slices. For a parameter a translate every
cut of X to q ↦ L_x(q+a). This preserves all B_d, permutes the
rational constants and commutes with (1), hence preserves generation.
Apply the zero test to that family over a : ℚ. Equivalently one
can take the sum of all rational translates and identify equal cuts.
The result is generated by pulling a closed subset back to each copy.

## 6. Necessity for the Cauchy reals

Assume rat 0 ≠ rat 1. The argument needs only initiality for
separated complete premetric spaces with a short rational map. No
ring or order structure on R is used. Recall that a limit of an
approximation x satisfies x_δ ∼_{δ+θ} lim x for all δ,θ > 0.
Such a limit is unique by the triangle inequality and separation.
For a short map, the image of a limit satisfies the same estimates
for the image approximation, so it is its unique limit.

**Rational distances cannot shrink strictly.** In R closeness is
reflexive by induction. At a limit compare it to a sufficiently close
entry and back. Hence closeness is monotone by the triangle inequality.
Every x is merely within any given positive tolerance of a rational,
again by induction, first taking a sufficiently close entry at a limit.

For any positive rational c let R_c have the same carrier, with
closeness at δ given by the original closeness at cδ. It is complete.
For an approximation x in this new metric take the original limit
of η ↦ x_{η/c}. The estimates reindex exactly.

Suppose rat a ∼_ε rat b with ε < |a−b|. Write k = ε/|a−b| < 1.
For distinct rationals u,v the rational affine map sending a,b to
u,v has Lipschitz constant c = |u−v|/|a−b|. Composing it with rat
gives a short rational map into R_c, hence an extension from R by
initiality. Applying this extension to the assumed closeness gives

    rat u ∼_{k |u−v|} rat v.

Consequently rat itself is short into R_k, including at equal inputs
by reflexivity. Extend it to h : R → R_k. The identity on carriers
R_k → R is short by monotonicity. The composite is an endomorphism
fixing the rationals, hence the identity by initiality. Thus every
closeness at δ implies closeness at kδ. Iterating from δ = 2 gives
rat 0 = rat 1 by separation, a contradiction. Since rational comparison
is decidable we have proved

    rat a ∼_ε rat b  ⇒  |a−b| ≤ ε.

**Observations on R.** Define

    L_x(q)  ⇔  ∃a:ℚ, η:ℚ₊   x ∼_η rat a  and  q < a−η.

These are rounded. For x = rat b the last estimate shows that
this is precisely q < b, with the reverse implication by taking a = b
and η small. The triangle inequality gives

    x ∼_ε y  ⇒  B_ε(L_x,L_y).

Conversely B_d(L_x,L_y) implies x ∼_ε y for every ε > d.
Take η > 0 with d+4η < ε and locally approximate x,y within η by
a,b. Composition of bounds gives B_{d+2η}(L_a,L_b), so
|a−b| ≤ d+2η by rational arithmetic. Use the rational rule with
tolerance ε−2η and the two approximations to conclude. Both mere
witnesses are eliminated into a proposition. Taking d = 0 proves
that the observations separate R.

The family on R is closed under (1). An approximation of its cuts
is an approximation in R by the converse just proved. Its limit
has the required B_δ bounds by applying the forward implication
at δ+θ for all θ and then rounding. So its cut agrees with (1).

By §2 every generated Cauchy fragment maps into this closed family.
Take K = R × ℚ and P(x,q) = L_x(q). This represents every test
exactly, hence also up to double negation. This proves necessity.

## 7. A sufficient weakening of the logical bound

It is enough for (∗∗) to have a family representing, **up to double
negation**, the truths of all generated countable-disjunction fragments.
For a generated Cauchy fragment X take the tests on X × ℚ modulo
equal truth. This is a generated logical fragment. Indeed, for a
relatively closed subset of the tests, induct on x to put every
test of x in it. At a rational use the appropriate decidable constant.
At a limit (1) use the sequence of tests at q+δ along an enumeration
of the positive rationals. Their classes are given by the pairs
themselves. No representatives of previously quotiented values
are selected. Now apply §§4–5.

This last implication does not show that the weakened logical bound
is necessary. The exact equivalence for (∗∗) uses just the metric
fragments. In particular it requires no poset with arbitrary directed
joins and no general classification of stable propositions.
