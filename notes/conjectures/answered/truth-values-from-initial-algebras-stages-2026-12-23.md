# A small hierarchy of extensional truth values

Assume 1–3 of the question. In particular all arguments below are in
a locally cartesian closed pretopos. A relation, a family of posets and
a family of operations mean **objects and maps**. Neither a collection
of all small objects nor a collection of all propositions is used.

Here is a way to take **successive quotients**, allowing a sequence of
classes at one stage to be used directly at the next. It gives exact
truth calculations for arbitrary well-founded iterations, including
transfinite ones if such an index is given. There is a precise remaining
boundedness issue in using the construction for an ungraded join.

## 1. The construction

Let I have a transitive, irreflexive relation ≺ supporting well-founded
induction on subobjects, also with parameters. For example take ℕ
with its usual strict order. Optionally fix a mono P ↪ K of predicates
to be named at all stages. One may take K empty.

There is a single family of bounded posets Xᵢ with truth

    Tᵢ(x) := (x = 1ᵢ)

having all the following properties.

* 0ᵢ is false, 1ᵢ is true and a name cᵢ(k) is true iff P(k).
* For j ≺ i there is an order embedding eⱼᵢ : Xⱼ → Xᵢ preserving
  and reflecting truth, and a map Jⱼᵢ : Xⱼ^ℕ → Xᵢ with
  Tᵢ(Jⱼᵢ s) iff ∃n Tⱼ(sₙ). The embeddings compose and preserve
  names, constants and earlier joins.
* x ≤ y iff Tᵢ(x) ⇒ Tᵢ(y). Every element is merely a constant,
  a name, an image from an earlier stage or a join from an earlier
  stage.

Thus the codes at each stage are already extensional. For instance,
starting without names, X₀ has just the two constants. X₁ represents
semidecidable propositions. X₂ admits joins of sequences of elements
of X₁ without choosing any binary sequences witnessing them.

### The signature

Use hypothesis 3 once for the following indexed presentation.

1. Take the bounded posets, names and operations just displayed.
   Impose monotonicity of the e's and their stated preservation
   equations, including eₖᵢ Jⱼₖ = Jⱼᵢ when j ≺ k ≺ i.
2. Require Jⱼᵢ s to be the least upper bound of the eⱼᵢ(sₙ).
3. Impose P(k) ⇒ cᵢ(k) = 1ᵢ and for every y in Xᵢ impose

       (P(k) ⇒ y = 1ᵢ)  ⇒  cᵢ(k) ≤ y.

Order is a subsingleton sort over pairs. The poset axioms are proof
constructors and equations. The least upper bound rule takes a tuple
of upper bound proofs indexed by ℕ. In rule 3 the premise is a product
of equalizers over the **fixed** fibre P(k). No product over a sort
under construction occurs. All chains of two or three indices are fixed
parameter objects. In particular this is a finite presentation. Take
its initial model. Do not impose reflection of truth or extensionality.

### Two details about initiality

The elements listed in the last bullet cover the carriers. Take the
images of the sums of the indicated domains and restrict the orders.
Every operation on the restricted carriers lands in the indicated image
by its own summand. The order rules still hold and the inclusion splits
by initiality.

Also the restriction to a lower set of indices is initial for the
restricted signature. A model on the lower set extends by dependent
product along its inclusion. At i the carrier consists of sections
over proofs that i belongs to the lower set, ordered pointwise.
Operations at i are defined on such a proof, restricting inputs to
earlier indices using downward closure. This includes the least upper
bound rule, by evaluation of each upper bound inequality there. The
restriction of the extension is the given model. A map into the extension
is exactly a map of the restricted models, by currying. This proves the
claim without deciding lower-set membership.

Both arguments work in a parameter context. More explicitly, the pullback
of this initial model to a parameter object S is initial there. The
right adjoint on models takes sections over S pointwise. For operations
with fixed tuple arity the tuple of sections evaluates to a tuple in
each fibre. All inequality premises and equations evaluate there as
well. Currying gives the adjunction on homomorphisms. This explains why
initiality can be used inside the following induction.

## 2. Proving the computations

Induct on i. Use the initiality on indices k ≺ i or k = i. On the strict
predecessors retain the very same model. At i only, take the effective
quotient of

    1 + 1 + K + Σ_{j ≺ i} Xⱼ + Σ_{j ≺ i} Xⱼ^ℕ

by equivalence of the following predicates on the summands, respectively,

    false, true, P(k), Tⱼ(x), ∃n Tⱼ(sₙ).

These are subobjects of a fixed sum. The quotient carries the descended
predicate, and is ordered by implication of that predicate. Equality
is equivalence of the predicates by effectiveness. This constructs an
ordinary object in the slice of the current parameter. The two cases
of the lower set are disjoint by irreflexivity.

Use the summand maps at i. The embeddings into this target are monotone
since truth in a bounded poset is upward closed. Their preservation
equations follow from the computations on the strict predecessors by
induction. The join inequalities hold by existential introduction and
elimination. Rule 3 holds by the implication order. This is therefore
a model on the lower set. The unique map to it from the initial
restriction is the identity on strict predecessors, by initiality there.

It follows that equality to top at i implies the indicated predicate
on **each** summand. The reverse implications follow inside the initial
model from rule 3, preservation of top and the upper bound inequalities.
In particular there is no need to deduce an existential from an inequality
in an arbitrary poset.

It remains to prove order reflection by truth. Here is a strengthened
induction, necessary because the upper bound y can be in a later stage.
For x in Xᵢ, any l equal to or above i (i ≺ l) and y in Xₗ prove

    (Tᵢ(x) ⇒ y = 1ₗ)  ⇒  eᵢₗ(x) ≤ y,

where the equal-index map is the identity. Induct on i and eliminate
the cover of its elements into this proposition. The constants are
immediate and the name case is rule 3 at l. For eⱼᵢ(z) use preservation
of top and the induction hypothesis at j with the same target l.
For Jⱼᵢ(s) apply that hypothesis to each sₙ, since Tⱼ(sₙ) implies
Tᵢ(Jⱼᵢ(s)), then use the least upper bound rule at l. Taking l = i
proves the asserted order test. Together with truth reflection it proves
that the e's are order embeddings.

## 3. Where a bound would suffice

One can add an extra greatest index ∞ to I. Take the image U in X∞
of the family of all Xᵢ for ordinary indices i. Assume I inhabited.
Write Uᵢ for the image of Xᵢ in U. Each Xᵢ → Uᵢ is an isomorphism.
The issue is whether this **single map** is a cover.

    Σ_{i : I} Uᵢ^ℕ  →  U^ℕ.                                      (B)

If it is a regular epi, U represents countable existential quantification.
Indeed on the summand for i take the unique lift to Xᵢ^ℕ and use
Jᵢ∞. For this argument assume every i has a strict upper stage in I,
so the result lands in U by preservation. The local answers agree by
extensionality in X∞ and the truth calculation. Descent gives the map.
Its restriction to a sequence never calls for a choice of representatives
in the sum of *different* stages.

Order U by implication. This gives a bounded poset with countable joins,
so the homomorphism from the initial such poset Σ pulls truth back
to Σ. Induction gives that this predicate implies equality to top
(use the upper bound inequality in the join case), and the converse
is substitution. This proves (∗) under (B). The upper-cut construction
then proves (∗∗). Equivalently, for cuts V : ℚ → U use roundedness
V(q) = ⋁_{r < q} V(r), closeness by mutual translation inequalities
with a common shift strictly less than the tolerance, and limit
V(q) = ⋁_{δ > 0} Vδ(q−δ).

A sufficient condition for (B) is that every jointly covering increasing
I-family of subobjects of ℕ has a member equal to ℕ, internally with
parameters. Apply it to the inverse images of Uᵢ under a sequence.
For the ordinary natural number stages one cannot invoke this argument
merely from directedness. Even the increasing family of finite initial
segments covers ℕ without a single member doing so. The example only concerns the sufficient
condition. It leaves (B) for the specific Uᵢ undecided.

## 4. Reflection versus equality at the first two stages

The two examples about joins have particularly short tests. Allow
an arbitrary seed P ↪ K and use just 0 ≺ 1. Denote the order
embedding e₀₁ by e.

1. **⊥ ≠ ⊤ in Σ iff for some seed e has a left adjoint.**
2. **(∗) iff for some seed e is an isomorphism.**

A left adjoint r gives an actual countable join on X₀ by
s ↦ r(J₀₁ s). Indeed for every a in X₀,

    r(J₀₁ s) ≤ a  ⇔  J₀₁ s ≤ e(a)  ⇔  ∀n, sₙ ≤ a.

The bounds of X₀ are distinct. Apply the initial homomorphism
Σ → X₀. If e is an isomorphism its inverse also reflects and preserves
truth, giving (∗) by the induction in §3.

Conversely, given distinct bounds take K = Σ and P(x) iff x = ⊤.
Here x ≤ y iff P(x) ⇒ P(y). For the nontrivial direction induct on x
with y universally quantified. The join step uses P(xₙ) ⇒ P(⋁ x)
to bound every xₙ by y. The map c₀ : Σ → X₀ is therefore an order
embedding, and its image contains both constants, since P(⊥) is
false. It is onto by the description of the heads. Consequently
X₀ has countable joins.

For z in X₁ take the least a in X₀ with z ≤ e(a). Such a least a
is unique, so existence can be proved by eliminating the cover by
heads. For an element of the image of e use its preimage. This
includes constants and names. For z = J₀₁ s use the join of s in
X₀, by the same displayed equivalences. Unique existence gives
the left adjoint. Under (∗), the join in X₀ computes the existential
predicate, so e takes it to J₀₁ s by extensionality in X₁. Hence
e is onto as well. This proves both tests.

Thus in a slice where the bounds of Σ agree, **no transition**
eⱼᵢ in any such hierarchy has a left adjoint, even locally over
a noninitial parameter object. The forward argument for a left
adjoint used only Jⱼᵢ and the distinct bounds of Xⱼ. Initiality
of the join poset is stable in parameter contexts by the pointwise
section argument of §1. The consequence is stronger than failure of
stabilization at the union of the stages. Even rounding each new
element up to a least old upper bound would suffice to rule out
collapse.

## 5. A nested fragment without any bound

There is an unconditional application. Suppose the sorts carry fixed
levels in I, and each operation uses only arguments at strictly lower
levels. Equations may be nested to arbitrary finite depths. For a clause
with several disjunctions also allow fixed intermediate levels, strictly
increasing at each disjunction and ending at or below the output level.
All the inputs of each disjunction must be promotable into one fixed
strictly earlier level. Use truth, falsity, the named predicates and
countable disjunction in such clauses. Binary disjunction is included
by repetition.

Decorate each sort at level i by Xᵢ. Promote along e as needed and
interpret each disjunction by the indicated J. The truth calculations
and logical compatibility give equality of decorations by extensionality
at the output, including for nested equations. For polynomial input
tuples the projection of the resulting decorated algebra is a
homomorphism. Its initial section supplies the required predicates.
No uniform bound on the whole hierarchy enters. This argument also
works for equations at a single level when only **the disjunctions**
require a strict increase and all other uses of codes at that level
are identities or named constants.

The strictly increasing level condition cannot be assigned to the
single recursive countable join of Σ. Neither the existence of the
graded family nor the extra stage ∞ shows that (B) holds. In particular
taking the join into X∞ alone gives no return map to U.
