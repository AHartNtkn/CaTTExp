# A lifting criterion for truth algebras

Use a locally cartesian closed pretopos with the initial algebras in
the question. Work internally, also over parameters. The criterion
below is equivalent to the requested existence for **each** vocabulary
and list of identities, including identities with nested quantifiers
of different polarities. It is a condition on ordinary trees and one
quotient. It gives a possible substitute hypothesis in Question 2.
It does not prove that the condition follows from the axioms.

## 1. The criterion

Allow a family of leaves K with a given predicate P ↪ K. Form the
ordinary W-type W on these leaves and the logical symbols. There are no
equations in W. Its predicate T is given by P at the leaves and the
ordinary logical clauses at the nodes. This computation needs only
indexed induction into objects. Introduce subsingleton proof sorts over
the trees with the logical introduction rules. The least closed family
equals the image of its one-step rules, since that image is itself
closed by monotonicity. Inversion at the unique head gives the clauses.
For ∀ over a child family this uses a tuple in the **subsingleton**
proof fibres.

Use the following condition. There exist K, P and an equivalence
relation R on W with these properties.

1. R is a congruence of the tree constructors and contains every
   listed equation instantiated on W. For a variable tuple this
   means an actual tuple of trees.
2. R is contained in logical equivalence of T.
3. For q : W → W/R, the map on tuples induced by q is a regular
   epimorphism for each operation domain and each equation-variable
   context. Use the corresponding map over the parameter object for
   a varying arity. For instance for B → I the map is

       Σ_{i:I} W^{Bᵢ} → Σ_{i:I} (W/R)^{Bᵢ}

   over I. The test involves the domains of variables, **not** all
   covers of Bᵢ.

The quantification over K, P and R is external, as is existence of
the truth algebra. One may prescribe K as additional named predicates
that the resulting algebra must contain by allowing extra leaves as
well and requiring the prescribed family among the leaves.

**Theorem.** A truth algebra exists iff the condition holds. One can
equivalently require that q have a section. The equivalence here is
between **existence statements** with possibly different K and R.
It does not split a given q.

**From the condition.** Put V = W/R. The composite of a tree
constructor with q is constant on the kernel pair of the map on its
inputs, by congruence. Hence it descends by 3. The predicate T descends
by 2 and effectiveness. Its operation laws can be checked after
pullback along the same covers, since substitution commutes with
the internal logical operations. The interpretation of each term
on a lifted assignment is the class of its tree interpretation by
induction on the term. Now use 1 and the cover of the equation
environment. No lifting of an infinite tuple follows merely from
q being epi.

**To the condition.** Given any truth algebra (V,U), use K = V and
P = U. Evaluation W → V exists by ordinary recursion. Its leaf map
is a section. Take R to be its kernel pair. Evaluation respects the
laws and pulls U back to T by induction on trees. Effectiveness
identifies W/R with V, and the section lifts all tuples at once.

This locates the strength of the test. The extra leaves are essential
to the proof of necessity. Taking only the two logical constants as
leaves would ask to lift into raw syntax even in a model where the
algebra already exists.

## 2. Extensionality and the distinction between the tests

For fixed K and P write E for equivalence of T. This is the largest
possible relation in 2. It automatically satisfies 1 by logical
compatibility. The **extensional** version of the theorem is precisely
the condition with R = E. Indeed the kernel of the evaluation in the
converse proof is E when U is extensional. In the forward proof E
makes the descended predicate extensional by effectiveness. For this
version, testing just operation tuples suffices since equality of
the resulting laws follows directly by logical equivalence.

There is another formulation of this extensional test using covers.
For each quantifier arity allow a family of surjections Cₖ → Bᵢ over
its parameters. Use trees with the corresponding Cₖ as branching
objects for that symbol, retaining the leaves K and their predicate.
On these trees use existential or universal quantification over Cₖ.
Form the truth quotient q. Ask just that for each Bᵢ-tuple s of
classes, the particular cover

    {(b,w) | q(w) = s(b)} → Bᵢ

be refined, merely, by one of the Cₖ. Then the lifted children give
a node. Its class is independent of the refinement since a surjection
preserves and reflects both quantifiers under reindexing. These local
classes define the operation by unique existence. Conversely an
extensional algebra supplies this test by using identity covers and
the leaf section. Thus the test is exact even though it only asks
about covers arising from its own truth quotient. A set of covers
refining *all* covers suffices without specifying any leaves. A
subobject classifier suffices by the converse with identity covers.

The same argument gives an exact interpretation of the boundedness
condition (B) in the companion on stages. For countable disjunctions,
allow an arbitrary seed P ↪ K. Then existence of **some** such seed
for which the ℕ-stage hierarchy satisfies (B) is equivalent to (∗).
The forward implication is the calculation there. For the reverse,
take K = Σ and P(x) iff x = ⊤. In X∞ every element has truth
represented by a name. More explicitly, induct on the stages and
then eliminate the cover by heads. Constants and names are immediate,
and embeddings preserve truth. For a join, the classes representing
the truth of the children in Σ are **unique** by the order test
x ≤ y iff (P(x) ⇒ P(y)), proved by induction on x. Their tuple
therefore exists, and its join represents the required truth by (∗).
Extensionality of X∞ gives equality to the corresponding name. Thus
even stage zero covers X∞. This converse also explains why fixing the
empty seed in advance would be a stronger demand on the proof.

## 3. A single test for noncollapse, with no truth computation

Specialize to the presentation of bounded posets with countable joins.
Include the binary join and its semilattice laws, the bounds, the
upper bound inequalities, J(const z) ≤ z and monotonicity expressed
as J(s) ≤ J(n ↦ sₙ ∨ tₙ). These imply the least upper bound condition
by taking t constant at any upper bound. All variable contexts are
finite tuples or finite products of sequence objects.

Drop P and condition 2 entirely. In its place require just

    ¬ R(⊥,⊤).

Now the criterion is equivalent to ⊥ ≠ ⊤ in the initial poset Σ.
Indeed it produces a bounded countable-join poset separating the two
constants, so use the initial homomorphism. In the other direction take
the kernel of tree evaluation with the elements of Σ as leaves. It
suffices to test q^ℕ, since all the other required covers follow by
finite products and pullback. In particular the obstacle to this proof
is to find a separating congruence with that **one** lifting property.

For the stronger condition (∗), use 2 as written, for the logical
join clauses. The descended truth pulls back along the initial map
to a predicate on Σ which implies equality to top by induction and
is implied by it by substitution. Conversely (∗) gives the required
algebra on Σ by the upper bound inequalities. Thus the two tests
differ in what is required of the congruence, even though the lifting
part has exactly the same form.

## 4. A check on passage to sets in the homotopy question

Suppose a truth object V has operations on points, the prescribed
paths of operations and a proposition-valued predicate. In a setting
with effective set truncation write q : V → π₀V. The following are
sufficient for descending it to a set truth algebra.

* On each operation arity the comparison
  π₀(V^{Bᵢ}) → (π₀V)^{Bᵢ} is an equivalence.
* For each equation environment the corresponding comparison is
  surjective.

Use the first condition to transport the truncated operations, and
the second to verify the equations on lifted tuples. The predicate
descends since paths preserve its truth and equivalence of propositions
is a proposition. More explicitly, take the image of its total space
in π₀V. Pulling it back along q recovers the predicate since equality
of components gives a mere path. Operation laws descend by surjectivity
and substitution, as in §1.

Surjectivity in the first condition asks to lift tuples of components.
Injectivity asks that two tuples connected by a mere path at **each**
position have merely a path **of tuples**. For finite tuples both hold
by finite elimination of truncations. For infinite tuples these are
separate obligations. The calculation also applies to the core of a
category object when the operations restrict to it and the comparisons
are equivalences. This is a conditional transfer and does not establish
that higher initial algebras supply the comparisons.
