# How the missing indexed initial algebra forces noncollapse

Here is a positive consequence of the failure in the example with
effective quotients and singleton initial reals. The argument needs
neither all small coproducts nor an ambient topos. It uses an **external**
size bound on observations at a separating family of probes. In
particular, the availability of the particular indexed initial algebra
in the proof is essential.

Work externally in classical set theory with choice. Let E be a locally
small, locally cartesian closed pretopos with a natural numbers object
and the initial algebras of the question. Suppose it has a small
generating family (G_s), meaning that precomposition with maps from
these objects distinguishes parallel arrows. Form the external set

    P = ∐_s Sub(G_s).

It is enough to have one well-founded transitive object of levels
whose global elements contain a strictly increasing chain of external
ordinal length of cardinality greater than |P|. Then **(∗) and (∗∗)
hold**. In particular it suffices to have the copower of 1 by an
external set of cardinality max(ℵ₀, |P|). No coproduct of the G_s
is required. The copower is required to have its universal property,
not just to contain that many distinct points.

## 1. The external bound

For any object H, a subobject is determined by the maps from the
generators which factor through it. To see this, a mono that is epi
in a pretopos is invertible. For a mono U ↪ V, divide two copies
of V by the relation identifying the corresponding points over U.
It is an equivalence relation, and by effectiveness the two maps
from V into the quotient have equalizer U. If the mono is epi the
maps are equal. Now if every generator map to H factors through a
mono, the mono is epi by generation, hence invertible. Apply this
also to pullbacks of a subobject to another subobject. This proves
the claim and bounds subobjects by subsets of a set of arrows.
In particular P is small, using ordinary external collection of
representatives.

For a separated object X with truth T, put

    O(X) = {(s,U) in P | some f : G_s → X has f* T = U}.

Here separation says equal truth implies equal values. A map
X → Y preserving and reflecting truth gives O(X) ⊆ O(Y). It is
monic, and if the two sets of observations agree it is invertible.
Indeed any generator map to Y has a matching map to X. By separation
of Y their images agree, so the preceding mono test applies.

## 2. Internal stages, without selecting representatives

Recall the indexed construction for a transitive strict well-founded
relation j ≺ i. Well-foundedness is induction for subobjects with
parameters. Take a bounded poset X_i at each level, coherent monotone
maps e_{ji} preserving bounds, and maps J_{ji} from X_j^ℕ to X_i
giving least upper bounds of the images. Require e_{ik} J_{ji} =
J_{jk} for j ≺ i ≺ k. Use the initial model. This is a finite indexed
signature. An order relation is a sort over pairs with subsingleton
fibres. Leastness takes a tuple of inequality proofs indexed by ℕ.

For clarity, here is the argument that the stages are separated for
T_i(x) = (x = ⊤_i), that bottom is false, that the e preserve and
reflect truth, and that T_i(J_{ji}s) ⇔ ∃n T_j(sₙ).

* The heads cover each level. Take the image of the constants, earlier
  values and earlier join heads. It is a submodel by restriction,
  hence all by initiality.
* Restriction to a downward closed set of indices is initial there.
  Extend a test model by taking at index i the product over proofs
  of membership of i in the lower set of the given fibre. Operations
  and order are pointwise, since membership at i gives membership
  at each predecessor. This is right adjoint to restriction.
  The construction works under parameters by stability of initiality.
* Induct on i. On the indices strictly below i retain the initial
  model. At i replace the carrier by the effective quotient of the
  heads by equivalence of the predicates false, true, T_j(x) and
  ∃n T_j(sₙ), respectively. Order by implication. The earlier
  induction results make this a test model on the lower set through
  i. Its initial comparison is the identity below i, by the preceding
  restriction argument. At i equality to top therefore implies the
  indicated predicate on every head. Conversely each predicate gives
  equality to top by preservation of top and the upper bound rule.
* For order reflection prove, also for a later target k,

      (T_i(x) ⇒ T_k(y)) ⇒ e_{ik}(x) ≤ y,

  with e_{ii} the identity. Induct on i with all such k and y.
  Eliminate the cover by heads into this proposition. For a join
  the hypothesis gives the corresponding implication for each child,
  so induction and leastness suffice. Earlier values use composition,
  and constants use the bounds. Taking k = i gives separation.

This uses no power object. In particular no internal variable ranges
over the external set P.

## 3. Stabilization and the two conclusions

Along the hypothesized external chain the sets O(X_i) increase.
If every successive comparison were strict we could choose one
new member of P at each successor. These members are distinct,
contradicting the cardinal bound. Thus some e_{ij} for consecutive
members of the chain is invertible. They need not be consecutive
in the internal order. Transport J_{ij} back along that isomorphism.
This gives countable joins computing existential truth in X_i,
with distinct bounds.

The initial comparison Σ → X_i pulls truth back to equality to
top, by induction on Σ and the upper bound rule. This gives (∗),
including bottom different from top. To see the real conclusion
directly, take rounded lower cuts coded by maps ℚ → X_i. Use mutual
translation bounds B_d on truth predicates at rational arguments
and closeness at ε given by some bound d < ε. Bounds compose by
addition, and bounds at all positive margins imply equality by
rounding and separation. Rational cuts are coded by the two constants.
For a Cauchy approximation x the cut at q is the countable join
over positive rational δ of x_δ(q+δ). It is rounded, and has B_δ
with x_δ by the approximation inequalities. This gives a complete
premetric space distinguishing the rational constants 0 and 1, hence
(∗∗) by initiality of R.

## 4. Obtaining a long enough chain from one arity

Let B be a copower of 1 by a set S of infinite cardinality κ ≥ |P|.
Take the ordinary W-type with a leaf and a B-branching node. Order
trees by strict finite descent through children. This is a transitive
well-founded relation with parameters. In detail, apply tree induction
to the assertion that a progressive property holds at the tree and
all its descendants. The property holds on descendants by the child
hypotheses and on the tree by progressiveness. Irreflexivity follows
by the same induction on the well-founded relation.

For every external ordinal α < κ⁺ choose a global tree t_α.
Take the leaf at zero. At nonzero α, enumerate all earlier ordinals
by a surjection S → α and use the corresponding earlier trees as
the children of one node. The copower property gives exactly the
arrow B → W needed here. This constructs an external chain of the
required length. No object of κ⁺ many chosen trees and no lifting
of an arbitrary internal sequence of stage indices are asserted.

If arbitrary copowers of 1 exist this proves the result immediately.
In the example with singleton reals in *Effective quotients, W-types
and the two particular initial algebras do not suffice*, every such
copower exists and the probes form a small generating family.
Consequently any attempt to retain these properties and also supply
all indexed initial algebras must lose the collapse. In fact that
example already fails for a particular smaller indexing signature.

This is a conditional theorem. An essentially small syntactic category
need not have the required copower relative to its own external set
of observations. The argument does not manufacture such an arity
from the stated initiality assumptions.
