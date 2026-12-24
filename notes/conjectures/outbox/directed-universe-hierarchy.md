# A hierarchy by declaration order

S139. The [image scheme](directed-universe-mere-closure.md#one-change-to-the-closure-rule) can dispense with level arithmetic and every special case for a lower family in the slot checker. There remains a mathematical assumption about size. A fresh generating family must be allowed to contain previously specified objects. Merely declaring a second family in a longer context does not imply this.

## 1. One closed argument

Use the raw version of the scheme, with either convention on temporary representatives. For π : F → K write

    M_π(A) = Inv(Im₁ R_F(A → 1) → 1).

Use the [ordinary representation cone](directed-universe-closure.md#the-proposed-sheet). Thus M is a list of old entries expressing mere membership. The following declaration has one input.

    In the preceding closed telescope give A : ⋆.
    Append fresh K : ⋆, grpd₁(K), F : ⋆, π : F → K, M_π(A).

Take A = 1 to start. At a closure declaration supply the name of any previously generated family. Require the usual membership evidence at **every** external object slot. Keep the diagram, the two generic derivations and the relative image conclusion unchanged. Check the telescope from left to right. A later diagram for an older family can mention newer constants, subject to exactly these same checks. There is no comparison of names, apart from looking up the declaration and ordinary raw equality. No new type of levels or substitution on levels is involved.

The entry M_π(A) belongs to the fresh declaration. It cannot be proved from the empty declaration of a family and same-family closure by citing A as a fixed input. For instance the smaller of two full model universes need not contain the label groupoid of the larger one. The order in which independent constants are listed imposes no such bound.

## 2. Recovering a tower

**Closure on closed expressions.** Given M_π on the external objects of a closed first or last expression T, the identity case over 1 supplies M_π(T). Present the constant fibre by T using the unitor, and the fibres of the identity by the point. This works for a selected carrier of a simultaneous signature. In particular 1 and the discrete pair are available without inputs.

Finite lists A₁,…,A_n can therefore be packed into the one argument by coproduct. From the separate memberships we get membership of the coproduct. Conversely use its map to the finite discrete set of summand labels. Each A_j is equivalent to the pullback at j by [disjoint stable coproducts](../../../spec/kernel-summary.md). Present this pullback using the sum, the finite set and 1 as external inputs. The labelling map is an operation between those fixed objects. This argument requires no elements of the summands. For an empty list use 1.

Take the next argument to be K ⊔ F of the preceding generation. Both objects become small at the next generation. The completed family and the directed classifier are small there by successive closed expressions. To see transitivity without mentioning numerical levels, suppose π′ contains K and F. Over K present the generic fibre of π by the pullback of F → K at the generic point. All its object inputs are π′-small. Apply identity closure for π′. Thus π has π′-small fibres **over K**. If a family is π-small, pull back this result along the projection from its representation groupoid to K and descend along the representation cover. This gives π′-membership over the original parameter groupoid. In particular a third generation containing both objects of the second also contains both objects of the first.

Apply the [classification theorem](../../directed-classifier.md) to the completed universal family of π, now known to be π′-small. The resulting inclusion of ordinary classifiers is fully faithful by the two hom comparisons with Fun. The space of comparisons between any two composites classifying this same family, with their decoding data, is contractible. This gives the compatibility of longer inclusions. For the Gray coefficient use [restriction of operators](directed-universe-currying.md#3-operators-on-the-given-colours) in a common upper family. There is no conversion identifying a code with its image.

## 3. Comparing the two declaration schemes

For the linear tower the two schemes translate finite derivations in both directions.

* From indices to declarations, list the generators in increasing order, supplying the preceding pair as above. Include missing predecessors if necessary. Generator types in the indexed rule have no dependency on the intervening closure proofs. Retain the order of those proofs. Replace every exceptional slot by the derived ordinary witness, using transitivity for skipped predecessors.
* From declarations to indices, count fresh generations externally. At the next index all earlier generating objects are admissible coefficients. To supply M_π(A), expand the closed argument and use induction on its object formation. A generating object is covered by the lower coefficient convention, using identity closure to turn the exception into a witness. At a first or last carrier recursively supply witnesses for its fixed object slots, descending through nested signatures at open slots. The fixed slots do not mention any enclosing carrier, so these recursive calls are on earlier closed expressions. The signature itself then supplies the presentation over 1. Terms in cell boundaries need no recursive size estimate. Proof blocks introduce no object constants. This exhausts [the object grammar](../../../spec/kernel-summary.md#1-syntax-and-judgments-ch-1) with these declarations and expanded definitions.

These are translations with the new proof heads interpreted by terms, using ordinary substitution in all later types. They preserve the presence or absence of temporary representatives in the original checks. In particular the relative size and gluing proof for the indexed version applies by translation. For readout back in the original presentation, use the direct argument below, since the reverse translation of an arbitrary seed need not preserve its name.

A telescope may also use independent families and later bound both by one argument. A linear tower supplies an interpretation of such declarations. In the original telescope no inclusion between the two independent families follows. To exhibit a common bound choose the sum of their four generating objects. In particular interpreting a separate branch in a larger model universe does not prove any extra comparison in the original syntax.

## 4. Direct check for a given presentation

In the full model choose a fresh inaccessible bound large enough for the argument. Equivalently for finite proofs use the increasing bounds of §3. For the [raw gluing proof](directed-universe-raw.md#1-adjoin-witnesses-on-the-syntactic-side-only) treat M_π(A) as one more representation cover over 1 when forming the enlarged syntax. Include it also in the possible temporary lists if using the local version. Its argument has already been interpreted. The semantic part of A is small at the new bound by the closed-expression induction above with the relative size lemma in place of each use of closure. Earlier semantic generation blocks fit since the bounds increase, and the syntactic point objects are bounded simultaneously as in [the gluing inputs](directed-universe-gluing.md#inputs-and-scope). The calculation of the semantic representation fibre now uses X = A_c. There is a syntactic representative in the enlarged syntax by the added parameter for this cover. The image map in the comma is therefore invertible exactly as for ordinary closure. This lifts the particular seed proof, keeping its original syntactic projection. It requires no choice of a raw code in the starting syntax.

The usual readout still needs descent for the chosen version of the image scheme. This change of hierarchy neither solves nor worsens the dependent choice problem. The argument concerns the inductive model and finite proofs. It supplies no internal sequence of all universes, no resizing, and no bound on arbitrary new opaque object constants. Such constants would require their own size and gluing inputs.

## Rocq status

The [literal program judgment](../../../rocq/Core/UniverseProgramSpecification.v)
characterizes admission of finite programs. It includes the closed
one-seed generation and its ordered declaration fields. The checker
exercises a later generation seeded by an earlier label object. The
transitivity argument in §2 uses the proved
[change of base of relative images](../../../rocq/Core/RelativeImageOverGroupoid.v)
and [descent of declared membership](../../../rocq/Core/UniverseDeclaredCoverDescent.v)
when given the covering comparison triangle. Comparison of the
representation families and the construction of that triangle remain
open. [Presentation weakening](../../../rocq/Core/UniversePresentationExtension.v)
retains old witnesses when literal declarations are appended.
