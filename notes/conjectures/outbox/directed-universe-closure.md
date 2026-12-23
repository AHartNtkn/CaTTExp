# A closed family suffices

Revised recommendation for [S139](directed-universe.md). This replaces the declaration scheme in [the first answer](directed-universe-answer.md). The comparison of classifiers there, the [tests](directed-universe-tests.md) and the [lax and weighted constructions](directed-universe-extensions.md) still apply.

**Take a family over a groupoid. Close it under totals of families presented by the existing first and last structures. Apply the existing classifier construction.**

There is no second grammar of displayed signatures. The size test is made in the context of a point, where a signature is an ordinary signature. In particular the test does not ask for a translation of a term into a slice. The family to be coded is an input, so the rule never has to manufacture its transport from pointwise data.

## The proposed sheet

Work at one level first. Add a closed block

    K : ⋆,   grpd₁(K),   F : ⋆,   π : F → K.

Use the old [given-family construction](../../directed-classifier.md) on π. Write j : K → U and p : E → U for its inclusion and decoding. These are abbreviations for terms. In particular neither U nor a transport comparison is declared. A map to a groupoid can be used in the groupoid-base family construction. Equivalently include its lift data in the block, with the unique lift structure over equivalences.

In an ordinary context write Small(X) for the **list of entries**

    a : 1 → U,   e : X ≡ E_a.

Here 1 is the point. This abbreviation introduces no type or judgment. Use the completed U in this input. Even if each fibre of a family is represented in K, choosing representatives in K over a groupoid may require a section we do not have.

The other abbreviation, Present(X), means the following premises for a rule instance.

* Supply an existing object expression T and e : X ≡ T. Use exactly the covariant object grammar of [sheet §6](../../../spec/kernel-summary.md) at the outermost level, with no free carrier. Thus T may be an external object, or a selected carrier of a first or last signature. Inside a signature keep its ordinary nested expressions, bound sorts, polarity, bases and linearity tests.
* At each external **object** input of this expression supply Small of that input in the outer context. This includes the coefficients of a fixed extension and the base of a displayed sort. A bound carrier is not an external input. Read the input positions from the existing signature derivation, descending into nested first and last expressions in open places. At a fixed object stop. The sheet requires it to be independent of the surrounding sorts. Do not walk the syntax of the operations, cell ends or proofs looking for object names. Those terms already have their types. For T itself an external object this is simply a smallness witness, up to e.

The only closure scheme has the following premises and conclusion. The data above the line are given using earlier declarations. P, B, A, b and q are closed. Subscripts denote ordinary pullback fibres.

    P : ⋆,   grpd₁(P),   b : B → P,   q : A → B,   Fib(q)
    x : 1 → P   ⊢   Present(B_x)
    y : 1 → B   ⊢   Present(A_y)
    ──────────────────────────────────────────────────────────
    k : P → K,    ε : (A, q ; b) ≡ k*π   over P

The conclusion is a closed block. Expand the last entry as a map with its triangle and two-sided inverse data in the slice. Use the old lift data for Fib. There is no equation of conversion. Neither x nor y occurs in the conclusion. The two local premises are **one generic derivation each**, never a test on all closed points. They may mention the whole ambient diagram. The condition on q matters. A category with two vertices and an arbitrarily large set of parallel arrows maps to I with point fibres. Those fibres do not bound its size. This map need not be a family.

Use an explicit natural-number subscript for each level. At level i also allow the earlier K_h and F_h, h < i, as already small external inputs without a witness. Equivalently declare codes for these two objects at the next level and propagate them by the derived inclusions. The former convention has one numerical test. The entire lower classifier is then small by its old construction from small coefficients. No level refers to itself through this exception.

**Checking.** The rule tag records the two ordinary typing derivations, the two comparisons and one pair of terms at each indicated external slot. Equality of boundaries is the old raw equality. A fixed slot can always be filled by a previously coded compound object. There is no search for a decomposition or equivalence. Give the block a name indexed by its closed instance, including the bound premises up to renaming. Check declarations in dependency order. A use under substitution is weakening of the same name. This leaves uniqueness of types unchanged. All proof terms in an instance are checked in the previous telescope. In particular the coding comparison cannot itself occur in either local premise.

## Why just this rule?

The two rows have the same shape because a family has a base and fibres. The following equivalent split formulation explains what the rule buys.

1. **Presentations.** For C → P over a groupoid, if the generic C_x has a presentation, give a K-code over P and a decoding comparison.
2. **Sums.** For A → B → P as above, given a K-code of B over P and a diagram c : B → U identifying q with c* p, give a K-code of A over P.

For 1 take B = C and q the identity. The identity has point fibres, with the empty last signature on one carrier as their presentation. This needs no seed code, even when C is empty. For 2 the two witnesses give the external-object cases of Present, using j on the base code and evaluating c on the fibre index.

Conversely apply 1 to b. Apply 1 again to q restricted to Core(B), substituting its generic point into the second premise. The resulting code and comparison on the core imply membership for q. The given-family theorem now produces c on all of B, with its identification. Apply 2. This argument uses no choice of representatives along directed arrows. It proves interderivability at the level of declarations with their laws, without asserting that two raw choices in K agree. After passage to U the comparisons identify the results uniquely with their decodings.

This also separates two ways one might accidentally weaken the proposal. If one only codes individual closed objects, the endofunction iteration has no step map. If one asks for a map B → K in 2, all transports it classifies are equivalences. Already the diagram on I classified by the unique functor from the empty category to the point is lost.

## Examples of actual instances

* **No parameters.** Take P = 1 and use 1 above. The ordinary presentation of ℕ as the first pointed endomap has no external object input after expanding the point. The same reasoning codes the empty category and the point. These examples explain why the grammar admits closed first and last expressions without asking for any pre-existing code.
* **The endofunction step.** Take P = Core(U)² and the two decoded families L,R over P. Take C over P to be the old relative cartesian function object. At x the evaluation comparison C_x ≡ Fun(L_x,R_x) is the relative function-object calculation. Its two external inputs have the two projected codes. The rule gives a map P → K. Compose with j and factor through Core(U). Recursion on the diagonal now starts at any completed code, even one with no chosen raw representative. Restricting along K² instead gives the m of §4.3.
* **Dependent totals.** Let P be the core of the object of a code and a diagram on its decoding, B the decoded base over P, and q the pullback of p along universal evaluation B → U. The two local premises are the first projection and evaluation. Use the rule once. Restricting to raw base codes gives s of §4.3. Here no presentation of the potentially large diagram object is checked for smallness.
* **Gray tensor.** Use the family of tensors over the pair of cores, obtained by pulling the external tensor back along the groupoid diagonal. Its fibre comparison follows by writing each family as a groupoid-indexed sum and using separate preservation of colimits. The small inputs are the two factors in the first presentation of tensor. The answer is a map on the groupoid. The walking square obstruction still rules out the proposed action on the whole directed product.
* **Cumulativity.** At the next level first code the old construction of U and E from K and F. At a generic point of Core(U) the old fibre is a pullback of small objects. Apply 1 to the restriction of p and then classify p itself. The resulting U → U⁺ is fully faithful by the two transport comparisons. Longer inclusions agree by uniqueness of classification.

For an ordinary use with parameters, put their codes and the maps and cells between their decodings in the groupoid of presentations, as in [the first answer](directed-universe-answer.md#applying-the-declarations). A point of that groupoid instantiates the answer. If the desired family is built by a relative universal construction, prove its fibre comparison by its universal property. The rule also works for a family built in an entirely different way with the same fibre comparison. **It proves closure, not existence of relative versions of arbitrary operations.** Any claimed parameterized application still has to supply the family and the comparison. This is an ordinary mathematical obligation, with no new judgment for displaying syntax.

## Where the strength resides

The new assumption is existence of the closed family with these closure witnesses. For a finite derivation, move the blocks it uses to a telescope before the original context, in order. Abstract each use by its variable. The result is an old derivation. In particular the premises for (nat) see fixed parameters even when the generic-point proofs used to name the block were complicated. The rule cannot be applied with a free carrier X to obtain a code depending on X. Specializing a closed result at a term involving X still requires an old term into the parameter groupoid. This is exactly the distinction needed for O1.

Take K to be the core of the semantic small universe and F its decoding there. For a local premise the external inputs are small by their witnesses. First and last structures on these inputs are small by the old size argument, including its universe-change condition for large tests. This uses the types of entries: at small carriers the operations and their specified boundaries live in small mapping objects. Large parameters used to specify individual elements of those objects do not increase their size. For each x the restriction of q to B_x is a family on a small base with small fibres. Its total is small by regularity in a small presentation of the Grothendieck construction. These totals are the fibres of q ; b. Classify over P and factor through the core. This supplies k and ε. Use one inaccessible per level and ambient room, as in the earlier proof.

There is no circular use of classification here. U was available by the old theorem before the first closure instance. No closure condition was used to construct it. Closure is used to show that **more** objects belong to its class. Descent remains an input to that theorem. The proposal does not simultaneously remove descent and derive the classifier from it.
