# Proof audit for the proposed size extension and coherent operators

S139. This is an author audit of the outbox arguments against the current [kernel summary](../../../spec/kernel-summary.md). It is not an independent sign-off. The scope is the inductive model, homotopy canonicity for the specified old observations and the (∞,1)-category of operators. The two conclusions use different inputs.

| Claim | Outcome of this audit |
| --- | --- |
| Relative readout with the local convention | The new rows go through conditional on the old relative gluing and size inputs below. The two uses of images have different directions. |
| Same readout with the literal scheme | Holds for supports realized as in [the descent note](directed-universe-local-descent.md#2-it-suffices-to-realize-the-decoding). The subsequent [proof for visible terms](directed-universe-dependent.md) goes beyond this audit. |
| Internal coherence on the completed colours | The argument uses the set of natural automorphisms, marked substitution, finite-core convergence and realization. A pentagon alone would be insufficient. |
| Internal coherence for an arbitrary given family | Restriction works inside a common coefficient. The construction without a hierarchy needs all three [closure hypotheses](directed-universe-currying.md#5-a-relative-theorem-without-a-hierarchy). |

## 1. Where the raw gluing proof could fail

### Syntactic points and the readout

Use [the inductive assembly](../../canonicity-new-kernel-assembled.md#02-the-theorem) for the intended model convention and [the current relative rows](../../kernel-soundness.md) §62 for the formers. The older unmarked assembly records a coinductive model among its inputs. In particular it cannot by itself justify commuting G with Core here. The inductive argument lifting invertibility to finite syntactic inverse data is needed. A statement of readout at nominally the same free shapes is not a change-of-model theorem.

There are two syntaxes in [the proposed proof](directed-universe-raw.md#1-adjoin-witnesses-on-the-syntactic-side-only). The source has the actual closed declarations. The target adds names of points in pullbacks of the representation problems. Every context, boundary comparison and term in a derivation uses finitely many earlier names. Taking dependency closure terminates since each name refers to finitely many names at strictly smaller stages. This proves the support assertion even when the derivation uses later stages to witness comparisons between earlier terms. The enlarged syntax may identify additional old terms. Faithfulness of the inclusion is neither proved nor needed.

The open-term recursion has to accept environments with arbitrary syntactic point representatives in this target. At a semantic point its comparison is a point of the syntactic hom out of 1. Use a representative term and the identifying path in the comma square. This is where replacing G by a colimit of homs out of covering objects would change the proof. Such a generalized point need not instantiate a premise with domain 1. Conversely, asking for a section interpreting *the target syntax* would require lifts of the new point names. The construction supplies a relative interpretation of the source. It needs the old open-term and path lemmas with fixed closed heads, including the finite diagram versions. Their constant clauses use the diagonal on each name and its previously assigned boundary. No reflection back to the source follows from that recursion alone.

### The two image arguments

Write R → P for a representation projection, M → P for its relative image and J → P_c for the image of R_c → P_c in semantic spaces. Work over the prescribed syntactic component in the comma. The [old image check](../../reviews/whitehead-by-coinduction-soundness-canonicity-2026-12-23.md#2-the-gluing-6) is explicitly one way. The following separates what is needed.

* **Input slots.** We need M_c → J over P_c. The pullback of G M_s to P_c is monic by preservation of pullbacks and contains R_c. Hence it contains J. Pairing J with M_s gives a competitor for the relative image with unchanged syntactic part. Its relative subterminality and compatibility follow from monicity on both components. Initiality gives the required map. A glued image witness therefore supplies mere semantic membership. This works at the terminal base too.
* **Output.** Here we already know that R_c → P_c covers. The introduction factors it through M_c. The latter is monic over P_c by the glued diagonal equivalence and componentwise pullbacks. Consequently M_c → P_c is invertible. Along with the specified syntactic inverse this lifts the prescribed proof, since two-sided inverse data form a property. This direction requires no assertion about preservation of images by G.

For the output cover the essential computation is over a **fixed syntactic representation**. Use G of its evaluation and inverse laws to obtain d, the comparison of syntactic fibres. If X is the semantic fibre, w its comparison and D the target syntactic fibre after G, the remaining space is

    Σ(L small, h : X ≃ L) Σ(v : L → D) Path(v h,d w).

For each h the inner sum contracts by precomposition with h. The outer sum contracts by semantic univalence as soon as X is small. This also works in families. It proves the comparison to the pullback of G R_s, whose projection covers because of the temporary names. Dropping the syntactic representation from this calculation would assert uniqueness of a raw code. The tag example in §3 refutes that stronger assertion.

### Size and the scope of the conclusion

For a relative first structure use the initial algebra over G of the specified syntactic carrier. For a relative last structure use the corresponding terminal problem. The comma itself need not be presentable. A quick test is a source involving a residual. In the order A ⊗ Z → B the semantic source for the residual contains the extra factor

    L(A_c,B_c) ×_{L(A_c,G B_s)} G L(A_s,B_s).

Ordinary semantic initiality applied just to the first factor does not solve that structure problem. In a valid slot check all G-values fit by choosing the external bounds after fixing the finite proof and the enlarged term presentation. The other fixed objects have small semantic parts by the slot witnesses. The fibration premise is used separately to bound the total by a small sum. Point fibres alone would allow arbitrarily many parallel arrows over a single arrow.

The [change-of-universe argument](directed-universe-gluing.md#size-lemma-for-the-certificates) has a substantive hypothesis beyond existence of universal structures. One needs the small accessible presentations of the relative problems, with sufficiently filtered colimits created on the carriers and the associated source, target and boundary data at a common rank. The [accessibility argument for the grammar](../../reviews/section-6-and-last-structures-check-2026-12-23.md) supplies the induction to compare, with the relative correction of [G-1](../../reviews/kernel-soundness-62-t5-check-2026-12-23.md). In applying that induction, a large term occurring in a boundary cannot simply be called a small parameter. Restrict the natural boundary comparison to the small compact input diagrams of the source and target functors. Its values and simplices there lie in small mapping spaces. For functors preserving the chosen filtered colimits that restriction determines the comparison on the enlargement, by mapping out of the compact presentations. This explains why a fixed object in a source needs a size witness even though a term selecting a point of a small hom does not. A separate check of this rank argument for nested parameterized structures would be the most valuable metatheoretic review.

The final descent concerns a proposition of paths at a fixed old boundary. It does not prove a lift of a raw representative or a normalization theorem for arbitrary codes. In the local version the tree used for that descent must be formed at the very generation in which its smallness will be tested. Its large arity is allowed in the old object formation. The small presentation used at the last step is by a contraction to 1 in the temporary context. Simply placing that tree in a larger generation would lose the diagonal argument.

## 2. Where the coherence proof could fail

### The tower and the shift in dimension

The relative proof uses the space of pointed endofunctors (H,ε : H → id) of C in [the iteration](directed-universe-currying.md#iterating-the-core-inside-c). For a groupoid G the core comparison supplies a section of ε_G and monicity makes it invertible. Thus applying H degreewise fixes vertices and preserves the Segal pullbacks. In the realization the original vertex groupoid covers the new core and has a retraction. The extra argument needed here is on **paths**. The map back on paths is the restriction of the monic hom comparison to equivalence components. It is monic and has a section, so is invertible. This makes the vertex cover fully faithful. A split cover alone would fail already for the discrete pair over the point.

The successor counit at the successor object becomes ε at an H-value degreewise, so is invertible by hypothesis. For a map g : H X → Y the candidate factor is

    H X → H H X → H Y

using the inverse of ε at H X followed by H g. Naturality verifies the triangle. Monicity gives uniqueness with the path. This works in diagram categories and justifies the second limit comparison in the truncation lemma. For the sequential colimit one must separately use [the proof on iterated path spaces](directed-universe-density.md#3-ruling-out-extra-equivalences). It would be circular to assume the colimit of the vertex-complete nerves is already complete. Only the positive tail has the formula on homs with dimension shifted down by one.

### Currying and truncation

In [the arity induction](directed-universe-currying.md#2-the-arity-induction) the first Yoneda comparison reverses the two words. The second preserves their new order. Testing the residual R_b at Q_c places that cube immediately **after** Q_b. Thus the two tested residuals R_b and R_a at c and d give the preceding-arity space from L_{a+d,r} to L_{b+c,r}. The index pairs must vary independently. Knowing only that the endomorphism space of one functor is a set does not license the truncation induction on a family of unequal nerve degrees.

A second uniformity issue arises for variable-length lists of degrees. One can take the full image in Fun(J,V) of the groupoid of labels with lists of one given length, and recurse on length in the space of diagrams. Each pair of lists has independent last degrees. The induction on dimension therefore uses the statement for every length at the preceding dimension. This avoids assuming closure under a collection of externally iterated functor constructions. In the relative case, the functors represented by strings W need only have their **values on C** among the small groupoids of C. The cube-to-nerve comparison gives that fact. A Yoneda argument with W as an object of C would demand extra membership.

### From a path to a functor

The comparison in [the marked substitution proof](directed-universe-representability.md#2-natural-comparisons) must be taken in the space of preserving maps over the product base with their generator paths. Uniqueness at separate fibres cannot prove a pentagon of natural equivalences. The potential failure after forgetting the marking is a nontrivial automorphism of the fold. The preceding argument shows that this automorphism space is a set. Consequently the retained mapping components are 1-types. This makes *equality of paths* a property. It does not identify two parallel paths.

For the [incoming-arrow argument](directed-universe-representability.md#an-internal-realization-lemma), first fix the map g and its square at the identity. Their joint space is contractible by the equivalence u_id. Only then do the remaining squares range over sets. The equation at (id,a) prescribes each one, and the two triple laws give compatibility at (a,h) by cancelling the common whiskered compositor. The identity case has to agree with the already chosen square, using the unit equations. Since all remaining equations are properties, this computes the entire space of arrows over the given base arrow. This step would be unjustified with unrestricted higher mapping spaces. Projection of the marked category is now fully faithful and covers. Inverting it constructs the desired section.

Finally the resulting action compares b_g b_f **to** b_{gf}. To use a vertical composite with source b_{gf} one must invert this comparison. Wrong-way whiskering can preserve associativity in a group example, so the sign check has to compare a contraction to a specified associator, as in [the original calculation](directed-universe-currying.md#6-a-sign-check-on-substitution).

## 3. Independent finite calculations

The [audit script](directed-universe-review-check.py) uses two tests.

1. Over the one-object groupoid of the group of order two use its transposition action on the discrete pair. Give the pair one, two or three discrete raw labels. Each raw representation fibre consists of a label and a permutation. The action exchanges the two permutations at every label. All three images are full and none of the projections admits a section. Pullback to the free orbit gives representatives. In the completed problem the comparison of codes compatible with any two specified decoding equivalences is unique.
2. Change the tensor comparison of the cyclic group example by a cochain d with nonzero values at the unit. For the new associator add d(x,y) + d(x+y,z) − d(y,z) − d(x,y+z) to the carry cocycle. The unitors are d(0,y) and d(x,0), as can be checked at the middle unit in the triangle. Enumerate every rotation and unit deletion route on all 15,764 binary trees with one to five leaves labelled by three letters and a separate formal unit. All routes agree in both the target tree and the comparison. Setting either unitor to zero breaks the double-unit test. Perturbing the associator at (1,1,1) breaks a pentagon even on trees with no formal units.

The six earlier finite scripts also ran successfully. None of the computations tests the existence of the relative universal structures or validates a variable-dimensional induction.
