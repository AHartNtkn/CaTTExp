# A universe by unique classification over groupoids

Comparison theory for [S139](directed-universe.md). For the weaker assumption see [mere closure and the univalent completion](directed-universe-mere-closure.md). Its [one-telescope formulation](directed-universe-substitution.md#4-the-proof-for-a-finite-telescope) uses the canonicity calculation here for a finite comparison telescope. This note explains the alternative where the given family itself classifies uniquely. It supersedes the declaration scheme in [the first answer](directed-universe-answer.md). The comparison of classifiers there, the [tests](directed-universe-tests.md) and the [lax and weighted constructions](directed-universe-extensions.md) still apply.

**Take a family over a groupoid. Require unique classification of totals of families presented by the existing first and last structures. Apply the existing classifier construction.**

There is no second grammar of displayed signatures. The size test is made in the context of a point, where a signature is an ordinary signature. In particular the test does not ask for a translation of a term into a slice. The family to be coded is an input, so the rule never has to manufacture its transport from pointwise data.

## The proposed sheet

Work at one level first. Add a closed block

    K : ⋆,   grpd₁(K),   F : ⋆,   π : F → K.

All maps to groupoids have the canonical family structure up to equivalence. Use the lift presentation if needed. In an ordinary context write Small(X) for the **list of entries**

    a : 1 → K,   e : X ≡ F_a.

Here 1 is the point. This abbreviation introduces no type or judgment. For a map t : T → P with P a groupoid, form the following old last structure, with projection r to P:

    Rep_P(t) = { x in P, a in K, e : T_x ≃ F_a }.
    r : Rep_P(t) → P

Precisely, impose the groupoid condition on the last carrier W by the two inverse entries for W ⊗ I → W × I of sheet §8, just as in Core. Use legs x : W → P and a : W → K and an equivalence over W from x* t to a* π. The forward map has source W ×_P T and target F with triangle to K. The two inverse maps have source W ×_K F and target T with triangles to P. Include the two inverse laws over W. These are the fixed extensions allowed on a last carrier. Use two one-sided inverses, so there is no extra loop of inverse data. This presents Rep by its maps from groupoids. In particular a section of r is a code map with its decoding equivalence. This construction mentions no directed universe.

The other abbreviation, Present(X), means the following premises for a rule instance.

* Supply an existing object expression T and e : X ≡ T. Use exactly the covariant object grammar of [sheet §6](../../../spec/kernel-summary.md) at the outermost level, with no free carrier. Thus T may be an external object, or a selected carrier of a first or last signature. Inside a signature keep its ordinary nested expressions, bound sorts, polarity, bases and linearity tests.
* At each external **object** input of this expression supply Small of that input in the outer context. This includes the coefficients of a fixed extension and the base of a displayed sort. A bound carrier is not an external input. Read the input positions from the existing signature derivation, descending into nested first and last expressions in open places. At a fixed object stop. The sheet requires it to be independent of the surrounding sorts. Do not walk the syntax of the operations, cell ends or proofs looking for object names. Those terms already have their types. For T itself an external object this is simply a smallness witness, up to e.

The only closure scheme has the following premises and conclusion. The data above the line are given using earlier declarations. P, B, A, b and q are closed. Subscripts denote ordinary pullback fibres.

    P : ⋆,   grpd₁(P),   b : B → P,   q : A → B,   Fib(q)
    x : 1 → P   ⊢   Present(B_x)
    y : 1 → B   ⊢   Present(A_y)
    ──────────────────────────────────────────────────────────
    Inv( r : Rep_P(q ; b) → P )

The conclusion is a closed block of the existing left and right inverse maps and their invertible laws. Use the old lift data for Fib. Expand q ; b by the chosen composite. Where a comparison uses an identity composite, transport the representatives along the old unitor over P. There is no equation of conversion. Neither x nor y occurs in the conclusion. The two local premises are **one generic derivation each**, never a test on all closed points. They may mention the whole ambient diagram. The condition on q matters. A category with two vertices and an arbitrarily large set of parallel arrows maps to I with point fibres. Those fibres do not bound its size. This map need not be a family.

Use an explicit natural-number subscript for each level. At level i also allow the earlier K_h and F_h, h < i, as already small external inputs without a witness. Equivalently declare codes for these two objects at the next level and propagate them by the derived inclusions. The former convention has one numerical test. The entire lower classifier is then small by its old construction from small coefficients. No level refers to itself through this exception.

**Checking.** The rule tag records the two ordinary typing derivations, the two comparisons and one pair of terms at each indicated external slot. Equality of boundaries is the old raw equality. A fixed slot can always be filled by a previously coded compound object. There is no search for a decomposition or equivalence. Give the block a name indexed by its closed instance, including the bound premises up to renaming. Check declarations in dependency order. A use under substitution is weakening of the same name. This leaves uniqueness of types unchanged. All proof terms in an instance are checked in the previous telescope. In particular the coding comparison cannot itself occur in either local premise.

## What the identity case gives for free

For any C → P with a presentation at its generic point, take B = C and q the identity. Its fibres are points by the empty last signature on one carrier. This gives Inv for C → P with no pre-existing seed code, even when C is empty.

**Apply this to π itself.** At x : 1 → K present F_x as an external object, with witness (x,refl). The conclusion is invertibility of

    { x,y in K, e : F_x ≃ F_y } → K,     (x,y,e) ↦ x.

The diagonal with identity comparisons is a section, hence an equivalence. Over K² this says exactly that transport from paths x ≡ y to equivalences F_x ≃ F_y is invertible. Indeed the path object with its two ends is equivalent over K² to the diagonal by contraction. This derives ordinary groupoid univalence from the **same** closure rule. Its strength is in uniqueness, not in mere closure under the identity.

Now apply the old [given-family construction](../../directed-classifier.md) to π, writing j : K → U and p : E → U for the resulting map and decoding. The induced K → Core(U) is fully faithful by the preceding calculation and the classifier's hom formula restricted to equivalences. It hits every object by the classifier's cover. Hence it is an equivalence. Directed univalence, including all the noninvertible higher homs, comes from the old theorem. No new rule even mentions U. One can switch freely between K-witnesses and completed codes using this equivalence and the decoding comparison.

## Why this amount of uniqueness?

The scheme is equivalent, for a fixed K and π, to the conjunction of three familiar requirements.

1. **Groupoid univalence.** Paths of codes classify equivalences of fibres.
2. **Presentations.** For C → P over a groupoid, if the generic C_x has a presentation, give a K-code over P and a decoding comparison.
3. **Sums.** For A → B → P as above, given a K-code of B over P and a diagram c : B → U identifying q with c* p, give a K-code of A over P.

The identity case gives 1 and 2. For 3 the base code witnesses the first premise and evaluation of c at the generic point, converted back to K, witnesses the second. A right inverse of r gives the answer.

Conversely 1 makes r monic for **every** t. Two representations of the same fibre are related by the unique path classifying the composite equivalence between their decodings. More precisely the space of paths respecting their identifications is the fibre of the path comparison at that composite, so is contractible. Apply 2 to b and to q restricted to Core(B), substituting its generic point into the second premise. The latter proves membership for q. The given-family theorem produces c on B with its identification. Now 3 supplies a section of r, and a monic map with a section is invertible. The two comparisons are obtained by the section equation and monicity. Thus no extra coherence of the chosen closure operations is being postulated.

**Why mere choices are different.** Returning only raw K-codes while using completed U-codes as inputs already forces a section of K → Core(U): apply that rule to the universal family over Core(U). Such a section need not exist for an arbitrary generating family. For example, start with the constant two-element set over the point. A section on its completion would trivialize the family over the groupoid of two-element sets, contradicting the transposition automorphism. Conversely duplicating every code of a univalent family with a discrete tag gives a split cover, but uniqueness fails. The revised rule deliberately chooses the univalent groupoid presentation. This is stronger **on the given presentation** than closure with choices. It costs no additional bound in the model. For an arbitrary raw generating family one can still complete first and work on the resulting core, provided closure holds for that class. The theorem deriving the directed homs continues to use no univalence assumption on its input.

A map B → K in place of c in 3 would miss every genuinely directed diagram, already the functor from the empty category to the point over I. And restricting 2 to individual closed objects would give no step map for endofunction iteration.

## Examples of actual instances

* **No parameters.** Take P = 1 and use the identity case. The ordinary presentation of ℕ as the first pointed endomap has no external object input after expanding the point. The same reasoning codes the empty category and the point. These examples explain why the grammar admits closed first and last expressions without asking for any pre-existing code.
* **The endofunction step.** Take P = K² and the two pulled back families L,R over P. Take C over P to be the old relative cartesian function object. At x the evaluation comparison C_x ≡ Fun(L_x,R_x) is the relative function-object calculation. Its two external inputs have the two projected codes. A right inverse of r gives the map m : P → K of §4.3, with its decoding comparison. Recursion on its diagonal can start at any completed code via K ≃ Core(U). This instance can even be formed before constructing U.
* **Dependent totals.** Let P be the core of the object of a code and a diagram on its decoding, B the decoded base over P, and q the pullback of p along universal evaluation B → U. The two local premises use the first projection and evaluation, each converted to K at the generic point. Use the rule once. Restricting to raw base codes gives s of §4.3. Here no presentation of the potentially large diagram object is checked for smallness.
* **Gray tensor.** Use the family of tensors over the pair of cores, obtained by pulling the external tensor back along the groupoid diagonal. Its fibre comparison follows by writing each family as a groupoid-indexed sum and using separate preservation of colimits. The external inputs are the two factors in the first presentation of tensor, with their K-witnesses. The answer is a map on the groupoid. The walking square obstruction still rules out the proposed action on the whole directed product.
* **Cumulativity.** At the next level first code the old construction of U and E from K and F. At a generic point of Core(U) the old fibre is a pullback of small objects. Apply the identity case to the restriction of p and then classify p itself. The resulting U → U⁺ is fully faithful by the two transport comparisons. Longer inclusions agree by uniqueness of classification.

For an ordinary use with parameters, put their codes and the maps and cells between their decodings in the groupoid of presentations, as in [the first answer](directed-universe-answer.md#applying-the-declarations). A point of that groupoid instantiates the answer. If the desired family is built by a relative universal construction, prove its fibre comparison by its universal property. The rule also works for a family built in an entirely different way with the same fibre comparison. **The rule codes a supplied family.** Any claimed parameterized application still has to supply the family and the comparison. This is an ordinary mathematical obligation, with no new judgment for displaying syntax.

## Where the strength resides

The new assumption is existence of a family with unique classification for the indicated presentations. For a finite derivation, move the blocks it uses to a telescope before the original context, in order. Abstract each use by its variable. The result is an old derivation. In particular the premises for (nat) see fixed parameters even when the generic-point proofs used to name the block were complicated. The rule cannot be applied with a free carrier X to obtain a code depending on X. Specializing a closed result at a term involving X still requires an old term into the parameter groupoid. This is exactly the distinction needed for O1.

Take K to be the core of the semantic small universe and F its decoding there. For a local premise the external inputs are small by their witnesses. First and last structures on these inputs are small by the old size argument, including its universe-change condition for large tests. This uses the types of entries: at small carriers the operations and their specified boundaries live in small mapping objects. Large parameters used to specify individual elements of those objects do not increase their size. For each x the restriction of q to B_x is a family on a small base with small fibres. Its total is small by regularity in a small presentation of the Grothendieck construction. These totals are the fibres of q ; b. Classify over P and factor through the core. This supplies a section of r. Semantic univalence on K makes r monic, hence invertible. Use one inaccessible per level and ambient room, as in the earlier proof.

There is no circular use of classification here. U was available by the old theorem before the first closure instance. No closure condition was used to construct it. The identity case identifies its core with K. The other instances show that more objects belong to its class. Descent remains an input to that theorem. The proposal does not simultaneously remove descent and derive the classifier from it.

## A check on what has been removed

| Feature | Direct pair proposal | This rule |
|---|---|---|
| New objects at a level | U and its total E | K and its total F |
| New comparison | Directed hom comparison | Projection from representations over a groupoid |
| Size evidence | Fibre grammar and a second expansion tree | Old signature slots with ordinary Small inputs and an equivalence at the generic point |
| Map on a parameter groupoid | Chosen by a closure declaration | Right inverse followed by the code leg |
| Change of parameter | Compare by directed classification | Pull back the section and use uniqueness in Rep |
| Directed cells | Postulated hom comparison and old descent | Old given-family theorem alone |

For the change-of-parameter row, a map P′ → P pulls the representing problem back by the universal property of the two displayed pullbacks. The pulled-back section and any separately constructed one are sections of an equivalence. Their comparison and its iterated coherences are therefore contractible. The same argument covers two different presentations of the same family. Nothing requires their raw terms to coincide.

The projection condition can also be read as **ordinary univalence plus closure** by the equivalence above. Combining them reduces the number of rules and makes the laws canonical. It does not make ordinary univalence a consequence of mere existence. The two proposals are alternatives at the same model size. This one uses ambient descent to get directed classification, so the direct pair remains useful when investigating a theory with weaker descent.

## Canonicity for the revised rule

This section replaces the two new rows of [the earlier gluing proof](directed-universe-gluing.md). It uses its old metatheory inputs and size lemma. There is no need for either the semantic coverage argument for the stages or a glued proof of directed univalence. The only new comparison is on groupoids.

Write an object of the comma as (X,s,u : X → Gs), where G is the syntactic enriched hom out of 1. Use subscripts c and s for semantic and syntactic parts. Choose the bounds above the sizes of the syntactic presentations as in the earlier note. Work with the full term model of the finite telescope before lifting its declarations.

**The family.** Put D = GF_s over GK_s, a family over a groupoid. Let K_c be the groupoid of triples

    (z in GK_s, L a small category, v : L → D_z).

Morphisms are equivalences of such data, including the triangle. Concretely take the core of the pullback of the cartesian arrow object of the semantic small universe along the classifier of D at the target end. Take F_c to have fibre L. The projection to z and evaluation v give the comparisons to GK_s and GF_s. This is a lift of the family block using no property of π_s. All F_c fibres are small.

**A generic point tests every semantic fibre.** For any glued object Z each z in Z_c has a comparison point in GZ_s. The latter is a map 1 → Z_s in the syntactic category by the definition of G. Thus z, this map and the identity identification give a glued point. If the chosen presentation uses representatives up to equivalence, choose a representative and use that equivalence in the triangle. See [the syntactic presentation](../../canonicity-without-marks.md#1-the-syntactic-side). This uses no normalization of points of Z. Nor must the lift assigned to its syntactic representative by the closed-term section equal z. The open-term interpretation accepts **any** environment over that representative.

Interpret each local premise in such an environment. A Small witness gives a semantic equivalence to a fibre of F_c. A first or last expression with these external inputs has small semantic part by the relative size lemma of the earlier note, now at just one environment. The comparison to the actual fibre is a supplied term, and pullbacks are componentwise. This proves smallness of every semantic B_x and A_y. Since Fib(q) gives a semantic fibration, the semantic fibres of t = q ; b are small sums of small fibres. No pointwise computation theorem for a displayed signature over a large groupoid occurs in this step.

**The comparison.** Write R = Rep_P(t). We must prove that the semantic part of the *glued* R projects equivalently to P_c. Simply computing Rep of the semantic families would forget the syntactic compatibility, and K_c need not itself be univalent as a family of bare categories.

First map R_c to

    H = P_c ×_{GP_s} GR_s.

The projection H → P_c is an equivalence by G of the syntactic inverse witnesses. We show the first map is an equivalence too. A point of H gives x in P_c and a syntactic representation after G. Projecting the latter gives z in GK_s and, by applying G to the universal evaluation and its two inverse laws, an equivalence d from the fibre of GT_s at the image of x to D_z. Put X = (T_c)_x and let w be its comparison to that fibre of GT_s.

Over this point the remaining data of the glued representation are exactly

    L small,    v : L → D_z,    h : X ≃ L,    v ∘ h ≡ d ∘ w.

To see the formula, test by a groupoid W over H. The K leg over z is the family (L,v). The forward map of the last structure is a fibrewise map h with the displayed compatibility by the definition of a comma map. Its two inverse entries and laws ask precisely for invertibility: the syntactic comparison is already invertible, and invertibility in the comma is componentwise. The space of inverse data with the prescribed syntactic data is contractible when h is an equivalence, since the forgetful comparison is between contractible spaces of two-sided inverse witnesses. These constructions are reversible with W present. This is the relative last-structure calculation, not an assumption that G preserves the relative exponential.

The displayed groupoid contracts to (X,d ∘ w,id,refl). In detail, for fixed L,h the choices of v with triangle are a fibre of precomposition by an equivalence, hence contractible. The remaining pairs L,h contract by univalence of the **semantic** small universe and smallness of X. With parameters the centre varies by the given comparison w and d, so the calculation identifies the relative terminal cone over H. Hence R_c → H → P_c is an equivalence. Lift the specified syntactic Inv by componentwise invertibility and uniqueness of inverse data.

There is no induction loop here. The syntactic Inv belongs to the given term model. Its G-image supplies H → P_c before a semantic lift of that Inv has been constructed. The semantic size assertion used only the two local premises in the preceding telescope. The new closed heads have constant cylinders as in the earlier proof. The old readout for free shapes and numerals therefore applies subject to the same relative gluing and accessibility inputs. This is a paper argument, not a machine verification.
