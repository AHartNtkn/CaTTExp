# Mere closure and the univalent completion

For [S139](directed-universe.md). **Yes for the universe we use. No for the original codes.** The distinction is already visible with two copies of the same code. The useful theorem is an equivalence over the parameter groupoid, before any assumption of closure.

**Recommendation.** Assume that qualifying fibres merely occur in a given family. Use its completion for the universe. To keep the closed declarations over arbitrary raw parameters, see [raw closure with local presentations](directed-universe-raw.md#4-a-raw-rule-with-local-presentations). It permits temporary representatives in the two generic premises and dispenses with the completion substitution. The proof for the literal rule without local choices still has a [descent question](directed-universe-raw.md#5-a-test-for-the-remaining-step). The [one-telescope formulation](directed-universe-substitution.md) remains an alternative with the earlier presentation check. Both relative canonicity arguments depend on the paper gluing inputs. The proposed kernel rules remain under review.

## The comparison

Let π : F → K be any family over a groupoid. Use [the given-family theorem](../../directed-classifier.md), with its existing effective descent inputs, to form j : K → U and p : E → U. Write C = Core(U), D = E restricted to C and i : K → C for the factorization of j. We have F ≃ i*D, and i covers C. Here a cover means that the inclusion of its image is invertible. For t : T → P over any groupoid P write

    R_F(t) = { x in P, k in K, e : T_x ≃ F_k }
    R_D(t) = { x in P, c in C, e : T_x ≃ D_c }.

Use [the last structure for representations](directed-universe-closure.md#the-proposed-sheet). In the next display Im_P is the relative image of the projection to P, the lower-case Im of [sheet §8](../../../spec/kernel-summary.md). It truncates each fibre separately. It is neither the full subcategory constructor Img nor the truncation of a space of sections.

> **Theorem.** The canonical map induced by i is an equivalence over P
>
>     Im_P R_F(t)  ≃  R_D(t).
>
> It is stable under change of P and under equivalence of the family t.

**Proof.** By the hom calculation of the given-family theorem, transport identifies Hom_U(c,d) with Fun(D_c,D_d), compatibly with units and composition. Restrict to the spaces of equivalences. Invertibility in either direction is tested by two inverses and their laws, which the hom comparisons preserve and reflect. Thus

    Path_C(c,d) ≃ Equiv(D_c,D_d).

This is univalence of D, obtained before testing t and without a rule on F. Consequently R_D(t) → P is monic. For two representations (c,e),(d,f) at x their path space over x is the fibre of this comparison over the equivalence given by e inverse followed by f. That fibre is contractible. The calculation is relative to the two representations, so proves the diagonal test for monicity.

There is a pullback square of groupoids

    R_F(t)  ───→  R_D(t)
      │             │
      ↓             ↓
      K     ──i──→  C .

Indeed the pullback replaces c by i(k) with an identification, and F_k ≃ D_{i(k)} does the rest. The top map is a cover by pullback stability. Its composite to P is therefore a cover followed by a monic map. By the image property its middle object is Im_P R_F(t). Explicitly, the unit into the image and monicity give the forward comparison. For the reverse one, pull the image subobject of P back to R_D(t). It contains the entire cover R_F(t), so is all of R_D(t). The two composites agree with the identities by monicity over P. The same uniqueness proves compatibility with base change and with all comparisons of t. ∎

**Pullback stability used here.** For a cover K → C and a map Z → C between groupoids, let M ↪ Z contain Z ×_C K. Form the groupoid of c and a section of M over Z_c. Its projection to C is monic because sections of a monic map form a proposition. This is an old last structure with legs W → C and W ×_C Z → M over Z, using the fixed extension by Z → C. The containment gives a map from K, so the projection is an equivalence by the image property. Evaluating the resulting sections gives a section of M over Z. Thus the pullback is a cover. Pullbacks preserve monic maps as well, which proves stability of the image factorization used above.

## One change to the closure rule

Keep the closed block K, F, π and the two generic presentations of [the earlier rule](directed-universe-closure.md#the-proposed-sheet). Make the following changes at **both** input and output.

* At an external object slot X, use a point of Im₁ R_F(X → 1), or equivalently the inverse data for its projection to 1. These are ordinary old judgments. No raw representative is required. Keep the comparison X ≡ T to the presented expression and the original signature checks. Denote these premises by Presentₘ(X).
* At output put the image before taking the inverse.

The scheme is

    P : ⋆,   grpd₁(P),   b : B → P,   q : A → B,   Fib(q)
    x : 1 → P   ⊢   Presentₘ(B_x)
    y : 1 → B   ⊢   Presentₘ(A_y)
    ──────────────────────────────────────────────────────────
    Inv( Im_P R_F(q ; b) → P ).

The declarations are closed as before. Neither the statement of the rule nor its slot test mentions the completion. The change is important on the input side. A completed code supplies mere membership. It need not supply an actual K-code. Leaving the old input unchanged would obstruct applying the rule again to its own results.

At P = K with b = π and q the identity, the new conclusion is already true by the diagonal **for every F**. It no longer asserts univalence on the raw family. Conversely the theorem turns every output into Inv(R_D(q ; b) → P). A section supplies a map P → C and an identification with the pulled-back decoding. Its space of choices is contractible. Pullback of the section agrees coherently with the answer at any change of parameter. At P = 1 the same theorem converts a completed Small witness to a mere slot witness and back. Thus this single calculation transports the entire scheme to the completed family. No elimination of truncation into the groupoid K occurs.

For a directed base X take the image test for the restriction of the given cocartesian family to Core(X). The given-family theorem supplies the diagram on X and its identification. This last step uses transport and the hom calculation. Pointwise membership alone would not classify an arbitrary map over X. The pseudo and lax comparisons of [the tests](directed-universe-tests.md) use the same p and are unchanged.

**Example.** Over P = C² form the family of cartesian function objects of the two decoded families. At the generic pair the two codes give mere slot witnesses by the theorem. Use the identity for q. The output gives mere membership of each function object, uniformly over P. Apply the comparison over P, take the inverse of the representation projection and project to C. This gives m : C² → C with the decoding law over C². Iterate its diagonal by the usual natural-number recursor. There is no function choosing representatives in K anywhere in this construction. For dependent totals take B to be the universal decoded base over the groupoid of a code and a diagram, and q the family pulled back by evaluation. Convert the base code and the evaluated code to mere slot witnesses in their respective point contexts. This gives the total code by the same comparison.

**Levels.** A [single earlier object as argument](directed-universe-hierarchy.md) removes numerical level comparisons from the raw scheme. If the raw lower K_h,F_h are given as small inputs at level i, the earlier completed C_h,D_h and U_h,E_h are built by old operations on these small inputs. Obtain their membership in order by the identity case, using the output of one step as the next mere slot witness. For the version with completion substitution take just C_h,D_h as the two lower coefficients, as in [the level example](directed-universe-substitution.md#3-which-raw-instances-follow). The given-family construction on these gives the same directed classifier up to equivalence over the decodings. This leaves the size of a raw cover unconstrained. Conversely a uniquely classifying family satisfies the mere rule, since its representation projection is monic and already equals its image. The procedures agree on the completed class of small objects. They need not recover the raw family.

## What fails before completion

Start with a closed univalent family D → C in the full model. Put K = C × 2 and pull D back along projection. For every t we have R_F(t) ≃ R_D(t) × 2 over P. Its relative image is unchanged, so all the same mere closure instances hold. The two tagged copies have equivalent decodings and no path between them. Even a chosen section of every required representation projection, obtained here by selecting tag zero, would not repair that failure. Univalence of the original K would require the additional assertion that i is monic, since it is already a cover.

Nor does mere closure force a coherent choice of raw representatives. For a full-model example take the discrete groupoid of a set of representatives for the equivalence classes of small categories in the ambient larger universe, with the corresponding decodings. Its completion has the full small class, so it meets exactly the same fibrewise image tests. On the component of the two-element set a section of i would force the transposition loop to factor through a discrete groupoid. This is impossible. In particular truncating the existence of a **global section** of R_F(t) over P is too strong. The quantifier must be inside the fibres.

The [previous proposal](directed-universe-closure.md) gave an univalent presentation directly. Its uniqueness hypothesis can be dropped when the desired output is the completed classifier. The cost is still the original descent and classifier argument, and the same size bound for the full model. Mere closure does not manufacture the closed family in the universe-free kernel.

## Closed constants and canonicity

The comparison theorem above is internal. It applies even when some families being coded depend on the raw presentation. For a **closed** kernel extension there is a further issue. Here is a sufficient formulation and a relative canonicity argument. It distinguishes what a closure declaration may depend on from what an ordinary term may depend on.

### Why simply gluing the image inverse fails

In the tagged example the swap of the two tags is an automorphism of the family block. It extends over every successive mere closure block: the inverse witnesses are a property, so transporting them around the swap gives the required identification. Use one level, so no choice of higher-level names is involved. A closed term of K would give a point fixed up to equivalence under this swap, by naturality in equivalences of telescope instances. There is no such point. In contrast, closure for the terminal object gives a closed point of the image of its representation projection.

Thus one cannot argue that this closed point of the image has a raw syntactic representative. In the ordinary comma gluing a semantic point of K would require a point of GK_s, hence a closed syntactic point. The old [relative image calculation](../../reviews/whitehead-by-coinduction-soundness-canonicity-2026-12-23.md) makes the semantic image lie in the image of the semantic representatives. It cannot cover the terminal object in this example. This obstructs that proof technique. It gives no counterexample at ℕ or at a free shape. [Gluing into a larger syntactic presentation](directed-universe-raw.md#1-adjoin-witnesses-on-the-syntactic-side-only) addresses the obstruction by adjoining temporary parameters on the syntactic side only.

### A sufficient rule for the closed extension

Here is the earlier formulation for comparison. In [the one-telescope version](directed-universe-substitution.md#1-the-declaration) the checker substitutes the completions into a diagram over the ordinary prefix. Only the substituted diagram enters the new closure block.

Use one public telescope of parameters at each finite stage. Its entries are the completed groupoid and decoding C,D, the path comparison proved above, and inverse data for the projections R_D(t) → P of preceding instances. Use the given-family construction on D whenever a directed classifier is wanted in that telescope. Its comparison with the classifier of F is an equivalence over the decodings by the equality of membership tests. At higher levels use the earlier **completed** C_h,D_h as the two lower-level coefficients.

Check the diagram and generic presentations of a new closure instance in this telescope. Use completed Small witnesses there. Substitute the already constructed terms, converting these witnesses to mere membership by the theorem. **The only new constants for this instance are inverse data for the raw image inclusion.** Derive the next public comparison by the theorem. All uses of the public entries can be expanded in order. There is no path or directed hom axiom in the raw telescope. At stage zero the path comparison is available from the old classifier theorem alone.

This is a context check. The formal parameters in the declaration template are listed explicitly, and a use supplies their fixed expansion. No inspection for semantic invariance or search for a presentation is involved. The equivalent formal parameter test at a slot is a point of Im₁ R_D(X → 1), since the path comparison makes R_D monic. Ordinary terms may still mention K,F and the raw witnesses. Only **new closure instances** use the public telescope. The examples of functions, totals and Gray tensor above use just these parameters. In particular the family of all code diagrams on a decoding is allowed. A declaration submitted directly over the arbitrary raw tag object is outside this version, as is a rule coding the entire raw generating groupoid at the next level. Neither is needed for the hierarchy of completed universes.

### Relative canonicity proof

Assume the paper canonicity argument for the [uniquely classifying presentation](directed-universe-closure.md#canonicity-for-the-revised-rule). Its role here is as a comparison theory. No derivation of univalence in the mere theory depends on that canonicity result.

**Public observations.** A finite public telescope is interpretable in the unique presentation by taking its own groupoid and decoding, using the identity case for the path comparison, then its closure rule at exactly the listed templates. Conversely every one of these particular blocks of the unique presentation is realized in the mere theory by C,D and the comparison theorem. For the identity case use the path comparison just proved. All inverse witnesses with fixed comparison are contractible. Consequently the round trip on the public parameters agrees with their interpretation in the mere theory, in dependency order. Abstract any finite use of constants in the readout proof as well. If that proof uses additional unique closure instances, interpret each of their old typing trees in the same public context, accumulating the extra public instances in order. The lower-level convention is exactly what makes that substitution possible. Thus a public closed observation at a fixed old free boundary or ℕ has the old canonical comparison in the mere theory.

**An arbitrary presentation over fixed public data.** In the old calculus hold C,D and the whole public telescope fixed. Vary a groupoid L covering C and take its raw family to be the pullback of D. Its completion is canonically equivalent to C over the decodings. Indeed the new completion maps fully faithfully to C by univalence of both decodings, and covers it since L does. Equivalently use the given-family theorem on both sides. The space of decoding-compatible equivalences is contractible by classification with the identification included.

Any closed observation in the proposed extension can now be read as an **old term** depending on this cover. Abstract the raw family blocks and all the image inverses in a finite derivation. Substitute L and its pullback for a raw block. For each image inverse, transport the corresponding public comparison along the completion equivalence and apply the theorem backwards. This step works because the templates use only public entries. At each stage the path comparisons and inverse witnesses agree by uniqueness, so the equivalence of the public parameter lists extends over the next stage. These are ordinary transports along ≡, without a conversion rule. At the original L = K over C by i this recovers the original observation up to ≡: F ≃ i*D and all the remaining raw closure entries are properties. At L = C by the identity it gives a public observation. It remains to compare these evaluations without assuming that i has a section.

**Eliminate the cover by (nat).** Here is the needed argument for any old term z of a fixed observation type in the cover context. Use the signature with carrier W and operation u : W → C. Put

    L = Core(W),     v = (L → W) ; u,    M = Im_C(v),    m : M → C.

Use as extra arguments of z a section s : C → M and a law s ; m ≡ id. These supply a cover, since m is monic. M is covariant in W in the exact grammar of sheet §6. Core(W) uses W as target of the core leg. In Im it occurs in the source of the introduction into the image carrier, based over the fixed C. The map u occurs in the base term. The other entries enforcing monicity add no fixed occurrence of W. We use no variance assertion for the pullback decoding or for z itself.

Take σ = (K,i), identifying Core(K) with K. Fix its section and law. For a variable morphism h from σ to τ, apply (nat) to the section with target M(τ) and fixed source C. This gives s(h). Apply (nat) to the law at target C with this new section in its boundary, using (nat-β) at the identity. Write z(h) for the old term on Core(W_τ) with this section and law. At the identity its value agrees with z at σ by (nat-β) and uniqueness of section data. Apply (nat) once more with conclusion

    z at σ ≡ z(h).

This is allowed because the observation type, including the indicated free boundaries, is fixed. Its two *ends* need no variance check. Specialize h to i from (K,i) to (C,id), with the unitor as structure comparison. At the target the transported section and law agree with the standard ones because sections of a monic map form a proposition. Also Core(C) ≃ C. This gives precisely the comparison with the public observation. For several levels repeat with all public parameters fixed and one cover variable at a time. The other covers remain parameters. Combining with the public readout proves the claimed relative result.

This last argument is why exposing the generating family to ordinary terms is compatible with the proposed check on closure declarations. A statement **about** K, a term whose boundary mentions K, or a declaration whose diagram depends arbitrarily on K cannot simply be transported by this argument. For the unrestricted image scheme the internal comparison theorem still holds, but the closed canonicity proof here does not cover those additional declarations.

## Rocq kernel port

The branch `rocq/directed-universes` checks the literal scheme in the
ordinary Core table. A generation supplies one closed object. A closure
names an earlier generation and supplies the closed diagram with its
fibration data. Each presentation is checked in its own one-point
context, and the comparison and membership witnesses are checked in the
preceding declaration table. The closure appends the two inverse data
for the image projection over the given base. See the
[Rocq status](../../../rocq/README.md).

The [declarative account](../../../rocq/Core/UniverseSlotSpecification.v)
specifies ordered occurrences in the ordinary signature grammar and
proves soundness and completeness of the reader. The signature review
found three cases to correct. Nullary input lists contribute no object
slot. Covariant targets allowed in a based first prefix are read through
their open places. The forming substitution is scoped before opening the
new binders. The program checker has an equivalent fuel-free judgment
using these occurrences and ordinary typing of its premises and fields.
The [representation unit](../../../rocq/Core/UniverseRepresentationUnit.v)
has a typed morphism context and comparison in the ordinary table. The
[canonical lift substitution](../../../rocq/Core/UniverseRepresentationArguments.v)
is typed at every entry. The [literal conclusion proof](../../../rocq/Core/UniverseClosureFields.v)
types both appended fields in the actual declaration program. It uses
the typed closed diagram and the generating-family entries from its
checked prefix.

These results concern literal declarations. The
[base-change proof](../../../rocq/Core/CoverBaseChange.v) derives
stability of covers over a groupoid by the ordinary last section
structure. The
[relative image comparison](../../../rocq/Core/RelativeImageOverGroupoid.v)
has both inverse laws over the new base when the original base is a
groupoid. Its monic projection supplies the groupoid data on the image. The target of this comparison is the pullback of that
image. The comparison with the completed family's representation
object remains a paper result. [Declared membership descent](../../../rocq/Core/UniverseDeclaredCoverDescent.v)
derives both membership entries once supplied with the covering
comparison to the pulled-back representation. Building that comparison
from a general dependent presentation remains open.

[Extension of literal presentations](../../../rocq/Core/UniversePresentationExtension.v)
preserves occurrence evidence, ordinary typing and availability of
names. [Two identity closures](../../../rocq/Core/UniverseIdentityClosurePair.v)
can therefore use presentations from the same starting registry and
retain both sets of membership witnesses. The
[dependent interpretation](directed-universe-dependent.md#rocq-prerequisites-from-the-independent-reading)
still has to produce the family presentations and covers used in the
general finite-extension argument.
