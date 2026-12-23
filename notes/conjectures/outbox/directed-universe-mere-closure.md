# Mere closure and the univalent completion

For [S139](directed-universe.md). **Yes for the universe we use. No for the original codes.** The distinction is already visible with two copies of the same code. The useful theorem is an equivalence over the parameter groupoid, before any assumption of closure.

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

**Levels.** Keep the earlier-level convention for the raw K_h,F_h. At level i the earlier completed C_h,D_h and U_h,E_h are built by old operations on these small inputs. Obtain their membership in order by the identity case, using the output of one step as the next mere slot witness. Thus the completed hierarchy has the same lower-level inputs as in the earlier rule. Conversely a uniquely classifying family satisfies the mere rule, since its representation projection is monic and already equals its image. The procedures agree on the completed class of small objects. They need not recover the raw family.

## What fails before completion

Start with a closed univalent family D → C in the full model. Put K = C × 2 and pull D back along projection. For every t we have R_F(t) ≃ R_D(t) × 2 over P. Its relative image is unchanged, so all the same mere closure instances hold. The two tagged copies have equivalent decodings and no path between them. Even a chosen section of every required representation projection, obtained here by selecting tag zero, would not repair that failure. Univalence of the original K would require the additional assertion that i is monic, since it is already a cover.

Nor does mere closure force a coherent choice of raw representatives. For a full-model example take the discrete groupoid of a set of representatives for the equivalence classes of small categories in the ambient larger universe, with the corresponding decodings. Its completion has the full small class, so it meets exactly the same fibrewise image tests. On the component of the two-element set a section of i would force the transposition loop to factor through a discrete groupoid. This is impossible. In particular truncating the existence of a **global section** of R_F(t) over P is too strong. The quantifier must be inside the fibres.

The [previous proposal](directed-universe-closure.md) gave an univalent presentation directly. Its uniqueness hypothesis can be dropped when the desired output is the completed classifier. The cost is still the original descent and classifier argument, and the same size bound for the full model. Mere closure does not manufacture the closed family in the universe-free kernel.
