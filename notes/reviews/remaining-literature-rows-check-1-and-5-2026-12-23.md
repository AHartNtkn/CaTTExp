# Check: §§1 and 5 of `remaining-literature-rows.md`

*2026-12-23, "Rewrite the kernel summary sheet", at the coordinator's request. Theorem 1 with Corollary 2, Proposition 5, Theorem 6. Argument level. "Ask researchers for the smallest kernel" reads the rest of §§1 to 7. Compared with the texts of Nguyen, Raptis and Schrade, arXiv:1803.01664 (NRS), and Gaiotto and Johnson-Freyd, arXiv:1905.09566 (GJF).*

## Verdict

| Result | Verdict |
|---|---|
| Theorem 1, step 1 first | **holds**, both steps. It is Proposition 2.3.2 of NRS, by nearly the same proof |
| Corollary 2 | **holds**. It is the "if" half of Theorem 3.2.5 of NRS, with weaker hypotheses |
| Proposition 5, the homs of C_R | **holds** |
| Proposition 5, the map q | **holds after a repair** (P-1, P-2): the hypothesis has to cover the base Cᵒᵖ × C. With presheaves in place of copresheaves the last step becomes one line |
| Theorem 6 | **true, with two steps to write in** (K-1, K-2). Both are given below |
| Condensations, n ≥ 2 | rightly not claimed. The first of its two points is the same as a statement of GJF (K-3) |

## 1. Theorem 1

*Step 1* ✓. Let J := E_S ↓ e, D : J^▷ → E the diagram (s, u) ↦ s with e at the end point, and ℓ its limit.
- S is weakly initial at the object ℓ of E, so there is merely γ : s₀ → ℓ. ℓ → e gives v : s₀ → e, and the legs ℓ → s give arrows p_{(s,u)} : s₀ → s with u ∘ p ≡ v. These are natural in (s, u), since they come from a cone.
- E_S is full, so (s₀, v) is an object of J and the p are arrows of J. So they are a transformation const → 1_J. ✓ In |J| it is a cell from a constant map to the identity. So |J| ≃ ⊤.
- *J empty* is not an exception: then ℓ = e, and s₀ → e is an object of J.
- |J| ≃ ⊤ is a property, so "merely" is enough, for each e in Core(E) separately. ✓

*Step 2* ✓. The hypothesis of Theorem 7 (`literature-rows-written-out.md`) for f := E_S → E is |f ↓ e| ≃ ⊤, which is step 1. This is already the form for limits (Corollary 8 there). So "in the dual form" should go.
- For the cone c on 1_E: the naturality square of c at the arrow c_e says c_e ∘ c_i ≡ c_e, and it is natural in e, by interchange of c with itself. So c_i and 1_i give the same cone, and c_i ≡ 1_i. ✓
- The naturality cells at u : i → e form a homotopy u ≡ c_e over Hom(i, e), so Hom(i, e) ≃ ⊤. ✓

*Against NRS.* Their Proposition 2.3.2 assumes that C is complete and locally small. Its proof extends each map λ : K → C′/c to K^▷, by the limit of μ : K → C/c and one arrow γ into it. **The note's step 1 is this at K := J and λ := 1.** It needs only that one shape, and that is a real saving. So "the usual proof fills spheres one dimension after another" does not describe the paper that is cited. NRS uses one limit for each K. Better: "their argument for all K, used at K := E_S ↓ e only".

*Corollary 2* ✓. A limit in c ↓ U is one in D that U keeps. Only the shapes of Theorem 1 are asked for, where NRS asks for all small limits. "Only if" (a left adjoint gives a weakly initial object of c ↓ U, and U keeps all limits) is not stated. One line would give the whole of Theorem 3.2.5.

## 2. Proposition 5

*Step 1* ✓. The cofree family Z^c has as fibre at y the maps Hom_C(y, c) → Z. It is Π along the contravariant fibration C ↓ c → C, which has a right adjoint (EXP, `collage-rule.md` §6). Cite that. Maps E → Z^c over C are maps E_c → Z, by co-Yoneda. Its fibres have the datum, so R_C(E)_c and E_c have the same maps into every Z with the datum. And R_C(E)_c has the datum. So R_C(E)_c ≃ R(E_c). ✓

*Steps 2 and 3* ✓. For cells of dimension k use Fun(⟦Dᵏ⟧, F(x′, –)) in place of F(x′, –). It has the datum by the hypothesis at A := ⟦Dᵏ⟧. So the maps of families F(x, –) → F(x′, –) form the object R(Hom_C(x′, x)), and not only its points agree.

**P-1. Step 4 uses a stronger hypothesis.** The two-variable family is R of the hom family over Cᵒᵖ × C. The hypothesis is "for families over C". It should be "for families over every base", or over C, Cᵒᵖ and Cᵒᵖ × C.

**P-2. A shorter form, without "opposite" at the end.** Use presheaves.
```
F := R_{Cᵒᵖ×C}(Hom_C)  over Cᵒᵖ × C ,      q : C → Fun(Cᵒᵖ, B) ,  y ↦ F(–, y) ,      C_R := the full image of q .
```
- By step 1, for the base Cᵒᵖ × C, the fibre of F at (x, y) is R(Hom_C(x, y)). By step 1 again F(–, y) is R_{Cᵒᵖ}(Hom_C(–, y)): both are reflections of the same family, compared fibre by fibre.
- Hom(q y, q y′) is the object of maps Hom_C(–, y) → F(–, y′), which is F(y, y′) ≃ R(Hom_C(y, y′)). ✓
- q is a functor by definition, since it is F curried. On homs it sends f to the image of 1_y under F(–, y) → F(–, y′), which is the unit at f. ✓
- Cᵒᵖ is needed once, as the domain, and (Cᵒᵖ)ᵒᵖ ≃ C is not needed.

**P-3. The universal property is not stated,** and one expects it: *if the homs of D carry the datum, functors C_R → D are the same as functors C → D.* In the literature this is change of enrichment along a localisation that keeps products. The hypothesis on Fun(A, Z) is exactly what makes R keep finite products. A proof may go through families: transport Hom_C(x, y) → Fun(M_x, M_y) lands in an object with the datum, so a family over C with fibres of this kind should descend to C_R. The use for D31 at n ≥ 2 needs this. Otherwise the envelope there has no universal property.

## 3. Theorem 6

*Right as written:* the full image, that q is fully faithful at the identities, the retraction F_e ⇄ Hom(x, –), and that Kar(C) is an (∞,1)-category. P-2 applies here too: with F_e the colimit of Hom_C(–, x) → Hom_C(–, x) → …, Kar(C) is a full image in Fun(Cᵒᵖ, B), with no "ᵒᵖ" to undo.

**K-1. "It is the splitting of e" needs an argument.** Let Idem have the object ∗ with arrows 1 and e, and Ret ⊃ Idem the retraction, with r : ∗ → y, i : y → ∗, r after i being 1_y.
1. *The sequence is cofinal in Idem.* Let s : ω → Idem send every step to e. The slice ∗ ↓ s has the objects (n, 1) and (n, e). The (n, e) form a copy of ω. From (n, 1) there is one arrow to each (m, e), m > n, and none to or from another (m, 1). So |∗ ↓ s| is |ω| with points attached along the contractible |{m > n}|, and is ⊤. By Theorem 7, dual form, the colimit over Idem is the one over ω.
2. *The colimit over Idem is the splitting.* Idem ↓ y has the one object r, with the arrows 1 and e, so it is Idem. The value at y of the left Kan extension along Idem ⊂ Ret is therefore the colimit over Idem. It exists by 1, and the extension is a retraction, whose idempotent is e as Idem ⊂ Ret is full. ∎

Coherence of e is used in 1 and 2. For an e that is only merely idempotent the claim fails, so this is not a formality.

**K-2. "An idempotent on a retract of x is one on x, so it splits"** is right for sets of arrows. For coherent idempotents "is one on x" is a further datum, and "so it splits" has to be about the retract. In this order it is direct:
1. Let a be a coherent idempotent on F_e. By K-1 it splits in families over C, as the sequential colimit G of a. (Take for B a classifier that contains the fibres of all such G too. The old one is full in it.)
2. G is a retract of F_e, so of Hom(–, x). A retraction is a map from Ret. Restrict it to Idem: this is a coherent idempotent on Hom(–, x), so one e′ on x, since C is fully faithful.
3. G and F_{e′} are both the splitting of e′. So G ≃ F_{e′} is in Kar(C). ∎

*The universal property* ✓. For k = F_e, the slice of objects of C under k belongs to a retract of the representable of x. The limit of G over the slice of x is G(x), as that slice has a first object, so over the slice of k it is the retract of G(x) cut out by G(e). It exists as D has splittings. *Uniqueness:* for H : Kar(C) → D the comparison from H(k) to the limit of H over the slice is a retract of the comparison at x, which is invertible. So every H is the right Kan extension of its restriction. ✓ This last sentence should be in the proof.

*Against the literature.*
- *Lurie, HTT §5.1.4* (idempotent completion): the same statement. I compared this one from memory and not with the text.
- *GJF, Theorem 2.3.11 at n = 1:* objects, arrows, "has all condensates", "fully faithful" and the universal property are there. Two clauses are not stated and follow from the universal property: C → Kar(C) is an equivalence if C has the splittings, and Kar keeps products.

**K-3. The first open point for n ≥ 2 is a clause of GJF.** Given the universal property of Kar, "Fun(A, Z) has condensates when Z has" is the same as "Kar(B) × A → Kar(B × A) is inverted by maps into every such Z", and this follows from "Kar takes products to products", the fourth clause of their Theorem 2.3.11. So this point is known, at the level of rigour of that paper. The second one, that maps F_e → F_{e′} are bimodules in every dimension, is the real one. It is an Eilenberg–Watts statement for non-unital monads, as their condensation monads have no unit.

## Items

| Item | Owner |
|---|---|
| P-1, P-2: write step 4 as above | "List wanted results from the literature" |
| P-3: the universal property of C_R | the same |
| K-1, K-2: write in the two steps, and the sentence on uniqueness | the same |
| K-3: say so in the paragraph on condensations | the same |
| §1: the sentence on "the usual proof", "in the dual form", and "only if" | the same |

## Second reading: Proposition 5a, and the repairs

*The same day, after PRs 3778 and 3782.*

**P-1, P-2, K-1 and K-2 are written in as asked, and right. Proposition 5a holds.** Two additions, U-1 and U-2, make "in exactly one way" as strong as it should be. Neither changes the argument.

*Step 1* ✓.
- For z in C_R, a full sub-object of Fun(Cᵒᵖ, B), the restriction of Hom_{C_R}(–, z) to Cᵒᵖ is z itself: at c it is the object of maps F(–, c) → z, which is z(c) as z is local. *This is used for "for all z" and should be said.*
- So restriction is a map G′(z) → Hom(z, q\*G′), natural in z. At z = q y both sides are G′(q y), and the map corresponds to the identity at 1_y. So it is invertible there, and everywhere, as every z is merely some q y. ✓

*Step 2* ✓. B⁺ has to contain the fibres Hom_D(G c, d), over the groupoid Core(C) × Core(D). B is full in it. Representability in d is the existence of a first object, so it is a property. The family over C_Rᵒᵖ × D is contravariant in z and covariant in d, so H is covariant. ✓ H q ≡ G by Yoneda in d.

*Step 3* ✓ for the existence of a cell H ≡ H′ over G.

**U-1. "Local" is a property.** Step 2 needs the family Hom(z, M(d)) to be local at every z, and it is known only for z merely some q y. For a datum that is a structure this would not follow. Under the hypothesis on R it does: Z carries the datum iff its unit Z → R(Z) is invertible. If Z has the datum, 1_Z factors as Z → R(Z) → Z, and the other composite R(Z) → R(Z) agrees with 1 after the unit, so it is 1. The converse is clear. One sentence. The same argument shows that Z is local iff maps R(E) → Z and E → Z agree for all E, so **local objects are closed under limits.**

**U-2. One way, with all higher cells.** Step 3 gives a cell between two extensions. The statement wanted is that Fun(C_R, D) → Fun(C, D) is an equivalence.
1. *Points.* Run steps 1 to 3 over a base with a further factor V, a groupoid. With V the groupoid of all pairs of an H and a cell H q ≡ G, the generic pair is equal to the constant one. So V ≃ ⊤.
2. *Cells of dimension k.* Use Fun(⟦Dᵏ⟧, D) in place of D. Its homs are finite limits of homs of D, so they are local by U-1. By (cells) this is enough.

*Test cases.* R the truncation to sets: C_R is the homotopy category, and functors to a category with set homs factor through it uniquely. R = |–| on an object with ω-categories as homs: C_R is the (∞,1)-category with all cells above dimension 1 inverted. Both are right.

So D31 for n ≥ 2 has what it needs from here. What is left there is the point on bimodules.

| Item | Owner |
|---|---|
| U-1, U-2, and the sentence in step 1: write in | "List wanted results from the literature" |
