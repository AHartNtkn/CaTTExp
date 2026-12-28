# Reading: the total dual D with carriers over ⋆ (`duality-over-the-sort.md`, S153 (b))

*2026-12-28. Thread "Prove the whole kernel sound", at the coordinator's request. I did not write the note. I tried to break both halves: that the D-image is not derivable, and that the kernel with signed places is closed and sound. I also judge it by project standard 14. Argument level.*

## 0. Verdict

| Claim | Verdict |
|---|---|
| D sends a carrier over ⋆ to a carrier with a cartesian family, which the sheet does not have (§1 there) | **holds**. ⋆° is ⋆ with its arrows reversed, so D cannot send ⋆ to ⋆ |
| The image is not derivable for signatures full in ⋆; test case Δ_Fin (§2 there) | **the test case is wrong**: Δ_Fin's image is derivable (B-1). The claim survives in a narrower form. The image is derivable whenever the fibres of the first structure are groupoids. It is open when they are not, and the right test case is the cubes signature Δ_Q (B-2) |
| The mirror has the same problem | **yes, and the note covers it**, but this is new for `kernel-soundness.md` S.6: Theorem M's step (a) claimed that M sends every rule to a rule, and since S139 that is not shown at carriers over ⋆ (B-3). S.6 now says so |
| The kernel with signed places is closed under D and the mirror (§3 there) | **holds**. Each clause at (ε, s) goes to the same clause at (−ε, s) or (ε, s̄) |
| Soundness of the new instances by X ↦ X° (§4 there) | **holds for signatures with one sign throughout. It does not cover mixed signs** (B-4). Those are sound by the proof of S139 with one classifier per variance, which goes through |
| Canonicity (§4 there) | **argued, with the same gap for mixed signs** (B-5) |
| Standard 14 | **a better definition of a base, not an addition** (§4 below). Recommended for the sheet |

## 1. Where the image is derivable (B-1, B-2)

**B-1. Δ_Fin's image is derivable.** The note says the image needs T° and that the kernel has no opposite former. But the kernel derives the opposite in every finite dimension: C^{op k} for every object C and every external k ≥ 1, with functors and (C^{op k})^{op k} ≃ C (`opposites-and-stabilisation.md` Theorem 2, read). T, the full part of ⋆ on the finite sets, has discrete homs, so T° = T^{op 1}. The rest:
- *The family.* Over an (∞,1)-base the fibrewise opposite E^{op/T} exists (same note, "fibre by fibre, k = 1"). Applying op 1 to ∫El → T gives a cartesian family over T^{op}, by the variance clause over bases with groupoid homs, which is where it holds (O-2 of `reviews/opposites-and-stabilisation-check-2026-12-23.md`). Its fibres are the opposites of finite sets, which are the finite sets.
- *First among all models.* Let (Y, F) be a model of DΔ_Fin, with F cartesian. Every map from T^{op}, an (∞,1)-category, factors uniquely through the 1-core core₁(Y) (`signature-places.md` §3, G-2 of `k-core-by-classifier.md`). core₁(Y) has groupoid homs. So (core₁ Y)^{op} with the fibrewise opposite of F is a cocartesian family, and z and s make it a model of Δ_Fin, because op keeps ∅, ⊔ and ⊤. Initiality of T gives T → (core₁ Y)^{op}, and op 1 turns it into T^{op} → Y. op 1 is an equivalence on the spaces of structure morphisms, by the laws of the same Theorem 2.

The same proof works for every signature full in ⋆ (or over ⋆ with groupoid fibres) whose first structure has groupoid homs, that is, whose fibres are groupoids. It also works for the mirror, since reversing invertible cells of dimension ≥ 2 changes nothing up to equivalence.

**B-2. The right test case.** The route stops when the fibres are not groupoids. Then the homs of U are not groupoids, the variance clause fails (O-2), and U° would need op k for every k at once. Take
```
Δ_Q :=  ( T full in ⋆;   a : ⊤ → T over ⊤;   m : T → T over x ↦ El_x ⊗ I )
```
Its first structure is the full part of ⋆ on the cubes I^{⊗k}. Its homs Fun(I^{⊗j}, I^{⊗k}) have unbounded dimension, so T° is no finite composite of opposites. This is where the question is open, for D and for the mirror alike. The note's §5 should name Δ_Q in place of Δ_Fin. A proof of non-derivability would still need a model of the kernel in which the cocartesian base holds and the cartesian base fails at Δ_Q.

## 2. The mirror and S.6 (B-3)

`kernel-soundness.md` S.6 (a), which I wrote, lists "first and last signatures with the table of places" among the rules that M sends to rules. Since S139 a carrier may lie over ⋆ = ⋆^{+,◁}, and its mirror image is a carrier over ⋆^{+,▷}. That is not on the sheet, and by B-2 it is not known to be derived when the fibres are not groupoids. So Theorem M (the transfer of soundness, Theorem R, canonicity and decidability to the mirror side) has an unproved case at such carriers. The signed places close it: with them M sends ⋆^{ε,s} to ⋆^{ε,s̄}, which is a place of the sheet. I have added a bracket to S.6 (a).

## 3. Closure and soundness of the signed kernel (B-4, B-5)

- **Closure (§3 there).** I checked the clauses one by one. The base, the entries d over w, the arrow entries r over ω (whose direction flips with ε), (lift) and (unit) tested on ⋆^{ε,s}, the middle ⋆^{ε,s} of X.N, K = El_t, and the fixed forms (leaf), (total), (structure) each go to the same clause with the sign or the side changed. "Full in ⋆^{ε}" goes to "full in ⋆^{−ε}": the arrows of the carrier are the maps between fibres, reversed with the sign, which is the clause for r. A signature whose carriers have different signs goes to one with every sign flipped, which is again a signature of the signed kernel. The theorem holds.
- **B-4 (soundness with mixed signs).** §4 there argues by transport along X ↦ X°: the models of DΔ over ⋆⁻ are the images of the models of Δ. That covers a signature in which every carrier has the same sign, or one that is the D-image of a soundly interpreted one. D flips all signs at once, though, so a signature with one carrier over ⋆⁺ and another over ⋆⁻ is the image only of another mixed one. Its soundness needs the direct argument. That argument goes through. The proof of S139 (`structures-over-the-sort.md` §4) takes the classifier V of small families as base, and shows that the part with small fibres is closed under the entries. Use the classifier V^{ε,s} of small families of variance (ε, s) for each carrier. These exist by straightening in all four variances (Loubaton arXiv:2406.05425, which §4 there already cites). The closure step does not use the sign. The size remark (an inaccessible for `fun` with `sum`) is unchanged.
- **B-5 (canonicity).** The gluing is closed under D by the density argument with the op formula (Ara–Maltsiniotis), as S.6 (b) does with co. That covers signatures with one sign. Mixed signs need `structures-over-the-sort-canonicity.md` §3 read at the four variances, which is the same kind of check as B-4. Owner: whoever makes the sheet change.

## 4. Standard 14

- **Is it one better definition, or an addition?** It is a better definition. On the sheet "a family" already means Fib^{ε,s} with a sign and a side (spec §7, Variance and Side), and the base ⋆ is the only place where the grammar fixes the sign. That restriction was not chosen for a reason. It came from stating S139 at the cocartesian side only, and it is the earlier choice that breaks S.3 and S.6. The signed reading adds no assumption to the count of nine. The first structures stay assumption 5, read with the general notion of family (standard 4: the most general version first). It does enlarge what assumption 5 asserts, so it carries the burden of proof. It is sound (B-4) and closed (§3).
- **Does a result we want need it?**
  - *Yes, the closure that the sheet already claims.* Spec §7 says the mirror sends every rule to a rule, and S.3 says D does. Theorem M of S.6 uses this to give soundness, Theorem R, canonicity and decidability at the mirror side without a second proof. Since S139 both claims are false as stated, or at least unproved, at carriers over ⋆ with non-groupoid fibres (B-2, B-3). The signed places are the repair that keeps them. This is a repair of a stated property of the kernel. It is not a new result bought by an addition.
  - *No literature row needs it directly.* Opposites in each finite dimension are derived (D29, B29), and so is U^{op} when U has groupoid fibres (B-1). The contravariant classifier U^{op} that §4 there cites belongs to the universe line, which is not on the sheet. Algebras over a monad, and presheaves, are cartesian *families* over a carrier, and Fib⁻ already gives those. So I would not count §4 (ii) there as a reason.
- **Recommendation.** Put the signed places on the sheet, as the definition of the base ⋆ (sheet §6 "Bases") and of the places that take a family over it. Keep the derivability question open with Δ_Q as its test case. If it is derived, the signed places become notation. Until then they are the general form of a place that the sheet already has.
