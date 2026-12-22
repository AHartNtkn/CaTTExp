# What the surface may identify over two-tier L (ledger S65, S66(b), S66(c))

*Thread "Settle what the surface may identify" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbQpdxb1pAjK3B63fgAfH4sN`), owner of S65 and S66(b), (c) since 2026-12-16. External routes: `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md` (S65, and S66(b) as its Q1) and `archive/conjectures/answered/semistrict-surface-heads-2026-12-22.md` (S66(c)). Earlier in-house work: `wide-au-surface.md` (S66(b)), `two-tier-redecisions.md` §1.2 (S65), `r222-full-kernel.md` (S66(c)).*

## 0. Summary

| Point | Status |
|---|---|
| Lemma 1: ≈_{A,U,I⁺} (wide clause (i)) ⊆ ≡_𝔉, hence ≈ʷ_{A,U} ⊆ ≡_𝔉 and ≈ʳ_{A,U} ⊆ ≡_𝔉 | proved (§1) |
| Theorem 2 (a): the fully strict surface ≡_𝔉 over two-tier L is conservative at Γ through type dimension n (elaboration sense) ⟺ identity-image EL holds at Γ for terms of dimension < n | proved from Corollary 3.4 of `surface-conservativity.md`, given Lemma 1.3 there (proved on paper for two-tier L, `reviews/strict-surface-two-tier-2026-12-16.md` R2, R4) and Theorem 1 of `lax-sc-completeness.md` (independently checked) |
| Theorem 2 (b): **in every finite context, ≡_𝔉 is conservative for cells of dimension ≤ 3** | from (a) and the universal ELid₀₋₂ (r2 Part IV of the Gray relative-coherence answer, verified at argument level) |
| Theorem 2 (c): **≡_𝔉 is conservative at Γ in every dimension ⟺ η_Γ ∈ W_O** (Γ homotopical for L); sufficient: Γ finite globular, Γ a one-cut strong-Steiner computad, relative cylinders and cocones over single-suspension bases | from (a), Theorem C, and r1 Part IV / Thm 6.6, r2 Parts III and XV (verified, partly at structure level) |
| Corollary 3: S65 (≈_{A,U,I⁺}) and S66(b) (≈ʷ_{A,U}) **hold for cells of dimension ≤ 3 in every finite context, and in every dimension at every homotopical context** | from Lemma 1 and Theorem 2 by downward closure |
| What is left of S65 and S66(b) | cells of dimension ≥ 4 in non-homotopical contexts (η_Γ ∉ W_O), where ≡_𝔉 itself can fail (suspended Eckmann–Hilton) but the binary relations may not | open; outbox prompt updated (§4) |
| S66(c) | unchanged by this note; in-house steps listed in §5 | open |

None of the results in this note is new mathematics beyond Lemma 1. The point is a link nobody had made: the Gray relative-coherence answers of 2026-12-14 (posed for S37(e′), cocones) settle most of S65 and S66(b) through the reduction of `surface-conservativity.md` §3.

## 1. The relations are inside image equality

Notation as in the S65 prompt. Two-tier L has the variable-form coherence case (spec ch. 2). 𝔉(Γ) is the free strict Gray-enriched category on Γ; ⟦t⟧ the image of a term. ≡_𝔉 is image equality (`surface-conservativity.md` §1.2). ≈_S has clause (i) for words over a pasting context Δ equal in the free S-algebra (the wide form: types need not be syntactically equal) and clause (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for such pairs whose coherence is accepted; it is closed under congruence and under **well-typed** substitution (Γ ⊢ σ : Δ). Closure under arbitrary raw substitutions would be wrong: it gives 1_q ≈ 1_z for distinct objects (`reviews/strict-surface-two-tier-2026-12-16.md` R1). I⁺ is the whiskering form of interchange along j-cells with j ≥ 1.

**Lemma 1.** On surface-typed terms, ≈_{A,U,I⁺} ⊆ ≡_𝔉. Hence ≈ʷ_{A,U} = ≈_{A,U} ⊆ ≡_𝔉 and ≈ʳ_{A,U} ⊆ ≡_𝔉.

*Proof.*
- *Clause (i).* 𝔉(Δ) is an algebra for the laws A, U and I⁺ in the sense of the words: whiskering at cut 0 is enriched composition with a 1-cell, which is strictly associative and unital; composites and whiskerings at a cut j ≥ 1 take place inside one hom 𝔉(Δ)(aᵢ, aⱼ) = ν(K), a strict ω-category, at its cut j − 1, where associativity, units and every interchange law hold. The image of words is a homomorphism from the free algebra of words (images are computed compositionally, `spec/02` §2.1). So words equal in the free {A, U, I⁺}-algebra have equal images. Interchange at cut 0 (I₀) is the only law that fails in 𝔉, and it is not in the set.
- *Clause (ii).* If coh_{Δ, w → w′} is accepted and ⟦w⟧ = ⟦w′⟧, its image is an identity: in the coherence case by definition, and in the operation case because it is the total cell τ_Δ with ∂⁻τ_Δ = ∂⁺τ_Δ, and the homs of 𝔉(Δ) are ν of strongly loop-free Steiner complexes, which have no non-identity endo-cells (`lax-sc-completeness.md` §2). The image of 1_{w[σ]} is an identity too, and images commute with substitution.
- *Closure.* Image equality with a junk value is not literally a congruence on raw terms, but the relation R of `reviews/strict-surface-two-tier-2026-12-16.md` R2 (equal partial values under every valuation into every strict Gray-enriched category) is a raw congruence, stable under well-typed substitution, and equal to ≡_𝔉 on typed terms. (i) and (ii) are typed pairs with equal images, so they lie in R, hence so does the least such relation; on typed terms that is ≡_𝔉. ∎

**Downward closure.** The surface (§1.2 there) reads the side condition off images, independently of ≈, and ≈ enters only through (conv). On surface-typed heads this agrees with the syntactic Var-form used by CaTT_G + ≈_S (Lemma R4 of the review: Var = projected support for surface-typed terms). So for ≈ ⊆ ≈′, every ≈-surface derivation is a ≈′-surface derivation, and inhabitation conservativity (Definition 2.1) of ≈′ at Γ implies that of ≈ at Γ. Elaboration conservativity does not transfer this way (t′ ≈′ t need not give t′ ≈ t).

## 2. Image equality over two-tier L

Write ELid_k(Γ) for: any two parallel L-terms of dimension k over Γ with equal 𝔉-images are joined, in both directions, by L-terms whose images are identities. This is EL(k) of `surface-conservativity.md` Definition 2.3 for ≈ = ≡_𝔉, and ELid_k of the Gray relative-coherence answers. The dimension of a type is the dimension of the terms it classifies (a type t → u with t, u of dimension n − 1 has dimension n).

**Theorem 2.** Two-tier L, variable form; ≈ = ≡_𝔉 (formally the relation R of the review's R2, equal to ≡_𝔉 on typed terms). "Conservative" is the elaboration sense, Definition 2.2 of `surface-conservativity.md`; for the inhabitation sense the ⇐ directions hold. Uses Lemma 1.3 of `surface-conservativity.md` ((E) and (SC), proved on paper for two-tier L in `reviews/strict-surface-two-tier-2026-12-16.md` R2 and R4, using `lax-sc-completeness.md` Lemma 4.2).
- **(a)** For every finite Γ and n: the surface is conservative at Γ through dimension n ⟺ ELid_k(Γ) for every k < n.
- **(b)** For every finite Γ: the surface is conservative at Γ through dimension 3.
- **(c)** For every finite Γ: the surface is conservative at Γ in every dimension ⟺ ELid(Γ) in every dimension ⟺ η_Γ ∈ W_O, where η_Γ : A_Γ → R𝔉(Γ) is the strictification unit of the free L-algebra and W_O the homwise Fujii–Hoshino–Maehara weak equivalences fixing objects. This holds in particular when:
  - every variable of Γ has variables as source and target (finite globular contexts, loops allowed);
  - Γ is a strong-Steiner computad obtained from a directed graph by adding generators across one directed cut (composite attaching boundaries allowed);
  - Γ is the cocone or a relative n-cylinder context over a single-suspension base ΣΘ, any n (arbitrary weak attaching terms with the stipulated full Gray atomic boundaries for the a-to-X generators, standard b-to-X parameter family; r2 Part XV).

*Proof.*
- (a) is Corollary 3.4 of `surface-conservativity.md` for two-tier L and ≡_𝔉. Its hypotheses: (E) and (SC) are Lemma 1.3; (Inv), (Dim) and (W) hold for image equality (§3.2 there; whiskering heads over linear trees are operation-case coherences in two-tier L, and 𝔉 is strictly unital; Agda over the whiskering interface, `Surface/WhiskerGray`, `Surface/ImageGray`); the side condition forces dim Δ ≤ dim A (§3.4 there); and EL(k) holds at every pasting context for every k, by Theorem 1 (FULL) of `lax-sc-completeness.md` for the variable form (independently checked, `archive/reviews/lax-sc-theorem1-2026-12-16.md`).
- (b): ELid₀, ELid₁ and ELid₂ hold in every finite L-context (`conjectures/answered/gray-catt-relative-coherence-steiner-r2-2026-12-14.md`, Part IV; verified at argument level). Apply (a) with n = 3.
- (c): the first equivalence is (a) for all n. The second is r2 Part III (for every finite context, ELid in every dimension ⟺ FULL ⟺ η_Γ ∈ W_O; verified at argument level, using the rigidity of free Gray homs, Part II). The three sufficient cases are r1 Part IV (Thm 6.2, globular contexts), r1 Theorem 6.6 (one-cut extensions) and r2 Part XV (single-suspension cylinders and cocones). The verifier read r1 Parts IV and VII at the level of structure, not re-derived. The r1 EL ⇒ ELid upgrade uses its stated invertible-witness premise. ∎

**Remarks.**
1. (b) is sharp for ≡_𝔉 in the sense that no better universal bound is known: r2 Part VI shows ELid₄ fails in (x, y; f; A : 1_f → 1_f), the suspended Eckmann–Hilton context, so ≡_𝔉 is not conservative there through dimension 5. ELid₃ in every context is open; if it holds, (b) improves to dimension 4.
2. The reduction is constructive given constructive ELid witnesses: Theorem B builds the kernel term by whiskering with the EL cells. r2 Part IV is a construction for k ≤ 2; the all-dimensional results in (c) are partly existence proofs. Where only existence is known, the complete search of the insertion answer (`conjectures/answered/coherence-insertion-algorithm-2026-12-14.md` Q1) finds a witness, since image equality in 𝔉 is decidable (Steiner chain tables).
3. The round-4 context of `surface-conservativity.md` §5.1 (θ₀, θ₁ : f ; g → f ; g, Z : θ₀ → θ₁) is neither globular (θ's boundaries are composites) nor strong Steiner (θᵢ is a loop on f ; g), so (c) does not decide it; R222 covers its ≈ʳ_{A,U} gaps.

## 3. Consequences for S65 and S66(b)

**Corollary 3.** Let ≈ be ≈_{A,U,I⁺} (S65), ≈ʷ_{A,U} (S66(b)) or any relation with (E) contained in ≡_𝔉 on surface-typed terms. Then CaTT_G + ≈ is conservative (inhabitation sense, as in S65) over two-tier L
- in every finite context, for cells of dimension ≤ 3;
- in every dimension, at every Γ with η_Γ ∈ W_O, in particular at the three families of Theorem 2 (c).

*Proof.* Lemma 1, downward closure, Theorem 2. ∎

So a counterexample to S65 or S66(b), if one exists, has a type of dimension ≥ 4 over a context that is not homotopical for L. Every such context known has a loop on a composite or an identity in a boundary (the suspended scalar; the round-4 context). There the binary relations differ from ≡_𝔉: over CaTT the Eckmann–Hilton pair is not ≈_{A,U,I}-equal (round 1, weight model), and its suspension is the ≡_𝔉 failure in L. Whether ≈_{A,U,I⁺} identifies the suspended pair was the first test case of the remaining question. *Answered 2026-12-22 (§6):* for the round-1 writing of the braid, no. But a binary writing of the braid does collapse to the identity under the wide relation, so the guess that the binary relations survive there was wrong.

**For the T₁ promise** (`two-tier-redecisions.md` §1.1). Independently of R222: every gap whose two sides have equal 𝔉-images (wide associativity, units, inner interchange, and any other strict-image identity, but never a cross-object interchanger) is kernel-inhabited when the gap's type has dimension ≤ 3, in any context, and in any dimension over the contexts of Theorem 2 (c). The scope paragraph of §1.1 is updated to say so.

## 4. The outbox prompt

*(Sent and answered 2026-12-22: `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md`; follow-ups `conjectures/answered/semistrict-surface-gray-kernel-r2-2026-12-22.md`, the all-cuts follow-up was withdrawn unsent, since the project uses the immediate reading: `archive/conjectures/retired/semistrict-surface-gray-kernel-r3.md`.)* The prompt's §2 now lists Theorem 2 (b), (c) and Corollary 3 as known (stated self-contained, with the r1/r2 results as known theorems), so a researcher does not redo them. Q1 is unchanged: it was already the general statement (every finite context and dimension). The prompt now says that a counterexample must have dimension ≥ 4 and sit in a context with η_Γ ∉ W_O.

## 6. After the 2026-12-22 answers

Source: `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md` (verified at construction level the same day; independent check requested). What changes here:
- **S65 (Q1) is false for the wide relation.** For every j ≥ 1, wide ≈_{U, I_j} fails at the j-fold suspension of a globe with one scalar a : 1ₓ → 1ₓ, in type dimension j + 4. The failing type is E(a, a) → 1_{a;a} for a binary writing E of the braid. The conversion needs the wide unit law c ▷ 1 ≈ c, which is not raw-parallel. That context is not homotopical and j + 4 ≥ 5, so Corollary 3 stands.
- **Rank bound.** With least inner exchange I_j and no I₀, every wide surface is conservative through dimension j + 3 in every finite context. For the binary relations this improves Theorem 2 (b): through dimension 4 when the least cut is 1.
- **S66(b) is answered positively:** wide ≈ʷ_{A,U} is conservative in every finite context and dimension. The proof is the per-cut route of `wide-au-surface.md` §4a, repaired as §5 below asked: subdivisions are kept functorially, and no exchange is imposed.
- **Classification of the wide relation.** The maximal sets are {A, U}, {A, I_j}, and the triple-avoiding exchange sets. This holds under the surface reading of (ii) and the immediate reading of unequal-height exchange, which are the project's readings (verification section of the answered file).
- **Allowed identifications of the surface (2026-12-22).** The wide surface may identify A, U and D₀ (whiskering across an object distributes over composition, f ∗₀ (a ∗ₖ b) = (f ∗₀ a) ∗ₖ (f ∗₀ b) for k ≥ 1, and its mirror). Wide {A, U, D₀} is conservative in every finite context and dimension, at construction level (`reviews/whisker-distribution-wide-2026-12-22.md`, independently checked in `archive/reviews/whisker-distribution-check-2026-12-22.md`). Raw-parallel, it may identify every pair of kernel-typed words with literally equal types and equal 𝔉-image (≈ʳ_𝔉). Exchange inside a hom is allowed wide only up to dimension j + 3, and exchange across an object (I₀) never.
- **Raw-parallel, settled 2026-12-22:** ≈ʳ_{A,U,I⁺} (every raw-parallel set without I₀) is conservative in every finite context and dimension, by two proofs: `raw-inner-interchange-gray.md` (checked twice) and `conjectures/answered/semistrict-surface-gray-kernel-r2-2026-12-22.md` part 1. **Substitution convention:** ≈_S is closed under surface-typed substitutions (verification section there), so the kernel reading of (ii) coincides with the surface reading, and both no-unit sets fail. The one case left, the all-cuts reading for three or more cuts without A, U, is not the project's reading. It is closed as not needed, and its prompt was withdrawn unsent (`archive/conjectures/retired/semistrict-surface-gray-kernel-r3.md`).

## 5. Open items owned by this thread

| Item | Next step |
|---|---|
| S65 / S66(b) beyond Corollary 3: cells of dimension ≥ 4 over non-homotopical contexts | *Superseded 2026-12-22 by §6: the wide question is answered; what remains is the raw-parallel ≈ʳ_{A,U,I⁺} and the reading variants (`conjectures/answered/semistrict-surface-gray-kernel-r2-2026-12-22.md`).* Earlier plan: (i) check whether the suspended Eckmann–Hilton pair is ≈_{A,U,I⁺}-equal (weight model of round 1 transported along Σ); (ii) ELid₃ in every finite context (would raise the universal bound to dimension 4); (iii) route 4.1 of `wide-au-surface.md` (per-rank rectification). On (iii): the coloured operad O_r of `wide-au-surface.md` §4a must be built from words over pasting arities, not over strictified lower data. With strict units in the lower data and I⁺ at rank r, operations such as a ; b and b ; a on cells with identity boundaries become equal, and the space of raw writings is the Eckmann–Hilton loop, not contractible. Its contractibility claim is also non-local when lower data identify cells across arities (the round-4 mechanism), so it needs the Gray-specific invertibility of inner squares, not F1 alone. |
| S66(c) | In-house steps (a) higher cylinder levels for DES and BREP and (c) the WST-style translation, both from `r222-full-kernel.md` §4; answered 2026-12-22 (`archive/conjectures/answered/semistrict-surface-heads-2026-12-22.md`): the prompt's (C2) was ill-typed; corrected prompt `conjectures/answered/semistrict-surface-heads-r2-2026-12-22.md` ready to send |
| Independent check of this note | **done 2026-12-16** (`reviews/strict-surface-two-tier-2026-12-16.md`, thread "Check strict surface conservativity"): conclusions hold; repairs R1 (well-typed substitution), R2 (raw congruence; Lemma 1.3 proved on paper), R3 (senses of conservativity), R4 (Lemma 4.2 for surface-typed terms) applied here |
