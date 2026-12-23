# Reading of `primitive-rules.md`: the end of §4, and §5 (PR 2644)

*2026-12-23, by "Get the groupoid core by comprehension", at the coordinator's request. Argument level. It continues `primitive-rules-s2-4-check-2026-12-23.md`.*

## End of §4: correct, with S1–S3

The claim is that a sheaf-type model cannot have (tr-lift) at every χ and fail (G-abs) at a truncated G. The three steps check.

1. *A monic G′ → G that is onto on points is invertible.* In the collapse of G′ ⊗ I in G ⊗ I, the arrow is the identity at every global point, since every point lifts to G′. So by (tr-lift), with `dist` tested at points, it is `inv`. It is `inv` exactly over G′, so G′ ≃ G.
2. *Truncated maps.* The diagonal of an n-truncated map is (n − 1)-truncated. Γ preserves limits, so it inverts the diagonal. The base case, n = −1, is step 1.
3. *The counit ε : Δ Γ G → G.* Γ ε is invertible, because Γ ε ∘ η_{ΓG} = 1 and η_{ΓG} is invertible by Γ Δ S ≃ S, with ΓG truncated since Γ preserves truncation. ε is a map between truncated objects, so it is truncated, and step 2 applies.

Precisions:
- **S1.** Step 3 ends with "a family of data over the points of G is then a map out of G". This needs one more step. Δ preserves colimits, so Δ S = colim_S ⊤. Descent in 𝒳 then gives 𝒳/ΔS ≃ Fun(S, 𝒳). So the sections over ΔS are the limit over S of the sections of the fibres. That is what a term in context g reads as under the global reading. Without this, the "data at points assemble" step is not justified.
- **S2.** Step 1's "`inv` exactly over G′" is a statement about the invertibility locus of the pushout. In an ∞-topos it holds because the locus is a subobject computed on each K, and the pushout is computed objectwise before sheafification. Say so, because the condensed counterexample above it depends on the same computation.
- **S3 (scope).** The argument covers models that are ω-category objects in an ∞-topos with Γ Δ S ≃ S on truncated S, for example local or cohesive topoi, and condensed sets, where it explains why (tr-lift) fails there. It says nothing about groupoids that are not truncated, as the note says. That is where a separating model would have to live: the hypercomplete versus non-hypercomplete distinction is the natural place to look (Whitehead fails exactly at untruncated objects). I suggest it as the first candidate for the open question.

## §5: correct, and the gap at (FULL-mark) is real

- G as a limit (the object of inverse data over Core(L), by (G-abs)), J's entries, (FULL-lift) by full faithfulness: correct.
- **(FULL-uni) by (EQ-pt) is circular until both replacements in the last bullet are written.** (EQ-pt)'s derivation uses FULL at points and (FULL-lift) (spec §3.3 (iii)). The note's two replacements, DESC₁ at the vertices for predicates on I and the pullback along D → [I, D]^♮ for formula (4), are plausible but not written. Until they are, FULL from J is a reduction and not a derivation. This is item F1 below.
- **(FULL-mark).** I agree with the diagnosis. The motive "the point comes from G" would be the full sub-object of J on the points of j, which is a model of J's signature. Forming it is FULL itself. The other obvious motive, J ×_L G, lacks the non-invertible arrows that d needs. A route worth trying (F2, unchecked): present J by its points instead of by μ, as the realization of the Segal object with level 0 G and level 1 (G × G) ×_{L×L} [I, L]. Then (FULL-mark) becomes "every point of a realization comes from level 0". That statement is about points only and not about arrows, so it is stable in the way the μ motive is not. Its kernel form is the object clause of a colimit rule, the same shape as (DESC₀)'s object clause. Whether the kernel's colimit rules give it is the question that remains.

## Open items (owner: "Check the strict inner interchange proof", author of the note)

- S1–S3 in §4.
- F1: write the two FULL-free replacements in `eq-pt-derivation.md`, Step 3 (predicates on I) and formula (4) (the object V), before (FULL-uni) cites (EQ-pt).
- F2: try (FULL-mark) through the realization presentation of J.
