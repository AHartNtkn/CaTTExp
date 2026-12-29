# Reading of the repair of S165 (the type of h_r at a cut entry)

*2026-12-29, "Check kernel derivations and decidability". An independent reading of the correction in `rules-typed-at-every-signature.md` §4.6 (commit 8ce0a9292), against the gap in [`f7-first-part-contraction.md`](f7-first-part-contraction.md). The repair writes the first part of h_r as a square of total objects and the second part as a cell over the base.*

## Verdict

**The repair holds for cells of a cone whose ends are pullbacks t ; G of families over Γ, or `itself N F`, at both variances. These are the cases of the gap write-up and of N ↓ X with P := ⋆.** One kind of end is not covered (P-1). Higher cells ≡ go through, but the text has to write them out (P-2). The extra clause of F7 for directed cells can go from the sheet, but §8a of `morphisms-by-contraction.md` has to change with it (P-3).

## The repair itself

- **The first part is a type at the cut.** At τ the cut gives m_τ : W_u(τ) → W_v(τ) and no q_τ. The first part has the type (W_u(σ) ▸ W_v(τ)):
  - (W_u(1) ◃ m_σ)⟨h⟩, with W_u(1) ◃ m_σ : W_u(σ) → W_v(σ) at 1_σ;
  - against W_u(h) ; m_τ.

  Both sides use only m_τ. It is the formula of §2 for an operation with source W_u and target W_v, and it is literally the same term in the cut and in the full telescope, which is what the gap needed.
- **(nat) allows it** when W_v(τ) is covariant. For v = t ; G with G over Γ, W_v(τ) = S(τ) ×_N G is covariant (§4.1). For `itself N F` it is the total object of F, over Γ. The source W_u(σ) is over G. W_u(h) is the map along h of §2, or of §4.3 if u = U(Ψ). The source side is fine in every case.
- **The second part.** The companion y : x ; p_v[τ] ≡ p_u[σ] ; S⃗(h) is (nat) at a type whose target is S(τ), which is covariant. At 1_σ it is q_σ with n_u(1), moved along (nat-β). The equation (θ ▹ p_v[τ]) · (W_u(h) ◃ q_τ) · n_u(h) ≡ y types: each factor ends where the next starts, up to the associativity coherence for (W_u(h) ; m_τ) ; p_v[τ], which the text should name. At 1_σ the two-entry (con) reduces it to the definition of y. Here q_τ is used, and it is available, because the second part is typed over the full entry.
- **It says the same as the old formula at a full signature.** A map into S⃗(σ) ×_{S⃗(τ)} W_v(τ) over S⃗(σ) is a map into W_v(τ) with a cell over S⃗(h), and a ≡ between two such maps is a pair of the same kind. So the old component and the pair determine each other.
- **⋆⁻.** The same with W_v and W_u exchanged. I checked the types, and nothing else changes.
- **The cells o over ⋆ (§4.1) need no repair.** Def 11 also allows cutting after the first part d̂ of o_d. Its component W(h) ; d̂_τ ≡ d̂_σ ; h_E is already a square into the covariant E, with h_E from the full entry El. No pullback of a map is formed there.

## P-1: an end of the form U(Ψ) over Core(Z), with Z a carrier

If v is U(Ψ) over Core(Z) and Z is a carrier of the cone, W_v(τ) = U(Ψ[τ]) is not a covariant expression (§4.3). Then the first part's type (W_u(σ) ▸ W_v(τ)) is not allowed by the clause for multimaps, so the claim "allowed by the clause for multimaps" fails there. The old formula does not help either. Its pullback S⃗(h) ◃ (m_τ, q_τ) uses q_τ at the cut as well, so neither form types this case.

I see three ways out, in the order I would try them.
1. **Show it does not occur.** A last signature has no El. Then the leaves of Ψ are pullbacks t ; G of families over Γ along maps out of Core(Z), and U(Ψ) is a pullback of a family over Γ. But that holds only up to ≡ (the derived cell U(Ψ_h) ≡ S(h) ; U(Ψ[τ]) of §4.3), not literally. So this needs either a rule that writes such a U(Ψ) as the pullback, or a statement that cones may only have ends of the form t ; G.
2. **Extend the clause for multimaps to targets W(τ) of a term w of ⋆ over G, with W(h) := |κ_w| followed by the projection, as §4.3 defines it.** It is sound for the reason §4.3 gives, since κ_w satisfies (c) by Lemma F. But whether it is derived from the present clause needs proving. The conjugation of Lemma 2 converts only maps that come with their cell over S⃗.
3. **Forbid cutting such a cell after its first part** (Def 11), and type its component in one piece with Lemma F. That changes the rule that every type C between families is several entries.

## P-2: cells ≡ of higher dimension

Take θ : m ≡ m′ between two cells of families, with second part (θ ▹ p_v) · q′ ≡ q (Def 14). At the cut only θ is there. The repair's sentence "A cell ≡ has the same form, with its ends in place of the two objects" is right, but it is not enough to type it.
- **First part:** a cell ≡ between cells between maps W_u(σ) → W_v(τ), moved along the first parts of the components at its two ends, as §2 does for every cell entry: (W_u(1) ◃ θ_σ)⟨h⟩ · h¹_{m′} ≡ h¹_m · (W_u(h) ◃ θ_τ). It uses θ_τ and the components of the full entries m, m′, so it is a type at the cut. The target is covariant in the same cases as above.
- **Second part:** an equation one dimension up, into S(τ). Its companion y_θ is (nat) from θ_σ's second part, and its ends are the second parts y_m, y_{m′} of the boundary. At each further level the same pattern holds: the first part is moved along the first parts of the ends, and the second part is one dimension up with the ends' companions.

So the repair extends, by induction on the dimension, with P-1 as the only exception again. The text should write the induction, at least the case of dimension 1.

## P-3: can the clause w → w′ of (nat) go?

**Yes, as far as I can see, once P-1 is settled.** It does not help P-1 in any case, since the old formula fails there for the same reason. Its uses are these.
- **The types of h_r:** with the repair they are multimap types, so the clause is no longer used.
- **Determination at cone cells:** §8a of `morphisms-by-contraction.md`, bullet "Cells of a cone that lie in ⋆" (M-2), still says that h_r has the type C = (S⃗(h) ; u[τ] → S⃗(h) ; v[τ]) and cites Lemma F at it. This has to be rewritten for the two-part form. Determination for the first part is then at a multimap type with a covariant target, step 3 of §8. For the second part it is at a type into S(τ). (c), the law for f ; g, uses W_u(f ; g) ≡ W_u(f) ; W_u(g), which is step 1 of §8.
- **What stays:** the clause w ≡ w′ and cells ≡ over it (F2). These are used by determination at El (M-1, Lemma F) and by κ_w(f ; g) (M-4). Lemma F itself can stay as a derived statement in §11.

So the sheet's sentence "C may also be a type w → w′, in the gap where cells of families stand (*Bases*), … A morphism preserves w and w′ up to ≡, so the direction of the cell does not matter" can shrink to the clause w ≡ w′, with cells ≡ over it. The F7 row of the table in §0 of the note goes with it. Part A of `conjectures/outbox/complete-rocq-formalization.md` (Def 11, the condition on C) lists w → w′, so the change has to be made there too and reported to the external team, as S152 says for changes of the sheet.
