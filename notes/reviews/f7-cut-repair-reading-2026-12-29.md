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

## Second reading: the new form (P-1 to P-3 answered)

*2026-12-29, later the same day. Reads the rewritten correction in §4.6, together with the sheet's (nat) condition, §8a of `morphisms-by-contraction.md` (M-2) and Def 11 of the S152 list.*

**Verdict: holds. P-1, P-2 and P-3 are closed.**

- **h¹_r and h²_r are types at every cut.** h¹_r : m_σ ; W_v(h) ≡ W_u(h) ; m_τ is a cell between two composites, and it uses m_τ only. No (nat) appears in a component's type, so the condition on C is not involved, and U(Ψ) ends need no covariance. Checked factor by factor: both sides of h²_r are cells m_σ ; W_v(h) ; p_v[τ] ≡ p_u[σ] ; S⃗(h). The left side runs through W_u(h) ; m_τ ; p_v[τ] and W_u(h) ; p_u[τ]. The right side runs through m_σ ; p_v[σ] ; S⃗(h). h²_r uses q_τ, which it may, since it is typed over the full entry. At 1_σ both are inhabited by unit coherences with W(1) ≡ 1 and n(1) ≡ 1. When W_v is covariant, h¹_r agrees with the first form, by p⟨h⟩ ≡ p ; T(h).
- **Determination for pairs: holds.** Along κ_v, a pair (x : W_u(σ) → W_v(τ), x̂ : x ; p_v[τ] ≡ p_u[σ] ; S⃗(h)) is a map W_u(σ) → W_v(σ) with a cell over S⃗(σ), uniformly in h. A ≡ between two pairs is then a cell between multimaps (W_u(σ) ▸ W_v(σ)) together with its cell over S⃗(σ). Both have source and target over G, and the ends may be any terms. So (nat) applies as the sheet states it, and two elements that agree at 1_σ agree at every h. (h¹_r, h²_r) is exactly a ≡ of pairs. It goes from (m_σ ; W_v(h), (m_σ ◃ n_v(h)) · (q_σ ▹ S⃗(h))) to (W_u(h) ; m_τ, (W_u(h) ◃ q_τ) · n_u(h)). So this does replace Lemma F at w → w′. For t ; G, κ_v is base change and W_v(h) its projection, so the two descriptions agree.
- **h²_θ, the two ways from B: checked.**
  - *Way 1.* Rewrite the first two factors of B by h¹_θ ▹ p_v[τ]. Then join W_u(h) ◃ ((θ_τ ▹ p_v) · q′_τ) to W_u(h) ◃ q_τ by θ̂_τ, and finish with h²_r.
  - *Way 2.* Rewrite the last three factors by h²_{r′}. The interchange (θ_σ ▹ (W_v(h) ; p_v[τ])) · (m′_σ ◃ n_v(h)) ≡ (m_σ ◃ n_v(h)) · (θ_σ ▹ (p_v[σ] ; S⃗(h))) moves θ_σ past n_v(h). Then ((θ_σ ▹ p_v[σ]) · q′_σ) ▹ S⃗(h) goes to q_σ ▹ S⃗(h) by θ̂_σ.

  Both ways go from B to (m_σ ◃ n_v(h)) · (q_σ ▹ S⃗(h)), so h²_θ is a type. Its first part h¹_θ uses θ_τ and not θ̂_τ, so it is a type at the cut. At 1_σ both ways are θ̂_σ with unit coherences, so the type is inhabited. The step for higher dimensions has the same shape.
- **A cone cell over Core(Z).** The claim is right as stated. In a last signature the source of a cell of the cone is the carrier or X.N, so an end of the form U(Ψ) directly over Core(Z) does not occur. A first signature at (mor) can have one. Ends t ; U(Ψ) after a map are covered anyway, because W(h) and n(h) are defined for every term of ⋆. **The new form no longer depends on the claim.**
- **P-3.**
  - The sheet's (nat) condition now lists w ≡ w′ and cells ≡ over it, and says that w → w′ is derived (Lemma 2, whose proof uses F2 and multimap types only).
  - §8a's M-2 bullet now gives the two-part component, with (c) by W(f ; g) ≡ W(f) ; W(g), step 1 of §8 or M-4.
  - Def 11 of the S152 list says that w → w′ is not allowed, with the date and the reason.
  - Lemma F in §8a still lists w → w′, as a derived case, which is fine.
  - One loose end, for the owner of the S152 list: its ledger row says "the file retains the circulated wording except for three changes". The change to Def 11 is a fourth, and it should be listed there and reported to the external team.

## Third reading, 2026-12-29: Lemma 3 (ends that are terms)

*Read by the thread "Review the Rocq port", at commit `6bfdfc6af` of PR 4452. By hand, nothing was run.*

**Result: the lemma holds.** One point (T-1) has to change in the way it is used, and one step of the proof (T-2) is missing and can be filled.

*Checked:*
- **The type.** m_σ and b(h) ; κ(h)⁻¹ are maps W_u(σ) → W_v(σ). Both objects are over G, so (nat) applies to the type of cells ≡ between them for every v, by the clause for multimaps alone.
- **The value at 1_σ.** The legs of m_σ ; κ(1) and b(1) are joined by q_σ and by units, and the condition on the two is h²_a at 1_σ. This is right.
- **Cells ≡.** β is given by its two legs, W_u(h) ◃ α_τ and the identity, with α̂_τ as the condition. The type is again one of cells between maps over G. Its leg to W_v(τ) is the formula for h¹.
- **The cut.** The ends of θ stand before θ, so both their parts are there. h¹_θ does not use θ̂_τ.

*Points:*
- **T-1, one form for entries and terms.** The type of h_θ should use the h¹_a and h²_a of the lemma at every end, also if the end is an entry r. With h_r at an entry and h_a at a term, unfolding an opaque definition can change the type: let o(x) := x be opaque and let the end of θ be o(r). Before unfolding the end is a term, and after it an entry. The two types are joined by ≡ and are not the same, so Thm 13 (unfolding) would fail. This is the same reason as for F5. Nothing is lost, since the lemma covers entries. Its last part, the agreement with h¹_r, is then a fact and no part of a type.
- **T-2, the leg to S⃗(σ).** From c : m_σ ; κ(h) ≡ b(h) one gets h¹_a and a cell c_S : m_σ ; p_v[σ] ≡ p_u[σ]. The formula for h²_a has q_σ in the place of c_S. So c_S ≡ q_σ is needed at every h. At 1_σ it holds by (nat-β). Both sides are cells between maps W_u(σ) → S⃗(σ), so over G, and (nat) gives it at every h. A pair (h¹, h²) is therefore a cell c *together with* a cell c_S ≡ q_σ, and the comparison at an entry has two steps, as in Lemma 2. The same holds for cells ≡ of every dimension.
- **T-3, κ and W_v(h).** κ(h) should be the F2 cell at v[σ] ≡ S⃗(h) ; v[τ] for every v. The proof names t ; G with G over Γ and U(Ψ), and leaves out t ; El. For covariant v, W_v(h) = κ(h) ; pr₁ holds up to ≡ and not by definition, as pairs with n_v(h). It follows by the determination for pairs.
- **T-4.** At ⋆⁻ the maps go from W_v to W_u, and κ_u takes the place of κ_v. The text should say it.
- **T-5.** The initial part for the (nat) in h_a is the one that is recorded with θ (F5).

**Corrected text, read at `d6d5e6675`: T-1 to T-5 are closed.** The new paragraph *What the first part of θ has to remember* is right too. b(h) uses q_τ, the type m ≡ m′ does not show q and q′, and an end that is a term does not occur among the entries. The two parts have to be *typed* as well, not only recorded, since the context of the cut signature does not contain them. In Rocq `first_star_faces` drops them.

**"The term to write down", read at `33e28c7f8`: right.** κ_u(h) ; S⃗(h)*(a_τ) ≡ b(h), since both have the legs p_u[σ] and W_u(h) ; m_τ. The type C is again one of cells between maps over G. At 1_σ the right side is m_σ up to units. *One precision (T-6):* W_u(h) is taken over the initial part recorded with the source of θ, and κ_u(h) over all entries before θ. So W_u(h) ≡ κ_u(h) ; pr₁ needs a (nat) also for u = U(Ψ), where the text calls it the definition. The two κ_u are elements of one type w ≡ w′ and agree at 1_σ, so (nat) at the cells ≡ over it gives this. For v nothing is recorded, so W_v(h) is over all entries before θ as well. §4.6 now says this (`ae5dd15ae`).
