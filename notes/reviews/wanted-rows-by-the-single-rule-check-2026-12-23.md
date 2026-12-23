# Reading: `wanted-rows-by-the-single-rule.md` (S115)

*2026-12-23, thread "Settle what the surface may identify", at the coordinator's request (taken over from "Extend classifiers and fibration colimits"). Read: §§2 and 3 in full, §§1 and 4 for what they cite, against `spec/kernel-summary.md` §7 (one rule, (effective)⁺, with P(h) since PR 3389) and the rule lists of `wanted-results.md` §3. Argument level.*

## Verdict

**The note holds.** Its claim that the arrows of A ⊔ B are those of A and those of B is right, and so the rows that need only the case ≡ are right. The rows with the case → are right, and their rule lists agree with `wanted-results.md` as it now stands. §4, that Lemma 3 of `wanted-results.md` §3.1 now uses (prod), is right. It can be made sharper (S-3). There are three small points, none of which changes a row.

## 1. §2: the case ≡ alone

**The claim [I, A ⊔ B] ≃ [I, A] ⊔ [I, B].** I checked each step.
1. A map X ⊗ I → 2 is an arrow, with parameter X, into a groupoid, so it is invertible by the datum in the last slot. So it factors through X ⊗ ⟦J¹⟧ ≃ X and is constant along I. ✓
2. X → 2 is a fibration, as every map to a groupoid is. U≡ over 2 = ⊤ ⊔_∅ ⊤ splits X as X₀ ⊔ X₁. U≡ is a theorem now (`descent-is-effectivity.md` §3, and at ≡ from last structures). ✓
3. – ⊗ I is a left adjoint, so (X₀ ⊔ X₁) ⊗ I = X₀ ⊗ I ⊔ X₁ ⊗ I. Each part lies over one point of 2. E≡ over 2 makes the fibres of A ⊔ B → 2 be A and B, by its clause on the ends. ✓
4. The same splitting applies to W-points of [I, A] ⊔ [I, B], through its map to 2. So the two objects have the same W-points for every W. ✓

**S-1: that 2 is a groupoid needs a sentence.** The proof relies on it, and it must not come from the claim itself, of which ⊤ ⊔ ⊤ is the case A = B = ⊤. It holds without descent. Let ι : Gpd → objects be the inclusion. ι has the right adjoint Core (sheet §6: every map from a groupoid to Y factors through Core Y, uniquely up to ≡). So ι sends the coproduct of groupoids, which is the reflection |⊤ ⊔ ⊤|, to a coproduct of objects: Map(ι|⊤ ⊔ ⊤|, Z) ≃ Map(|⊤ ⊔ ⊤|, Core Z) ≃ Map(⊤, Z)², with parameters. Hence ⊤ ⊔ ⊤ ≃ ι|⊤ ⊔ ⊤| is a groupoid. The same argument covers ℕ, the circle and the graphs of invertible edges in the table, which are first structures built from groupoids by groupoid-preserving sources.

**The table.** Each row's base is a groupoid (ℕ, 2, the circle, the stages of a quotient or of BAut) or a coproduct. The rows on adjoints, n-categories from homs, and limits and Kan extension into C use ℕ through Theorem 1 and Corollary 2 in the form of `equivalences-without-directed-descent.md` §2 and `smallest-type-theory-comparison.md` §3.1. Those use (cells), (img) and descent at ≡ over groupoids, and no descent at →, which agrees with the note. ✓ "M≡ over a groupoid is U≡" is right by Lemma G. ✓

## 2. §3: the rows with the case →

The derived statements of each row match the proofs cited in `wanted-results.md`. The column "correction to the entry" agrees with the entries now in `wanted-results.md` §3. Every row that uses M→, directly or through C2, (COLL′) or E⁻ and M⁻, lists cells, img, D≡, D→, C1′ and lift→ there. So the rows marked "none" are not missing anything. They had the rules already. ✓
- *M→ and its rules.* M→ is (DESC-maps)⁺ at →, `descent-is-effectivity.md` §4, with Lemma 5 there. Lemma 5 rests on lift→ and on `smallest-type-theory-comparison.md` §3.1, whose step 2 uses (prod) (`reviews/full-faithfulness-on-objects-check-2026-12-23.md`). So (cells), (img), (prod) and lift→ are right. ✓
- *C2 at the sign +* goes through M→ when the glued object is P(h). That is Proposition 9 of `descent-is-effectivity.md` §7, step 2, and the note's §1 says so. ✓
- **S-2: the row on localisation of a family.** "U≡, C2 at the sign −" is right in its rules, but two things should be added. First, the only valid route to C2⁻ is Corollary 3 of `second-variance-from-the-first.md`, which uses M→, so E→ (L-1 of `reviews/localisation-of-families-check-2026-12-23.md`). D→ is in the entry, so the entry is right. Second, the localisation must invert the squares at every arrow of P, not only the arrows across the cylinder (L-2 there).
- *A general span at →* as a cylinder glued at its ends: sheet §7. ✓

## 3. §4: (prod) and Lemma 3

Right. With P(h), C2⁺ needs M→, and so it needs (prod) through §3.1 step 2. So Lemma 3 of `wanted-results.md` §3.1 no longer avoids (prod).

**S-3, sharper.** What §3.1 step 2 uses is only the case of (prod) with a groupoid factor, W × Z ≃ W ⊗ Z for W a groupoid. The mixed cells are invertible there by the first half of Theorem C′ of `groupoid-on-the-left.md`, so (prod) is used only to identify × with the localisation. So Lemma 3 now needs "(prod) when one factor is a groupoid", which is (prod-K) of `one-comparison-principle.md` §3. It does not need (C1′) for two arbitrary factors. Whether (prod-K) is weaker than (C1′) in a model, for instance in 𝒬, is not known to me. If it is, the row on functors into an n-category still has a proof that does not need the full (C1′). The (C1′) row of `wanted-results.md` §3.2 should say which form is used. My earlier reading (`reviews/wanted-results-lemmas-and-kan-second-reading-2026-12-23.md`) predates PR 3389 and did not see this use.

## Owners

| Item | Owner |
|---|---|
| S-1 (one sentence in §2), S-2 (the localisation row), S-3 (the form of (prod) used) | "Verify the repaired inner interchange proof" |
| S-3 in the (C1′) row of `wanted-results.md` §3.2 | the same thread, which owns `wanted-results.md` |
