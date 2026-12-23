# Second reading: Lemmas 1–3 of the wanted results, and the pointwise Kan extension

*2026-12-23, thread "Settle what the surface may identify", at the coordinator's request. Read against `spec/kernel-summary.md` as of today. Read: `wanted-results.md` §3.1 (Lemmas 1, 2, 3, the merged versions) and `pointwise-kan-extension.md` (§§0–6, with §4 on lax transformations and §5 on S113). §4 of `reviews/wanted-results-last-rows-check-2026-12-23.md` is replaced by the Kan note and was not read again. Argument level.*

## Verdict

| Item | Verdict |
|---|---|
| Lemma 1, entries of type ≡, A\C | **holds** |
| Lemma 1, entries of type → ([I, C]) | **the proof uses S113.** The statement holds by a different proof (R1 below) |
| Lemma 1, homs | holds **given S113**, in the form "arrows of Hom objects are 2-cells", which the ledger lists under S113 |
| Lemma 2, with (C1′) | **holds**. It uses Lemma 1 only for A\C |
| Lemma 3, without (C1′) | **holds, with points L3-1 to L3-3.** Through step 1 it rests on ⟦Dʲ⁺¹⟧ ≃ (⟦Dʲ⟧ ⊗ I)/ends, so on S113, as Theorem 2 of `one-comparison-principle.md` already does |
| Kan note, Theorem A | **holds** given that the three comma projections are fibrations (the note's open input) |
| Kan note, Theorem B | **holds** under the same hypothesis, with point K-2 |
| Kan note, Theorem C and the counterexample | **hold** |
| Kan note, §5 on S113 | **right**, with one addition (K-3) |

So the claim of `wanted-results.md` §3.2 that (C1′) is needed for only one row is right **given S113**. Without S113, Lemma 3 has a gap at step 1, and then the second row also uses (C1′). The row in §3.2 should say "the second keeps a longer proof, which waits on S113".

## 1. Lemma 1

**≡ entries and A\C.** Both sides of δ_n are cotensors [L, –] whose W-points are W ⊗ L → C, and A ⊗ (W ⊗ L) = (A ⊗ W) ⊗ L. ✓

**→ entries.** The proof speaks of the "top generators" of a map ⟦Dⁿ⟧ ⊗ I → C and of "the top generator of φ" for φ : ⟦Dⁿ⁺¹⟧ ⊗ I → C. To say that such a map is given by its generators is to read ⟦Dⁿ⟧ ⊗ ⟦D¹⟧ as ⟦Dⁿ ⊗ D¹⟧, the Gray cylinder with generators e₀, e₁, e₀₁. That is the comparison of spec §8.0 item 3 (iv), open (ledger S113). At n = 0 it is exactly the lax square.

**R1, a repair without S113.** [I, C] is C/I, since its W-points are W ⊗ I → C. An (n+1)-cell of C/I over W is a multimap (W, ⟦Dⁿ⁺¹⟧, I ▸ C), with a shape input of level n + 1 in the middle gap and a free shape on its right. (T-fill) at a shape input in any gap (spec ch. 8, "Use at a gap"; admissible for free shapes on the right of the slot) gives fillers for every parallel pair at level ≥ n + 1. That is δ_n invertible for C/I. This is the item "closure of `trunc n` under residuals" that the kernel summary §11 already lists as derived. `derived-rules.toml` does not list (T-fill) at a gap as using the shape-pair row. Its levels ≥ n + 2 are the sketch of ch. 9 (S74), the same as for C itself. *Suggested text:* "Entries of type →: [I, C] = C/I, and `trunc n` is closed under residuals (sheet §11, (T-fill) at a shape input)."

At n = −1 the proof is right as written: [I, –] preserves the product C × C.

**Homs.** For n ≥ 1 the proof identifies δ_{n−1} of Hom_C(x, y) with the part of δ_n over (x, y). That is the statement that the j-cells of Hom_C(x, y) are the (j+1)-cells of C between x and y, which the ledger (S113, "arrows of Hom objects as 2-cells") lists as waiting on S113. The step at n = 0 does not need it. So this part holds given S113, and the table row should say so.

## 2. Lemma 2

Right.
- *Monic.* (C1′) makes A × W the localisation of A ⊗ W at the mixed cells. Restriction along a localisation is monic, naturally in W. So Fun(A, C) → A\C is monic. ✓
- *A monic into an n-category.* P_{n+2}(–) is a limit, so P_{n+2}(M) → P_{n+2}(N) is monic. A path in N between images of points of M lifts uniquely. That gives a section of δ_n, and its retraction is the source map. ✓ At n = −1: ✓.
- Lemma 1 is used only for A\C, which holds without S113.
- *Remark on S.* Right. The inverse of a mixed cell into S, with the parameter on the right, is Corollary B of `groupoid-on-the-right.md` and not the datum of S. This corrects the first version.

## 3. Lemma 3

The argument is right. I checked each step against the cited results.
- *Step 1.* (C2) applies to X × K → K because it is a fibration: it is the pullback of X → ⊤, and every map to ⊤ is a fibration (sheet §5). (C2) gives X × (K ⊗ I) = (X × K) ⊗ I with the squares of arrows of X inverted. With P(X, K) ≃ X × K this is P(X, K ⊗ I), since – ⊗ I preserves the localisation in its left factor (it is a left adjoint). Both sides preserve pushouts: P(X, –) because X ⊗ – has the right adjoint X\– and the localisation is a colimit; X × – because it has the right adjoint Fun(X, –). Neither (C2) (`universality-new-kernel.md` §2) nor Theorem 1 of `product-comparison.md` uses (C1′). ✓
- *Step 2.* V ⊗ K ≃ V × K uses only the first half of Theorem C′ of `groupoid-on-the-left.md` (mixed cells with a groupoid on the left are invertible, from its datum), and then step 1 for P(V, K). The second half of C′ uses (C1′) and is not needed. ✓
- *Step 3.* Maps (A × V) ⊗ K → C are maps K → (A × V)\C, and those with invertible mixed cells are a monic part, natural in K, because they are the image of the maps (A × V) × K → C. δ_n of (A × V)\C is invertible by Lemma 1 for A\C. The equivalence sends the part into the part, since (1_x, 1_x) is a restriction of x. Every pair in the part is joined to such a pair in the whole, and a monic part contains every path between its points. So the equivalence restricts to the parts. ✓

**Points.**
- **L3-1, the empty shape.** The shapes L include ∂Dⁿ⁺¹ and the pair of parallel cells, and at n = −1 the pair ⊤ ⊔ ⊤. They are built by pushouts from ∅, not from ⊤ alone. Add ∅ to step 1: P(X, ∅) = ∅, and X × ∅ ≃ ∅ because X × – has a right adjoint (§3.3 of the list).
- **L3-2, the points of Cell.** The points of Cell(–) over a groupoid V are pairs q : V → ℕ, D ×_ℕ V → –, not V ⊗ ⟦Dʲ⟧. Pass from one to the other as in step 3 of Theorem 2 of `one-comparison-principle.md`: D ×_ℕ V is the summand of V ⊗ D over the diagonal, and both sides preserve coproducts. One sentence.
- **L3-3, the rules.** "with (cells) and descent" leaves out (img), (gen) and (COLL′), which (C2) and Theorem 1 of `product-comparison.md` use. And step 1 uses that ⟦Dʲ⁺¹⟧ is ⟦Dʲ⟧ ⊗ I with its ends collapsed, to reach the disks from ⊤ by – ⊗ I and pushouts. Theorem 2 step 1 uses the same fact. By the ledger it is a case of S113 ("⟦D²⟧ as a lax pushout", "arrows of Hom objects as 2-cells"). So Lemma 3 holds given S113 in this form. I see no way around it: (cells) tests on disks, so the comparison is needed at disks.

## 4. The pointwise Kan extension (`pointwise-kan-extension.md`)

I read everything assuming that C ↓ C → C, E = f ↓ B → B and M → B × C are fibrations of the stated variances (§5 there, the open input).

**Point 1 of the note's list: M is a family of both variances.** An arrow of M over (v : b → b′, w : c → c′) is a map out of E ×_B ⟦D¹⟧. E is cocartesian over B, so by (DESC) at → this is the cograph of v_* : E_b → E_{b′}. Such a map is a cocone at b, a cocone at b′, and a directed cell from w ∘ m_b to m_{b′} ∘ v_*. That is an arrow in the fibre M_b(c′) from w_* m_b to v^* m_{b′}. So arrows over (v, w) are the fibre arrows between the transports, which is the universal property of a two-sided fibration. The mark is kept: v_* maps ρ to ρ, and w does not change along ρ. ✓ That the inverse data of □ are legal entries is right: □ is the interchanger of m with the vertical cell ρ ×_B W, a coherence over earlier entries, and Q ×_B W is linear.

**Point 2: Theorem A step 1 with W not a groupoid.** By Corollary 2, x and x′ lie over a groupoid V, and W → V is any map. A W-family of arrows of Rep is a map W ⊗ I → Rep. W ⊗ I is the lax pushout of W with itself (sheet §7), so the two pulled-back families over W ⊗ I are, by (DESC) at → with sign −, the triples (c′ ↓ C, c ↓ C, w^*) and (M_{b′}, M_b, v^*). An equivalence between them that extends θ and θ′ is, by (DESC-maps), a cell of type ≡ in the square. The lifts of v are then the fibre at θ⁻¹ v^* θ′ of w ↦ w^*, and v^* preserves transport in C because the two actions on M commute. Yoneda with the parameter W, with directed squares at the arrows of W on both sides, makes w ↦ w^* an equivalence. ✓ The note should cite the form of Yoneda it uses. Yoneda rests on the same open input, §5 there.

**Point 3: Theorem B, step 2 of the universal property.** Right, with K-2.
- **K-2, the square of U.** "The square of m at v is the square of x at v composed with U_b" leaves out the square of U itself at the cocartesian arrows. The step is right because that square is invertible, which the paragraph "L and u" shows: θ is a map of families over B × C, so it preserves the fibre part of arrows over v, and the arrow of L ↓ C given by 1_L at v has an identity as its fibre part. Step 2 should cite that paragraph, and that paragraph should give this reason. As written, "the equation … that says that L(v) corresponds to v^*" reads as a ≡ between cocones. It is a ≡ between cocones, but what is needed is that this ≡ is the square of U, and that is the reason just given.
- The square of x at v is read as a 2-cell in Hom_C(L b, e b′) through the fibration L ↓ C → B, whose transport is precomposition with L(v). So step 2 builds no square either, and is covered by the open input. Composition with U_b is an equivalence L b ↓ C ≃ M_b over C at every parameter, so it reflects invertible arrows of the fibres. ✓

**Step 3 of Theorem B.** The identification of cells m with maps h : E → d ↓ e over A × B, and of the transport-preserving ones with maps A → d ↓ e over f, is Yoneda for the free fibration f ↓ B. The projection to A is kept: pr and pr_A ∘ h are both transport-preserving maps E → A × B over B that agree on s, so they agree. The factorisation s(t) = ρ ∘ (cocartesian), and the fact that a general ρ is a transport of one at v = 1, give y pseudo iff m pseudo at ρ. ✓

**Point 4: Theorem C and the counterexample.** Theorem C: the proof of B goes through with ρ only over Σ, since Q_Σ = Σ ×_A E is again a fibration over B and the transports of the ρ over Σ stay over Σ. ✓ Σ empty gives the known fact that lax colimits over the comma give {pseudo L → e} ≃ {lax d → e f}. The counterexample in Cat: with e₀ = ⊤ and e₁ = [1], and the value chosen so that the comparison is from an initial or to a terminal object, there is exactly one lax cell for each g : L₁ → [1]. So L₁ has one functor to [1], so it is empty, and so is L₀. Then the lax cells L → e are ⊤ for every e, against e₀ = [1]. ✓

**K-3, §5 on S113.** Right that no proof builds a square from a directed 2-cell. One addition: the word "pseudo" in Theorems B and C must mean "its squares are invertible as cells in a gap" (the mix of spec ch. 8), which needs no S113. The sheet's other form, "y ⊗ t invertible for every y" (§11), uses the shape-pair row (`derived-rules.toml`, "pseudo cells"). With that reading, "Nat is the object of pseudo cells" would depend on S113 in its strong form. One sentence in §0 fixes it.

## 5. What to change, and owners

| Change | Where | Owner |
|---|---|---|
| Lemma 1, → entries: replace the generator argument by R1 | `wanted-results.md` §3.1 | "Verify the repaired inner interchange proof" |
| Lemma 1, homs: "given S113" | same | same |
| Lemma 3: L3-1, L3-2, the rules of L3-3, and "given S113" | same, and the (C1′) row of §3.2 and finding 2 | same |
| Kan note: K-2, K-3, and cite the form of Yoneda in Theorem A step 1 | `pointwise-kan-extension.md` | "Find unbiased rules for the kernel" |
| S113: add "Lemma 3 of `wanted-results.md` §3.1 (through the collapse ⟦Dʲ⟧ ⊗ I → ⟦Dʲ⁺¹⟧) and Lemma 1 for homs" to its list of uses | `open-issues.md` | this thread, done in this PR |
