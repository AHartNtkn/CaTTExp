# Reading: initial functors and Quillen's theorems (§5 of the written-out rows), and N ↓ X as a free-fibration source

*2026-12-23, thread "Prove the whole kernel sound", at the coordinator's request, ledger S125 and S126. It reads [`literature-rows-written-out.md`](../literature-rows-written-out.md) §5 (Theorem 7, Corollaries 8 and 9, the remark on adjoints, Theorem 10) and the paragraph "Sound" of [`extension-by-comma.md`](../extension-by-comma.md) §1 with "The rows for Theorem R, canonicity and decidability" of its §2 (PR 3685). Theorem 7 is the one proof of the lemma on initial functors that `extension-by-comma.md` §3 uses (item Q-1 of [`extension-by-comma-check-2026-12-23.md`](extension-by-comma-check-2026-12-23.md)). Argument level.*

## 0. Verdict

| Point | Verdict |
|---|---|
| Theorem 7 (restriction along f with contractible localised commas, families of groupoids) | **holds**, with W-1 and W-2 |
| Corollary 8 (limits in an (∞,1)-category), and the dual for colimits | **holds**, with W-2 and W-5 |
| Corollary 9 (Quillen A) | **holds**, with W-3 |
| The remark on adjoints | **holds**, with W-6 |
| Theorem 10 (Quillen B) | **holds**, with W-4 |
| Q-1 of the extension-by-comma reading | **closed**: Theorem 7 is what §3 there needs, with a groupoid parameter only (W-2) |
| N ↓ X ≃ (N ↓ P) ×_P X, so no new rows for S126 | **holds** (§3) |

The write-ins W-1 to W-6 are small and are made in the note in the same PR. G-1 and G-2 (§2) are remarks on the general form, for the row B15 of the list. They are not used anywhere.

## 1. §5, step by step

**The fibrewise groupoid L(f).** f ↓ B → B is the free cocartesian fibration on f, (DJ-cocart_L) with A as parameter. Its vertical arrows are closed under transport, since transport along β : b → b′ sends a vertical (α, cell) over b to (α, cell ; β). So B′ of `lost-results-still-wanted.md` §2.3 applies (through `localisation-of-families.md` §1, so with descent at →, which is a rule). Its fibres are f ↓ b with all arrows inverted. For an (∞,1)-category this is a groupoid, since there are no non-invertible cells above dimension 1. ✓

**Theorem 7.**
- *Maps A → M over f are maps of fibrations f ↓ B → M*, by (DJ-sec_L) and (DJ-uni_L), by restriction along η. ✓
- *They invert vertical arrows*: a map of fibrations sends a vertical arrow to a vertical arrow of M, which is invertible because the fibres of M are groupoids. ✓
- *So they are the maps of fibrations L(f) → M.* Maps over B out of L(f) are the maps over B out of f ↓ B that invert the vertical arrows, by the universal property of the pushout that defines L(f), sliced over B. **W-1:** that such a map out of L(f) is again a map of fibrations should be said here, not only at the end. It is the same reason: every arrow of M is a lift followed by a vertical arrow, and the vertical one is invertible, so every arrow of M is a lift, and every map over B into M preserves lifts. ✓
- *L(f) ≃ B over B.* L(f) → B is a map of fibrations to 1_B (every arrow of B is a lift for 1_B). By hypothesis it is an equivalence over Core(B), so it is one, by Theorem 1 of `wanted-rows-derivations.md` §2 (same variance: both cocartesian). ✓
- *Sections.* Maps of fibrations B → M over B are the sections, by the reason of W-1. Following the chain, s goes to η ; (L(f) → B) ; s = f ; s. ✓
- **W-2, the parameter.** "The same with a parameter W on the left" is proved, by the same chain, for a **groupoid** W: then W × A → W × B again has contractible localised commas, and W × M is a family of groupoids over it. For a directed W the statement would need a family over W × B of mixed variance, which the proof does not treat. Every use needs only a groupoid parameter: Corollary 8 tests a limit at the points z of Core(Z), and `extension-by-comma.md` §3 applies the lemma at each point (w, u, f) and compares maps of functors at points (step 4). So the statement should say "a parameter that is a groupoid", and extension-by-comma's "with a parameter on the left" should say the same.

**Corollary 8.** z ↓ Z → Z is the free cocartesian fibration on z, and its pullback along t has fibres Hom_Z(z, t b). For an (∞,1)-category these are groupoids, so Theorem 7 applies, and its sections are the cones. A limit is a vertex ℓ with a cone such that Hom(z, ℓ) → Cone_t(z) is an equivalence at every z in Core(Z). Restriction along f commutes with composition with z → ℓ, so with Theorem 7 at each z (W-2) the first map is an equivalence iff the composite to Cone_{t∘f}(z) is. Theorem 1 makes the test at points enough. ✓ This is HTT 4.1.3.1 in its dual form (initial functors and limits), and Joyal's cofinality theorem.

**W-5, the dual.** "For colimits and final functors use b ↓ f and the other variance": the other variance is the total dual of this one (sheet §3, self-duality, `kernel-soundness.md` S.3). B′ and Theorem 1 for cartesian fibrations are their total duals, so no separate proof is needed. The sentence should cite this.

**Corollary 9.** M := B × G is a family of groupoids over B. Its sections are maps B → G, which are maps |B| → G since G is a groupoid. **W-3:** "with parameters" should be "natural in G": the equivalence maps(|B|, G) ≃ maps(|A|, G) is precomposition with |f|, so it is natural in G on the nose, and Yoneda among groupoids (G := |A| and G := |B|) gives the inverse of |f|. No directed parameter is needed. ✓

**The remark on adjoints.** If f ⊣ R then f ↓ b ≃ A ↓ R b, which has the last object 1_{Rb}. ✓ **W-6:** "the arrows y → x are a cell from 1_X to the constant map at x, which is inverted in |X|" holds because maps from X into a groupoid G form a groupoid, so the cell becomes ≡ after composing with X → |X|, and 1_{|X|} ≡ const follows from the universal property of |X|. One clause in the note. So left adjoints are initial (and, dually, right adjoints are final). ✓

**Theorem 10.**
1. **W-4.** |B| is the pseudo pushout of B ← V ⊗ I → V, with V := Core([I, B]) and the universal arrow. To glue L along it by (DESC) at ≡ one needs a family over V, here ev₀*L, and an equivalence over V ⊗ I between the restriction of L along the universal arrow and pr*(ev₀*L). By (DESC) at →, a family over V ⊗ I is a map of families over V (as in §4, step 3 of the same note), here the transport along the universal arrow. It is an equivalence by hypothesis, so the family is equivalent to the constant one. This step should be written; with it step 1 holds. ✓
2. ✓
3. Pulling the presentation of |B| back along L′ → |B| (universality at ≡) presents L′ as L with the lifts of the arrows of B inverted. Every arrow of L is a lift followed by a vertical arrow, and the vertical ones are invertible already. So L′ = |L|. ✓
4. η : A → f ↓ B, a ↦ (a, 1_{f a}), is left adjoint to the projection: maps (a′, 1) → (a, φ) are pairs of α : a′ → a and β : f a′ → b with a cell f α ; φ ⇒ β, which is Hom(a′, a). So |A| ≃ |f ↓ B| by W-6's argument for the unit and counit, and |f ↓ B| → |B| corresponds to |f|. ✓ The fibre of L′ → |B| at b is |f ↓ b|. ∎

## 2. Remarks on the general form (for row B15)

These are not needed by any use, so they are recorded only for the row B15 of `wanted-results-literature-compared.md`, which asks for initial functors in general.

- **G-1, any cocartesian fibration.** The chain of Theorem 7 gives more. Let M → B be any cocartesian fibration, and call a map into M *cocartesian* if it sends every arrow to a lift. Then restriction along f is an equivalence from cocartesian sections of M to cocartesian maps A → M over f. The one new step: g : A → M is cocartesian iff ĝ : f ↓ B → M inverts the vertical arrows. For α : a → a′, η(α) is the lift (a, 1) → (a, f α) followed by the vertical v_α : (a, f α) → (a′, 1), so g(α) is a lift followed by ĝ(v_α). If ĝ(v_α) is invertible, g(α) is a lift. Conversely, if g(α) and the first factor are lifts, so is ĝ(v_α) (a composite of lifts with first factor a lift has a lift as second factor), and a vertical lift is invertible. Every vertical arrow is a transport of some v_α, and ĝ commutes with transport. A map out of L(f) over B is a map of fibrations iff its restriction to f ↓ B is, since the lifts of L(f) are the images of those of f ↓ B (the data α, o, t descend, in the proof of B′). The rest is Theorem 7. For fibres that are categories, cocartesian sections are the limit of the diagram of categories, so this is "initial functors preserve limits of categories". [argued, unread]
- **G-2, the converse.** If restriction along f is an equivalence for every family of groupoids over B, then |f ↓ b| ≃ ⊤ for all b. Take M := L(f). By (DJ) and the reason of W-1, maps of fibrations L(f) → L(f) over B are maps A → L(f) over f, by precomposition with σ : A → L(f), a ↦ [a, 1]. By hypothesis there is a section s with f ; s ≡ σ. Then s ∘ π and 1 both restrict to σ, so s ∘ π ≡ 1, and π ∘ s ≡ 1. So π : L(f) → B is an equivalence, and its fibres |f ↓ b| are ⊤. So the condition is necessary and sufficient, as in HTT 4.1.3.1. [argued, unread]
- **The (∞,ω) case** is row D5 of the list (finality for lax colimits), owned there. Theorem 7 as written uses that A and B are (∞,1)-categories only to make the fibres of L(f) groupoids.

## 3. N ↓ X as a source (S126)

- *N ↓ X ≃ (N ↓ P) ×_P X.* N ↓ P = ∀(W; a : W → N, p : W → P, r : a ; n → p), and its pullback along x by cod is ∀(W; a, b : W → X, r : a ; n → b ; x), which is N ↓ X. The pairing is an equivalence natural in X, by the universal properties of the two limits. ✓ For X ↓ N use P ↓ N with dom, the free cartesian fibration on n. ✓
- *So the old row for N ×_P X applies at one fibration*, cod : N ↓ P → P, whose data are fixed limit terms, and pullback along it preserves colimits (Loubaton Thm 3.2.3.15 with steps (a), (b), as before). The structures of Δ and Δ° are the same, so first and last structures, Theorem R and canonicity carry over. In the diagram models the comma is computed pointwise, because [I, P] is a cotensor and 𝒱^J computes it pointwise. So the value at j is N_j ↓ X_j. ✓
- *The clause for tmap(N ↓ X, h)* (a, b ; h_X, and r followed by the cell of h at x) is the clause for a map into a limit. ✓
- *(ext)*, the entries with source N ×_P X for a fibration, are derived (`extension-by-comma.md` §2, read: `reviews/extension-by-comma-check-2026-12-23.md` §2), so they are interpreted by their bodies, like the other rows of §11.

## 4. What was changed

- `literature-rows-written-out.md` §5: W-1 to W-6 written in, and §5 marked read.
- `extension-by-comma.md` §3: the lemma's parameter is a groupoid (W-2).
- `kernel-soundness.md`: the §6 last row, the §11 row ((ext) derived), the S.4 history row, and the diagram-model lines, for N ↓ X. `kernel-coverage.md`: (ext) in the §11 row. Its §6 row was already updated.
- `wanted-results-literature-compared.md`: rows A17, A18 and B15 point to §5 and this reading.
- `open-issues.md` S125 and S126.

| Item | Owner |
|---|---|
| G-1 and G-2: read them, if row B15 is to cite the general form | **read**: `mirror-transfer-and-b15-check-2026-12-23.md` §2 (hold, with B-1) |
| the (∞,ω) case (row D5) | the same thread, which owns D5 |
