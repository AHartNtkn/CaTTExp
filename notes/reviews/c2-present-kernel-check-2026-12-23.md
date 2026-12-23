# Check of (C2) in the present kernel, and of its use in the translation of descent

*2026-12-23, "Check the strict inner interchange proof", at the coordinator's request (ledger S109). Read: `universality-new-kernel.md` §2, with §§2–4 of the proof it points to (`conjectures/answered/universality-from-descent-kernel-2026-12-23.md`, "K"), `alpha-lift-cocartesian.md` (N3), `collage-equivalence-new-kernel.md` (N2), and `descent-forms-translation.md` §1. Sheet after PR 3267. Argument level. I did not write (C2). I wrote a part of N2's twin, `descent-and-what-it-gives.md` §6.*

## 0. Verdict

- **(C2) holds in the present kernel, with one lemma missing in the text.** The lemma is supplied (§2).
- **The translation uses (C2) correctly**, and nothing in it is circular (§3).
- **There is a shorter proof of what the translation needs**, `universal-from-descent.md`. It gives (universal) at → directly, with (C2) and the collage lemma as corollaries. It is mine and unread.

## 1. The steps of §2 against the sheet

| Step | Finding |
|---|---|
| 1. The ends of B ⊗ I are B and B | ✓ (DESC) at v = −, and freeness of the comma |
| 2, 3. The crossings of B ⊗ I | The result is right. **The gluing over the inverted 2-cells is not covered as written** (§2) |
| 4. Splitting a crossing | ✓ N3. Its proof reads a 2-cell of the comma through ⟦D²⟧ ⊗ I with collapsed ends. That was open under S113, and (lift) at arrows gives it now |
| 5. Lemma N replaced | ✓ N_λ(z) is α applied to a cell of p ↓ X whose ends are invertible and whose filler is N_u(z). A cell of a comma is invertible iff its ends and filler are, now by (lift) and (unit) at arrows |
| 5. The map out of P | ✓ through (COLL′), which needs (E′) and (img). (E′) comes from (cells) |
| 5. The pushout M and uniqueness | ✓ |
| Commas and base changes are fibrations | used throughout. It was open under S113 and is now `fibrations-from-cells.md` |

So before PR 3267 (C2) was not proved in the kernel. It depends on the new clause.

## 2. The missing lemma

K computes the crossings of a collage K(H) by gluing a family over it. K(H) has 2-cells that are inverted, along Q ⊗ ⟦D²⟧ → Q ⊗ I. The descent rule of that time had data for a marked 2-cell in the index. The present (DESC) glues along one arrow or one cell of type ≡. So one needs:

> A fibration over Q ⊗ ⟦D²⟧ whose cell between the two transports is invertible is pulled back from Q ⊗ I.

The check H5 of the homs note proves this for *maps* between fibrations that are already pulled back, and not for the fibrations themselves. `universality-new-kernel.md` §2 says "its gluing is (DESC-lax)", which hides the step.

*It is true and derivable:* Lemma 2 of `universal-from-descent.md`. Its proof needs the arrows of Q ⊗ I. To avoid a circle these must be computed without the lemma, and Lemma 1 there does so.

## 3. The use in the translation

- *The statement fits.* L(t) inverts the square of m at the universal vertical arrow of E₀, which is the family N_θ(d) of (C2). So (C2) says that L(1) is the pullback cylinder, and with the collage lemma L(t) → E is invertible. The map is the right one, by S-1 of §5.1.
- *(effective).* L(h) ≃ L(tr_c) ≃ F over S. A fibration structure moves along this. An arrow m(e, –) goes to a lift followed by ζ, so the comparison tr_c ⇒ h is invertible. ✓
- *No circle.* (C2), (COLL′) and §5.1 use (DESC) and (DESC-maps), and none uses (universal) or (effective).
- *The other variance.* It is the image under the duality. All inputs have both forms. ✓
- *Which kernel.* The note says that both kernels contain a term for min. More is needed on the side of K₁: ⟦D²⟧ as a quotient of I ⊗ I, that is (lift) and (unit) at arrows. That is now in K₀, so nothing changes, but the note should name it.

I did not read §3 of the translation (canonicity), which has a reader.

## 4. Items

| Item | Owner |
|---|---|
| A reading of `universal-from-descent.md`. With it the direction from the old form to the new one is complete | reader requested from the coordinator |
| `descent-forms-translation.md`: name (lift) at arrows as part of K₀, and cite the direct proof once it is read | "Make the kernel uniform in CaTT style" |
| `universality-new-kernel.md` §2: point to the lemma | done here |
