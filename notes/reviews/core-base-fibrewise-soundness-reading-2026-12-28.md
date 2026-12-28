# Structures over Core(Z) are fibrewise: the soundness proofs read again (S157)

*2026-12-28, ledger S157. Thread "Prove the whole kernel sound", at the request of "Design a universe of ω-categories". It reads the repaired second form of terms of ⋆ (sheet §8, PR 4299; `structures-over-a-base.md` §4a) against the soundness proofs of the rows over ⋆.*

## Verdict

1. **The proofs used the strong condition, while the definitions they cite stated the weak one.** The proof of the Proposition in `fixed-families-by-their-form.md` §1 treats every entry of Ψ as a map over S, in both cases of (structure). With the new text the proofs hold as written. No step changes, but four citations get a sentence (§3).
2. **I found no other entry that the new text lets through and that a morphism does not preserve.** The forms I checked are in §2. One condition does the work: S is a groupoid, so the objects over S are the functors S → C, and k\* is precomposition.

## 1. Where the proofs treat the second form

Only one proof says what a term of ⋆ of the second form does. Every row over ⋆ cites it.

- **The Proposition of `fixed-families-by-their-form.md` §1**, that every fixed w is preserved along a morphism, w ≡ k ; w′ with k := S⃗(h).
  - *(structure), last:* "a map W → k\*Y′ over S is a map W → Y′ over S′, so it is a structure on W over S′. An entry with source P′ ×_{S′} W is the same as one with source k\*P′ ×_S W." This identifies each entry of Ψ with an entry of Ψ′. It holds for a map between places over the base. For an entry into S itself it fails, because k need not be monic. The example of §4a is such an entry: its cell r compares p with ! ; c in S.
  - *(structure), first:* "k\* has a right adjoint k\_\* … It lifts to structures, since every entry lies over S." This uses the strong condition by name.
  - Yet §0 of the same note defines "lies over S" as "its sources are fibre products over S". That is the weak reading, and it is the reading that the sheet's text took over.
- **Soundness of the first structure** (`structures-over-the-sort.md` §4, step 1; `kernel-soundness.md`, row of first structures over ⋆). Step 1 reads ⋆ as V and calls the result "a signature of the present §6, with base V". An entry over a base is declared over a term of the base, and a morphism preserves its cell o_d. If w is not preserved, the morphisms required are not those of a structure over V. So step 1 needs the Proposition. Smallness ("the fibre of w at a point is the same expression with the fibres of the places") needs the fibre Ψ_z. Ψ_z is defined only when Ψ is fibrewise.
- **(nat) at a cell ≡ between terms of ⋆** (`kernel-soundness.md`, row (con) at (mor); N-1 of `reviews/structures-over-the-sort-check-2026-12-27.md`). Its soundness is the Proposition. This is the place where §4a's example gives ⊤ ≡ Core(⊤ ⊔ ⊤).
- **T-1** (`reviews/structures-over-the-sort-two-bases-check-2026-12-27.md` §3) already asked for the strong condition: "every b is the projection of its arguments." So does `first-structures-restrict-over-groupoids.md`, which derives T-1 and the first case of (structure). Neither changes.
- **The canonicity note and Theorem R** reach the second form only through the Proposition and T-1. So they need nothing new.
- **The higher-cells recheck** (`cells-over-the-sort-soundness-recheck-2026-12-28.md`) does not touch the second form.

**Answer to question 1.** The proofs relied on the strong condition, and the text did not state it. Under the old text, the step that fails is the identification of entries in the (structure) cases of the Proposition. Through the Proposition, the (nat) row and step 1 fail as well. Under the new text nothing changes. The repair is the one §4a makes.

## 2. Is anything else let through?

The new text has one reading: Ψ lives in C/S, with S := Core(Z), or a fibre product of cores over Γ. S is a groupoid, so C/S ≃ Fun(S, C), and k\* : C/S′ → C/S is precomposition with k. Precomposition preserves every pointwise construction. The question is therefore whether every former that Ψ may use is computed pointwise in Fun(S, C), and whether the only data that are not pointwise are the leaves.

- **Places.**
  - K × S is constant.
  - The total object of a term of ⋆ over S is, by recursion, the family it is.
  - A carrier of Ψ is the pointwise unknown.
  - X itself is not a place, by the old condition. ✓
- **Leaves t ; G.**
  - G : Fib^v(N) over Γ: t ; G is preserved by (nat) at N.
  - G := El: t lands in X, and t ; El ≡ t ; h ; El′ ≡ k ; t′ ; El′ by (nat) at X. ✓
  - To get z ≡ c back one would need a leaf whose family is the path fibration of Core(X). Its N would then be Core(X), which is not over Γ, so it is refused.
- **Sources formed over S.**
  - Fibre products, function objects in the slice, residuals, X.N, μ and ∀ are computed pointwise in Fun(S, C), so precomposition preserves them.
  - This step uses that S is a groupoid. Over a directed S the slice is not Fun(S, C), and pullback preserves function objects only along exponentiable maps. The sheet asks for a core, so this is met. ✓
- **Disks after a source.** A disk is constant. For a carrier of Ψ over ⋆ the rule of PR 4263 applies inside Ψ unchanged: an arrow with the further input ⟦Dᵏ⁻¹⟧. ✓
- **Cells whose ends use outer entries.** An end is a map over S between places. The only outer data it can carry are terms of earlier entries into places, and these are preserved up to ≡ by (nat) at the place. The example's r is now refused, because its ends are maps into S and not into a place. ✓
- **Cells lie over the identity of the projection.** Over a groupoid this is the same as lying over some cell of type ≡. Stating it as the identity is the strict form, and it loses nothing. ✓
- **"Full" with X ×_S X.** Full is the existence of d and e (a property), formed over S, so it is pointwise. ✓
- **A first Ψ with its carrier over ⋆** (the case "One base" of §4a, `next`). By recursion, the values of Ψ's entries are fixed terms of ⋆ over the inner carrier, and the outer carrier X occurs only in leaves. The (structure), first case of the Proposition for this case is `first-structures-restrict-over-groupoids.md` §3. That proof reads each entry of k\*Ψ at s′ as the entry of Ψ at k(s′), "literally". So it needs exactly the new text. ✓
- **Variance.** Over a groupoid, ⋆⁺ and ⋆⁻ agree on families. Nothing new. ✓
- **E as a source.** E is ⊤ ↓ X, which X.N allows. A morphism acts by El ≡ h ; El′. E is not a target. ✓

I tried the example's pattern on each item: some piece of Ψ whose meaning involves equality of points of X. Every route to that equality is a map into S or into Core(X), or a family whose N is not over Γ. The new text refuses all three.

## 3. Sentences added

- `kernel-soundness.md`, row of first structures over ⋆: a bracket. "Fixed" for the second form needs Ψ to be fibrewise, as now on the sheet. The proofs used that condition. It points here.
- `kernel-soundness.md`, row (con) at (mor): a bracket. The clause for ≡ between terms of ⋆ is sound for the repaired text. Under the old text, §4a's example gives a counterexample.
- `fixed-families-by-their-form.md` §0: a bracket. "Lies over S" is read as in the proof: every entry is a map over S, and every cell lies over its identity.
- `notes/open-issues.md`, S157: the reading against the soundness proofs is done.

## Open items

None for this thread. The kernel condition in Rocq stays with "Update the Rocq kernel to the sheet", as S157 says.
