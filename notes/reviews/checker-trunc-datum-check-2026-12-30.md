# Review of PR 4583: `Trunc(C, n)` is the sheet's datum (s_C, ε_C)

Reviewed 2026-12-30 at head f6bec0d54. **Verdict: holds.** There are three minor points, none blocking.

## The types match the sheet (§9)

| entry | sheet | `trunc_s_ty` / `trunc_e_ty` |
|---|---|---|
| s_C, n = −2 | ⊤ → C | `ctr_ty(C)` |
| s_C, n = −1 | P₁(C) → C | `map_ty(P₁, C)` |
| s_C, n = 0 | P₂(C) → C₀C = C | `map_ty(P₂, C)` |
| ε_C, n = −2 | s_C ∘ ! ≡ 1_C | comp(!, s) ≡ id(C), and `comp` is diagrammatic |
| ε_C, n ≥ −1 | δ_n ∘ s_C ≡ 1 | comp(s, δ_n) ≡ id(P_{n+2}) |

For n ≥ 1, C_mC = [⟦Dᵐ⟧, C] is not built, and the PR refuses that case.

δ_n is a lift into the cone P_{n+2}(C):
- at n = −1 it has legs (1_C, 1_C), that is x ↦ (x, x);
- at n = 0 it has legs (1_C, 1_C) and, as its two cell entries, the coherence 1_C → 1_C ; 1_C. In P₂'s encoding, where cell entries go to leg ; θ with θ = id(C), that is the identity cell, x ↦ (1_x, 1_x).

The entry is the unique coherence of its type, so δ₀ is exactly the sheet's map, not a choice.

## The filler is built from the entries, β, η and coherences only

**n = −2.** The chain is u₀ ⇒ u₀;1 ⇒ u₀ ◃ |ε⁻¹| ⇒ (u₀;!);s ⇒ η ▹ s (both ways, through the one map P₁(C) → ⊤) ⇒ v₀ ◃ |ε| ⇒ v₀. The centre is s_C itself.

**n = −1.** The chain is u₀ ⇒ |ε⁻¹| ▹ u₀ ⇒ s ◃ |β₁| ⇒ s ◃ |β₂⁻¹| ⇒ |ε| ▹ v₀ ⇒ v₀. Here β_j : δ;π_j ≡ 1_C is the cone's β at the legs (1_C, 1_C).

The re-bracketing steps are single coherence heads (`tglue`). No witness atom and no label goes in, and `trunc_witness` re-checks the result against `fill_ty`.

The n = −2 datum serves n = −1 through `fill_from_datum` at m = −2 over P₁, as on the sheet. Implicit `{t : Trunc(C, n)}` parameters are filled only from a variable's entries at the same level (`trunc_datum_of`).

## Verdicts and the second check

I compared every numbered vignette, main's checker at 3c322276f on its files against the PR on its files.

- The PR's own changes are confined to 22 and 41:

| item | change |
|---|---|
| 22:40, the filler is invertible | FAILED → ok |
| 22:25, 52, 53, 72 and 41:23, 31 | ok → FAILED: the n = 0 filler, which needs β of P₂ at arrow entries |
| 22:55 | ok → FAILED: the step from n′ < n |
| 41:39, 41, 42, 44 | ok → FAILED: T-lim, since a limit has no datum yet |

- That is 11 newly refused items, not 12 as the PR says, and all 11 are named in S94.
- Files ≥ 100 are unchanged.
- Four further differences, 04:38, 09:24, 75:84 and vignette 181, come from PR 4582 on main, which the branch does not yet contain (minor 3).

Rocq cross-check of 22 and 41 on the PR head:
- 1,009 items accepted by both and 1 refused by both, with 0 other verdicts;
- 21 of 21 lets exported;
- 22:40 is exported and accepted.

## Minor

1. The doc of `Checker::trunc_fill` still describes it as the filler entry of a datum. It is now a cache of the derived filler, so the doc should say so.
2. The PR body says 12 items are newly refused; the comparison gives 11.
3. The branch is behind main by PR 4582, which also touches the checker. Merge main in, then run 22, 41 and 04, 09, 75, 181 again before merging.
