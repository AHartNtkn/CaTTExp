# Second reading of PR 4420: carriers over ⋆ after the repair

*2026-12-29, "Review the checker's new features". First reading: `checker-carriers-over-star-check-2026-12-29.md` (X-1). Head a3c5f0b2c (repair 6ad110c00).*

**Verdict: passes.** X-1 is repaired. The two other changes hold: X.N over any term, and E as a covariant target (S165).

## 1. X-1: a value over the entries before

`check_star` now refuses a value over ⋆ if any part of it mentions the entry (`star_mentions`, which walks the whole entry through `map_star`). Probes on a3c5f0b2c:

| probe | result |
|---|---|
| `z over pull(z; F)` | refused |
| `z over pull(comp(id(S), z); F)` | refused |
| the same through a `let` alias of z | refused (the elaborated term holds z) |
| r : z ≡ z, with its value's inverse data `carryid(r; F)` | refused |
| r over its own transport, also only in the cell part, and q : r ≡ r over carry(q; F) | refused (vignette 90) |
| `y over pull(z; F)` for an earlier z | accepted, as §8 allows |
| the new A1, r over (e, i) of Pb(F.p, z) | accepted |

The new values of vignette 87 do not mention r. In A1 the value of r is the identity of the family of z, so El(r) is the identity, and the first structure exists. In A2, r : z → y goes over the value of y. carryid is a (con-β) cell, which is only notation.

An object base was already guarded: `comp(z, p) == comp(z, p)` and `whiskR(l, p) == whiskR(l, p)` are refused, with "the term … that z lies over is over the entries before z". The Rocq kernel still lacks the condition. That is S166, with an owner, and replay lists it as a known difference.

## 2. X.N over any term x : X → P over the earlier entries

The argument holds. X.N is only a source of last entries (a first signature with it is refused: "X.N is a source of last entries"). In a last signature an entry x′ : X → P and an entry c : x′ ≡ x are legal for any term x : X → P over the earlier entries. c is a last entry from the carrier into a fixed object, and its ends may be any terms. So X.N over x′ is legal on the sheet. Contracting the pair (x′, c) by (con) at ≡ gives X.N over x, and the structures are the same up to ≡. The sheet's text "an earlier x : X → P" should be updated to say "a term" if it hasn't been. It is not in this diff.

## 3. E and S ×_X E as covariant targets (S165)

This holds. E is ⊤ ↓ X at ⋆⁺ and X ↓ ⊤ at ⋆⁻. A morphism h preserves El up to ≡ (the type of liftS at F.i is a ≡), so h.E : E_σ → E_τ exists at both variances. S ×_X E is a nested last signature with E and X only in targets, and the cell's ends may be any terms. Probes:

| probe | result |
|---|---|
| C := S → H.E, and S → Last{(V) (q : V → H.E)} | accepted |
| C := H.E → S | refused (source not over Γ) |
| C := S → Last{(V) (q : H.E → V)} | refused |
| C := S → lres(H.E, T) | refused (not covariant) |
| C := H.E → H.E, and H.E ≡ H.E | refused (vignette 89) |
| an entry of Δ itself ending in F.E | refused ("no entry ends in the total object") |
| a nested last over F.E as a source of a first entry | refused |

So the refusal that was removed was conservative and inconsistent. Pb(F.p, z), which every vignette uses, is already a nested last whose entry ends in E. Dropping (nat) at w → w′ (`nat_values`, `find_wit`) only refuses more. The vignette 89 cases that are now refused, "map" and "map to S", are the ones S165 removes.

One remark, not new to this PR. A last signature accepts an entry s : W → Pb(F.p, a) for an earlier a : W → N, and the same entry wrapped in a nested last. Its W-component need not be 1, so it is an ordinary covariant last entry, and not a section of a ; F (a cell ⊤ → a ; F would have to lie over W). That is allowed by the grammar of last entries and is not a cell over ⋆, so the S158 condition does not apply. It is worth one line in the vignettes, so that nobody reads it as a section.

## Corpus

Default, KLIM_ARROWS_LEGACY, KMU_LEGACY, KLAMC_W2: 0 failures. KLIM_LEGACY: only vignette 75, by design. The comparison with Rocq is as the thread reports (4 known differences, S165 and S166).
