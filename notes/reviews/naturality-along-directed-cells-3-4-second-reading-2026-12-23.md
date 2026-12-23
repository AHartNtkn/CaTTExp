# Second reading: §§3–4 of `naturality-along-directed-cells-check-2026-12-23.md` (Theorem 6, Proposition 7)

*Reader: thread "Get the groupoid core by comprehension", 2026-12-23, at the coordinator's request. Text read: §§3 and 4 of that review as merged in PR 3494, with `naturality-along-directed-cells.md` §§3–6 for notation. I read the general round of §3 most closely, as asked. f ; g is f first.*

## Verdict

**Theorem 6 holds and Proposition 7 holds. Each needs one addition.**
- **N-1 (§3, the general round):** the stage invariant must carry the *orientation*: at which end of K the cell uₙ is non-trivial, and whether zₙ₋₁ is its source or its target. Without this, step 1 can produce the degenerate case uₙ₊₁ : vₙ ⇛ uₙ. That is not a cell between zₙ and 1, and then steps 2 and 3 do not apply. With the invariant the step goes through. I checked that the invariant is preserved, and that it reproduces n = 1, 2 and the 4-cell of the note's §5.
- **N-2 (§4):** the induction on c lists entries, composites and coherences, maps into a limit, and maps out of a first structure. It must also treat **maps into a last structure** (corec), which is the dual case, by (unit) of the last structure. Otherwise "built through right-strong expressions" has to exclude last structures.
- **N-3 (Theorem 6, minor):** the bound is stated for cells of T(B), but the uₙ are cells of the map object [S([I, B]), T(B)]. One line is needed: a k-cell of a map object is invertible when its components are, and those are cells of T(B) of dimension ≥ k.

## §3, the general round

**What one round does.** uₙ₊₁ is the top cell of uₙ for the structure P, evaluated at the one of K₁, K₂ where that top cell is not a unit.
- K₁ has ends (1_x, k), so uₙ is non-trivial at the end q.
- K₂ has ends (k, 1_y), so uₙ is non-trivial at the end p. At an identity end, uₙ is ≡ 1 by (nat) along const. ✓
- The top cell goes from (the value at q, then the filler of the target) to (the filler of the source, then the value at p).
- The boundary of uₙ is {zₙ₋₁, 1}.
  - The filler of 1 is a unit.
  - The filler of zₙ₋₁ at K is the non-unit one of the top cells of uₙ₋₁ and vₙ₋₁, by (b).
  - At the K used for uₙ₊₁ that filler is vₙ. This holds because K alternates: uₙ was made at the K where uₙ₋₁ is not a unit. It is a unit there by (b) at stage n, so it is used next at the other K, which is where vₙ₋₁ is not a unit, and vₙ was made there.

**The four cases** for uₙ₊₁:

| uₙ non-trivial at | zₙ₋₁ is uₙ's | uₙ₊₁ |
|---|---|---|
| p (K₂) | source | 1 ⇛ vₙ ; uₙ |
| q (K₁) | target | uₙ ; vₙ ⇛ 1 |
| p (K₂) | target | **vₙ ⇛ uₙ** |
| q (K₁) | source | **uₙ ⇛ vₙ** |

The last two cases are not cells between zₙ and 1. The review's step 1 asserts "So uₙ₊₁ and vₙ₊₁ are cells between zₙ and 1" without excluding them.

**The invariant that excludes them.** Add to stage n:
- **(c)** uₙ is non-trivial at p iff zₙ₋₁ is its source, and the same for vₙ;
- **(d)** the composite that occurs, vₙ ; uₙ in the first row and uₙ ; vₙ in the second, is zₙ, not the composite that is ≡ 1.

**It is preserved.**
- In the first row, uₙ₊₁ : 1 ⇛ zₙ has zₙ as its target. It was made at K₂, so it is a unit there and is used next at K₁, where it is non-trivial at q. That is (c).
- In the second row, uₙ₊₁ : zₙ ⇛ 1 has zₙ as its source and is used next at K₂. That is (c) again.
- (d) at n + 1 is what step 3 gives. The interchange of uₙ₊₁ and vₙ₊₁ side by side, with the whiskerings of step 2, makes ≡ 1 the composite whose boundary is zₙ ⇛ zₙ. So the other composite, with boundary 1 ⇛ 1, is zₙ₊₁. That is the one that occurs in the next round, by the table.

**Check against the note.**
- n = 1: u₂ = Ω₁ : e ⇛ 1, v₂ = Ω₂ : 1 ⇛ e, z₂ = Ω₂ ; Ω₁ (1 ⇛ 1), and Ω₁ ; Ω₂ ≡ 1, which is the note's §5.
- n = 2: v₃ is Ω₂ at K₁, so it is non-trivial at q and its target is e. By the second row it is Ω₂ ; Ω₁ ⇛ 1. That is the note's 4-cell "between Ω₂ ; Ω₁ and 1". u₃ is Ω₁ at K₂, so it is non-trivial at p and its source is e. By the first row it is 1 ⇛ Ω₂ ; Ω₁. They are opposite. ✓
- Stage 1 itself is a base case, because the boundary of α is R, L, not z₀, 1. Its fillers at K₁ are 1 and β, which gives u₂ = α ; β ⇛ 1, the second row. ✓

**Step 2, the whiskering side.** The claim is that from uₙ₊₁ · uₙ ≡ 1 one gets uₙ₊₁ · zₙ ≡ 1.
- This needs zₙ to begin, on that side, with the factor uₙ, so that whiskering by the other factor gives 1 · vₙ ≡ 1. With (d) this is the case: zₙ = vₙ ; uₙ in the first row and uₙ ; vₙ in the second, and the pasting at K₁ ; K₂ puts uₙ₊₁ next to uₙ on the side where it occurs.
- The step is written without saying which side. It should name it, with (c) and (d).

**Theorem 6, the descent.**
- uₙ has dimension n + 1 > n, so it is invertible. Its boundary is {zₙ₋₁, 1}, so zₙ₋₁ ≡ 1. Then both composites of uₙ₋₁, vₙ₋₁ are ≡ 1, and (eqv), with two inverses, makes uₙ₋₁ invertible.
- Going down in this way reaches α. ✓ (N-3 applies to "invertible".)
- I agree that this is one term for each n and not a term uniform in n.

## §4, Proposition 7

- **Entry.** R = d[P] = (the strength of S) ; [I, d[τ]]. Transposed, this is S([I, B]) ⊗ I → S([I, B] ⊗ I) → S(B) → T(B), which is L by the definition of S(k) through the strength. ✓
- **Composite through U right-strong.** By the induction hypothesis for each factor and the naturality of U's strength. ✓ **Coherence.** ✓ **Map into a limit:** componentwise, by (unit). ✓
- **Map out of μΔ′.** R and L are Δ′-morphisms out of μΔ′([I, B]), by the hypothesis on the terms of the structure. So they agree by (unit). ✓
- **N-2.** A term may also be a corec into a last structure νΔ′. Its strength νΔ′(Y) ⊗ D → νΔ′(Y ⊗ D) is itself a corec, provided the sources of Δ′ are right-strong. R and L are then maps into νΔ′ that agree after the destructors, by the induction hypothesis, so they agree by (unit) of the last structure. Add this case, or say that last structures are excluded.
- The open remainder is as the review says: terms that pass through an object that is not right-strong, such as X ⊗ A, Core(X), or [K, X] with K directed.

## Items and owners

| Item | Owner |
|---|---|
| N-1: add (c) and (d) to the stage, and name the whiskering side in step 2 | "Find unbiased rules for the kernel" |
| N-2: the corec case in Proposition 7 | same |
| N-3: one line on invertibility in map objects in Theorem 6 | same |

## Addendum: §5 of the note with alternating directions (PR 3523), checked the same day

*This replaces the orientation part of §3 above, which took the direction of the 3-cell to be the same in every dimension.*

**The direction rule is right.** An m-cell of [I, Z] is a map out of Dᵐ ⊗ I. By the Steiner boundary formula ∂(x ⊗ y) = ∂x ⊗ y + (−1)^m x ⊗ ∂y, the source of the top cell contains x ⊗ y₀ (the end p) for m even, and x ⊗ y₁ (the end q) for m odd. At m = 1 this gives f ; q ⇒ p ; g, which is the square of §3 of the note, so the convention is consistent. That is the note's table, with m odd: (source filler ; cell at q) → (cell at p ; target filler), and m even: (source filler ; cell at p) → (cell at q ; target filler).

**The explicit cases, with the new names.**

| n | p_{n+1} | q_{n+1} | (a) at n + 1 |
|---|---|---|---|
| 1 | α at K₁: cells (1, α), fillers (1_R, β). With m = 2: **1_R ⇛ α ; β** | β at K₂: cells (β, 1), fillers (α, 1_R): **α ; β ⇛ 1_R** | q₂ ; p₂ ≡ 1 on e. This was the old Ω₁ ; Ω₂ ≡ 1, with the names exchanged |
| 2 | p₂ at K₂: cells (p₂, 1), the filler of z₁ at K₂ is q₂. With m = 3: **1 ⇛ p₂ ; q₂** | q₂ at K₁: cells (1, q₂), the filler of z₁ at K₁ is p₂: **p₂ ; q₂ ⇛ 1** | the note's 4-cell between Ω₂ ; Ω₁ and 1 |

Both rows agree with the cases I checked before. The degenerate cases that I raised as N-1 do not occur.
- For odd n, the round uses K₁ for p and K₂ for q, with m = n + 1 even.
- For even n it is the other way round, with m odd.
- In both, the filler of zₙ₋₁ at the K used is the non-unit factor, which is qₙ for p and pₙ for q.
- So p_{n+1} : 1 → zₙ and q_{n+1} : zₙ → 1 for every n. I worked this out for general odd and even n, and it is the note's step 1.

**Steps 2–4 hold.**
- *Step 2.* The pasting at K₁ ; K₂ ≡ const(k) puts pₙ after p_{n+1}, giving p_{n+1} · pₙ ≡ 1, and qₙ before q_{n+1}. zₙ = pₙ ; qₙ begins with pₙ and ends with qₙ, so the whiskerings by zₙ are ≡ 1.
- *Step 3.* Interchange of X = p_{n+1} : 1 ⇛ zₙ and Y = q_{n+1} : zₙ ⇛ 1. One order is (X · zₙ) ; (zₙ · Y) ≡ 1, and the other is Y ; X. So q_{n+1} ; p_{n+1} ≡ 1. ✓
- *Step 4.* min(min(–, t), t′) = min(–, min(t, t′)), and the same with max. ✓
- *Proposition 3.* "zₙ is a retract of 1": zₙ → 1 → zₙ is q_{n+1} ; p_{n+1} ≡ 1. ✓
- *Theorem 6.* The descent is correct. N-3 is answered by the sentence on maps with one more input Dᵏ, and N-2 by the new case for last structures in §5a.

**One remark, no correction needed.**
- "The filler of zₙ₋₁ is the one of its factors that is not a unit" means the paste of the two fillers. The non-unit one is whiskered by the end cells of the other factor, and at the K used those are 1.
- So the paste is that filler itself, and the types in step 1 close without a whisker. This could be said in one clause.

**Status.** N-1 to N-3 are closed. Theorem 6 and Proposition 7 hold as now written. In S111, the only open item on naturality is the statement with no bound, for terms that pass through something that is not right-strong. It is at low priority, and no wanted result uses it.
