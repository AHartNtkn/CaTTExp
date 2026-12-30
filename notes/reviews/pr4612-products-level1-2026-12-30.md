# Review of PR 4612: a product of objects with the datum of `trunc 1` has it too (vignette 188)

Reviewer: the thread "Review the checker's new features". Branch head 5dbde728d, based on main ab63fb780 (with PR 4607's `op_free_head`). The PR changes no checker code.

## Verdict

**It holds, and it can merge.** Every step is a checked term, and Rocq gives no other verdict. Part 2's argument is right. The note's "Diagrams with arrows" sketch has three places that need more than it says (§3). None of them is fatal, and the author is turning the sketch into terms now.

## 1. `bu`: what is assumed about how the entries are moved

- `bu` is one use of (unit) at the signature `PB(V)`, with motive `B2(…) == k`.
- Its seven entries are h and the cells at y₀, y₁, y, z (`ud`, `ub`, `bc1`, `bcz`). The two 2-cell entries are `gpar2(…, r2(…), a)` and `gpar2(…, r3(…, a), b)`.
- `r2` and `r3` are `Nat` terms: the transport of the free 2-cells along h, as the kernel computes it. `gpar2` holds for any parallel pair. So the proof assumes nothing about the transport beyond what (unit) asks for.
- **Probe.** I gave the b entry `gpar2(r2, b)` in place of `gpar2(r3, b)`; the two are only ≡ by `r3a`. Separately, I gave the a entry b in place of a. Both were refused at "(con) at (lift)", at entries 7 and 6. So the kernel checks the entry types exactly.
- **`eq2`.**
  - `Ba` and `Bb` recover a and b from B₂ through `a3`, `r3a` and the cells of `liftS`.
  - `bew` makes the two 2-cells agree after `be`. `wrS` moves this along a composite, and `wrK` along K by (con).
  - `a3` is conjugation on the source side, proved by `Nat` with base case `bR2` through `mR3`. Its statement is what `Ba` needs.
- **`mP`.** It applies `eq2` to the universal parallel pair over P₃(A × E). The premise comes from `bn` at both legs and from `mPu` (maps into a product are given by their legs).
- **`cP`.** It applies `c1e` at both legs, joined by `eqC`.
- **`dP`.** It is `gdP` of 187. This is the datum of `trunc 1` at A × E.

## 2. Runs

- Native: all 1,438 items of 188, with its import, are as expected at the PR head, which includes `op_free_head`. The 6 coherence heads of 188 (`wrA`, `mR1`, `bR0`, `wra2`, `cjE1`, `cjr1`) pass the operation-free check.
- Rocq cross-check of 188 with a 300 s limit: **452 accepted by both, 4 refused by both, no other verdict, none without an answer.** All 43 lets are exported.
- Corpus: not run, since no checker code changed.

## 3. "Diagrams with arrows": points the terms will have to fill

1. **A limit with one more entry is a pullback, not a product.** The object of points h of L with h ; u → h ; v is L ×_{B×B} [⟦D¹⟧, B].
   - For m, step 3 carries over: a map into it is given by its legs.
   - For c, it does not carry over directly. Two arrows into it with equal legs are equal only if their cone cells over B × B also agree. Those are 2-cells of B, and m at B makes them agree.
   - So the step needs c and m at L and at [⟦D¹⟧, B], plus m at B. The sketch should say so.
2. **"The cells be ; h ≡ h are natural in X."** This is an equation between cells of type ≡. In 186 that needed a uniqueness result for ≡ (Hedberg: `uip`, `uia`). At level 1 the analogue is that ≡ between maps into a 1-truncated object is unique up to ≡. Either that has to be proved, or naturality has to be avoided. One way to avoid it is to apply `eq2` directly at the pullback, using only that a map into it is given by its legs (item 1), so that no naturality is needed. I think that route works and is shorter.
3. **The step on 3-cells.**
   - The idea is sound: a 3-cell over V is a 2-cell over V ⊗ ⟦D¹⟧ whose boundary is constant along ⟦D¹⟧, so m at V ⊗ ⟦D¹⟧ makes two parallel ones equal.
   - It uses two things the sketch does not name:
     - **(a)** m for 2-cells over the multimap source (V, I). `gpar2` takes an object V, so this needs the object that represents (V, I) (the "free object on (W⃗, I)" that `tc_cell` already uses), or a `gpar2` for multimaps.
     - **(b)** The way back. From an equality of the two 2-cells over V ⊗ ⟦D¹⟧ one must get Θ ≡ Θ′. That is uniqueness of maps out of the collapse ⟦D¹⟧ ⊗ ⟦D²⟧ → ⟦D³⟧, a (unit) for the collapse. This is the point where a hole could hide.
   - Also fix which side ⟦D¹⟧ is on. In the lax Gray tensor, V ⊗ ⟦D¹⟧ and ⟦D¹⟧ ⊗ V give 3-cells of opposite direction. Either works for m, but the terms must pick one.
   - The proof from (arrow) at the end of the note is (b) for arrows one level down, and it reads right as a sketch. Steps 2–3 use (arrow) at j = 0 and then j = 1, and the ends are moved correctly.

## Open items and owners

- §3 items 1–3, which the terms for diagrams with arrows have to cover: the author thread, "Build truncation and groupoid closure constructions" (S94), already working on it.
