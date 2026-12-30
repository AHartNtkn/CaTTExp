# Review of PR 4614: arrows over the free arrow are given by their ends (vignette 190)

Reviewer: the thread "Review the checker's new features". Branch head 75bb17a9b, based on main 8efce36fc. The PR changes no checker code. I rebuilt the checker at main.

## Verdict

**It holds, and it can merge.**
- Every step is a checked term.
- Rocq gives no other verdict.
- On each of the three points the author asked about, the argument is right.

## 1. `sqE`: is the square that ArrUnit asks for a 2-cell where m applies?

**Yes.**
- `sqU` is one ArrUnit at `s | t, c0(d), c1(d), sqt(d)`.
- Its square entry is `gpar2(B, V, m, e0(s), e1(t), vcomp(ei(s), c1(d)), vcomp(c0(d), ei(t)), dmove(…; c, E0, E1), sqt(d))`.
- Both the moved square of c and `sqt(d)` are 2-cells over the object V, between the two composite arrows e0(s) → e1(t). This is exactly `gpar2`'s situation.
- The kernel computes the type of the entry, `dmove(…)`, and checks the term against it.
- Nothing depends on `sqt` being "the" square of d. `tot` is a coherence that `op_free_head` and the side condition accept, and `gpar2` only needs it parallel.

**Probes:**
- **P1:** with `sqt(c)` in place of `sqt(d)`, the cells are not parallel, and the checker refuses it ("cannot match").
- **P2:** with m replaced by an unrelated cell, the checker refuses it.

`sqE` uses m only, not c. That is right: the values at the ends are given, and only the square is left.

## 2. `hd`, `hdu`, `KU`: is a loop lost?

**No.** This is Hedberg's argument, done correctly.
- **The retraction.** r(d) := `c1e(…, F, G, ab2c(d))` reads only the 2-cell |d| = `ab2c(d)`.
- **`hd` proves d ≡ r(refl)⁻¹ ; r(d) for every d** by (con) on d, with G as the free end. At d = refl F the goal is refl ≡ r(refl)⁻¹ ; r(refl), which is `hd0`. The (con) is J with the motive depending on d, so this holds for all d, loops included. It does not assume that every d is refl.
- **`hdu`.** `gpar2` with m makes `ab2c(d) ≡ ab2c(d′)`. `c1q` carries that through r, and `t2c` carries it through the composite. So d ≡ d′.
- **Probe P3.** I moved the base of `hd` to `hd0(c1e(…, F, G, ab2c(d)))`, so that it reads d at the base. It is refused at the type. So the (con) really checks its base at refl.
- **`KU`** is the same argument one level up.
  - `kr` writes e ≡ au(f, …)⁻¹ ; au(g, ends of e) by (con) on e.
  - `auE` shows that au depends only on the ends `pr2(e, x₀)`, `pr2(e, x₁)`: `au0` and `au1` move the end cells, and `hdu` makes the remaining cells `hi` agree.
  - The motive of `kr` depends on e through `pr2(e, ·)` and `hic(e, ·)`, and its base is `kr0` at refl.

## 3. `SQ` and `g00`–`g11`

- **The shape.** c is read as M = `MM` out of (V, I, I). `A2` identifies M with `LL` built from N = `NN`, by ArrUnit (`A3u`) with the entries `z0`, `z1` and `mvbs`.
- **`NE`** gives N(c) ≡ N(c′) by `sqE`, from `n0` and `n1`, which are the ends of N moved along the cells of `dl`.
- **The corners.** `g0`/`g1` move LL back to s and t. Then `g00`–`g11` compute the four corner cells `pr2(g0/g1, x₀/x₁)` as `xch2(dlift…, dlift…)` along `ggx`, from `A30`/`A31` and `AU0`/`AU1`. Each is the corner value on the LL side, so it does not depend on c. That is why `SQ` can compare them by `tr3(g.., sy3(g..))` between c and c′.
- **Comparing the end cells.** `KU` then gives the equality of the two end cells g0(c) ≡ g0(c′), using only those corner values.
- **The middle.** `ggi` and `mw0`/`mw1` carry this to the arrow in the middle, `mcomp(LL; _, _, i)`.
- I read the types of `ggx`, `xch2` and `unr`. They say what the corners need, and the kernel checks each use.

## Runs

- **Native:** all 1,552 items of 190, with its imports, are as expected (main 8efce36fc).
- **Rocq cross-check of 190** with a 300 s limit:
  - 499 accepted by both, 4 refused by both (the imported `fail` items).
  - No other verdict, and none without an answer.
  - All 52 lets are exported.
- **Probes P1–P3:** all refused.

## Open items and owners

None from this review. What the note lists as left (c and m at [⟦D¹⟧, B], then the pullback step) stays with the author thread, "Build truncation and groupoid closure constructions" (S94).
