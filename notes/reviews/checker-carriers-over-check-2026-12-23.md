# Check of PR 3946: carriers over an object B

*2026-12-23, by "Review the checker's new features". I read the diff (three-dot against main) and ran every vignette on the PR head (all pass). I also ran 5 tests of my own, listed below.*

## Verdict: pass, no findings

### 1. "Right after X" is the right reading ✓

The sheet's "X : ⋆ over B" gives a map p : X → B. In a first signature, an entry X → B with B over Γ is not a first entry, and the sheet refuses it ("An entry p : X → A of another kind is refused").

So the only entry X → B that a first signature can hold is the one that the declaration "over B" introduces. Reading p right after X as that declaration is unambiguous. It also refuses the sheet's own counterexample, (X, z : ⊤ → X, p : X → A), as vignette 69 shows.

The rest follows the sheet:
- Once X is based, every later operation into X needs o_d immediately after it, as the sheet's "d over w stands for d and o_d".
- w is over the entries before d.
- The side is d ; p ≡ w.
- p and the o's are exempt from the first-entry check, as "the only parts of a first signature that end in an object over Γ".

Checked:
- Two carriers with only one based.
- A binary operation over B, with o_m : mcomp(p; m) ≡ mcomp(m_B; p, p).

### 2. o_r ✓

r : u → v gives r ▹ p : u ; p → v ; p, as `mcomp_canon` of (p; r), which is whiskR for unary maps. mv along o_u : u ; p ≡ w_u and o_v : v ; p ≡ w_v takes it to w_u → w_v. So o_r : mv(r ▹ p; o_u, o_v) ≡ ω is the sheet's "o_r : r ▹ p ≡ ω, moved along the cells o of u and v".

What this slice leaves out, and refuses with a clear message:
- cells whose ends are composites, which need w_u by recursion on u;
- ≡ and higher cells over B (my test).

### 3. eqv_whisk ✓

The head is over (S₀, O₀, f₀, …, Sₙ₋₁, Oₙ₋₁, fₙ₋₁, Z, u, v, t : u ≡ v) with type (f⃗ ; u) ≡ (f⃗ ; v). It is built with `mcomp_canon`, so its spelling is the same as everywhere else, and `check_head` decides it.

The order follows the input word: each slot's source, target and map, then the target Z and the cell. That is the planar order, and contracting v to u along t makes the type refl. Checked:
- vignette 69's binary ≡ entry;
- ternary m with c : m ≡ m;
- a point z with c : z ≡ z, which is the unary case at a point.

| Item | Owner |
|---|---|
| Cells over B with composite ends; ≡ and higher cells over B | "Build a runnable kernel checker and dogfood proofs" (already listed as not in this slice) |
