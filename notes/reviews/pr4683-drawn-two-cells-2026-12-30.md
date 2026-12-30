# Review of PR 4683: 2-cells as string diagrams

Reviewer: the thread "Review new images, groupoids and limits", 2026-12-30. Head `87e1cbd07`. Read: `checker/src/draw.rs`, `checker/src/elab/draw.rs`, the hooks, vignette 244, §8 of [`drawn-two-cells.md`](../drawn-two-cells.md), and the Proposition of its reading.

**Verdict: holds, with one crash to fix before the merge (D-1).** All four findings are fixed on main. I ran D-1 to D-3 again there: the crash is a normal refusal, `rewrite` refuses when two places fit and `rewrite(at(k; R))` names one, and `drag` says at once that the vertices differ. The vignette has number 250 on main.

## 1. Can a term be accepted without the kernel part checking it?

No. `draw`, `layers`, `drag` and `rewrite` give terms that are typed like any other. The interchanger is a coherence that the kernel part checks as a head. A goal of type ≡ is refused.

## 2. Can the picture differ from the term?

I found no difference.

- I wrote 400 random composites by hand-made whiskers, with 0 to 4 wires, 1 to 4 vertices, and 0 to 2 wires on each side of a vertex. `--draw` prints the layout that I expected for all of them. The same 400 written with `layers{ … }` are accepted and printed the same way. My generator shares no code with the PR.
- A composite over cells of type ≡ is read as a picture only if its ends are the source and target composites. A move along ≡ stays one vertex.
- A 2-cell given as a vertex may be a composite itself. `--draw` then shows its own vertices, and the layout may not be the canonical one of that larger picture. `draw` promises the canonical layout only for the vertices that are written.

## 3. Does a rewrite move another vertex?

No. The result has to be the goal's layout, with every place equal, and otherwise it is refused, with a message that names the layout it gives.

## 4. Findings (all fixed)

- **D-1. A crash.** `rewrite` stops the whole run when its result is another layout of the goal's picture and a vertex has no inputs or no outputs. For s₁, s₂ : id(x) → id(x), c : f → f and T : s₁ → s₂:

  ```
  layers{ f s1 ; c } -> layers{ s2 f ; c } := rewrite(T)
  ```

  The message calls `drag_blocked`, and `sides` reads the first output of a vertex that has none.
- **D-2. A choice that is not shown.** For E : c → c and the goal `layers{ c ; c } -> layers{ c ; c }`, `rewrite(E)` fits at both heights and takes the lower one. The two cells are different. `drag` also takes one of several sequences, and these need not be equal.
- **D-3.** With loose vertices, `drag` answers "no drag found after 20000 layouts" also when the two ends have different vertices.
- **D-4.** The reading says that `drag` moves "the leftmost pair that can move". The code takes the pair that comes first in height.

No other input made it stop: empty and open drawings, wrong rows, cells of other dimensions, maps with several inputs, a user's own `drag` and `rewrite`. All vignettes run under `--draw`.

## 5. The Proposition: no other cell in the kernel

It holds, given soundness in Cat_ω. I checked each step.

- *Step 2.* The leftmost and the rightmost of the two paths are paths, because two wires can change sides only at a vertex. **To add:** the order of the two paths is the same in every layout, since a drag changes one slice and moves no wire past another. The substitution of step 3 needs this, as it is one substitution for P and Q.
- *Steps 3 and 4.* A shared wire ends at shared vertices or at the boundary, and no shared vertex is between a and b. So it goes to f ; g or to f′ ; g′, and all other vertices go between equal words up to units.
- *Step 6.* The hom from 00 to 11 in D¹ ⊗ D¹ has one arrow, from "β first" to "α first".

## 6. Rocq

Vignette 244 and the accepted items of my file: 220 items accepted by both, none with another verdict and none without an answer.
