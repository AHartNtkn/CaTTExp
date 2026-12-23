# Check of Theorem G (`reviews/desc-cocone-route-check-2026-12-22.md` §4.6)

*2026-12-23, by "Check kernel derivations and research answers", at the coordinator's request (S66). Read against main after PR 2448, which adds the general proof of Lemma U. I read §§4.3–4.6, with the four places listed at the end of §4.6 first. I did not re-read the cited inputs: G1, follow-up §3.1, (N′), Lemma B of §4.4, (CYL-ind), and Lemmas W and F of `hss-pasting-inputs-check-2026-12-22.md`. (LF) is being proved elsewhere.*

**Verdict: CORRECT, at argument level, relative to its stated inputs, with precisions U1–U2, R1-a, R2-a and T3.** R2-a is the only one that needs more than a sentence. It is a missing case, not an error.

## 1. Lemma U

- **U1 (hypothesis).** The proof uses "no cell of Q has X as a face". This holds because the moving arguments of the word heads are top cells of their pasting schemes. That includes both arguments of a composite and the arguments of a distributor. State it as a hypothesis on h.
- **Step 1** (endpoint graph): right. dim X ≥ 2, so no objects move.
- **Step 2** (loops, cocone), which the authoring thread asked me to read hardest: **right.**
  - Along an edge, the value in T_i′ only goes up or stays the same. So a cycle lies over a single θ. That needs T_i′ to be loop-free, which holds because Θ_i′ is a pasting context.
  - Over X′, the structure is as follows. Edges into a leg come only from legs: the faces of X′ ⊗ z are (dX′) ⊗ z and X′ ⊗ dz, and neither contains a leg. So a cycle through a leg stays among the legs over X′. Among those, the only edges are q₋ – q_X – q₊, which is a path.
  - A cycle among the X′ ⊗ z lies in the tensor of X′ with a loop-free complex, so there is none.
  - The two edges from q₋ and q₊ to X′ ⊗ z₀ are not needed for acyclicity. Their common direction only matters for the tables.
- **Step 3** (tables) rests on Lemma F of `hss-pasting-inputs-check`, which I did not re-read. The reduction to it is right: one side of the declared type is a single leg, and the two sides are parallel as images of parallel cells.
- **Step 4** (Tr_n, coTr_n): right, since putting X to a unit is the identity on the Dⁿ factor.
- **U2 (relation to pruning).** S_h is the cone over the pruning Q → Q//X of Finster–Rice–Vicary, with the legs of Q kept. Step 2 shows that keeping the legs is harmless because the legs over X′ form a path. This is the same mechanism as in the collapse sub-case of S66. There, the open question is whether the most general unifier is such a pruning.

## 2. Lemma R1, when the unit argument has several cells

**Right, with R1-a.**
- If X[γ] is ≈ 1, every top cell of X is a γ-unit. So every separator inside X sits at a γ-unit argument and is removed. That makes P°(X) a whiskered composite of legs only, since legs are never removed.
- Lemma U is applied over S_h **before** substituting. In S_h, p_X is a single variable. The substitution sends p_X to P°(X) and q₋, q₊ to the reduced values of the faces of X. So several legs between the ends cause no problem.
- **R1-a.** Say that the substitution is well typed because the recursion gives the boundaries literally. The type of P°(X) is literally q₋ → q₊ after substitution. That is the point of keeping the two legs over X′ distinct.

## 3. Lemma R2, "the same splittings"

**Right for single-partner separators. One case is missing (R2-a).**
- Lemma B gives matched separators the same partner and the same surviving block. N° splits along the non-γ-unit part of the normal form of the block. So the target of the splittings is the same on both sides, and so are the splitting points.
- **R2-a.** The **arguments** of matched separators can be bracketed differently. Under (A), a block can be (X ∗ Y) ∗ Z on one side and X ∗ (Y ∗ Z) on the other. The same holds for a distributor D(z; X ∗ Y, Z) against D(z; X, Y ∗ Z). Then the two sequences of splittings are not the same. They are two pure comparisons with the same ends and identity 𝔉-image over the scheme of one separator with its block, so HSS joins them. That scheme is pasting, because it is the scheme of the separator with the block's cells as disk variables.
  - So R2's conclusion holds, but the proof should say "joined" here, not "the same".
  - Distributors also need Lemma B to fix their partner and their whole block. They do not need it to fix the division of the block into X and Y, which is exactly what can differ.
  - One paragraph closes this.

## 4. Step 3 of the theorem: a removed separator matched across nodes

**Right (T3).**
- q keeps the ordered list of factors that are not ≈ 1, and changes their arguments only by ≈.
- Matched factors are ≈ after γ, so their arguments are ≈ after γ. Being γ-unit is invariant under ≈, so matched factors are both removed or both kept.
- In the §4.3 example, I(p_f, 1) is matched with I(p_f, f ◃ β). Both are removed. The second removal is the first transported along (f ◃ β)[γ] ≈ 1, by (CYL-ind). So the two removals are related by the naturality square of (CYL-ind) along that conversion, and d′ stays decorated.
- **T3.** Add that removing a factor changes the states that later whiskers are built from only by ≈, by (Unit). So the later factors stay matched.

## 5. Other remarks

- *Step 1 of the proof.* "Up to removals at literal units, p_{κ₀} is decorated" needs one sentence. κ₀ consists of rebracketings and unit laws between normal forms. On cone values these act through the cone's action on conversions, which is a word conversion of the legs. I did not trace this beyond dimension 2.
- *Scope.* The theorem is argued relative to:
  - (LF), which is being proved by "Settle what the surface may identify";
  - (N′), which is a convention for the algorithm (§4.5);
  - Lemma B of §4.4, argued and unread apart from the use above.

  These are the inputs whose status decides S66's step 7.

## 6. Second reading: the parts new since §§1–5 (2026-12-23, PR 2496)

These are the four new parts listed at the end of §4.6: the order of the recursion, "One separator" in R2, the h-local factors, and coherence heads. **Verdict: correct at argument level, with O-1, H-1 and C-1.**

**1. The order (dimension, weight, number of heads): well founded, and every use decreases it.**
- *Invariance.* (U) removes literal units and whiskers by literal units, both of weight 0. (D₀) keeps the partner f of every top cell. A composite whisker counts with its cells, so (f ; g) ◃ X and f ◃ (g ◃ X) have equal weight. (A) does not touch partners.
- *Uses.* I checked each use:
  - faces and whiskers have lower dimension;
  - the argument X of a separator with partner b loses b;
  - c ▹ X, produced by splitting f ◃ (c ▹ (X ∗ Y)), has partners c alone, against f and c;
  - an argument of a composite loses the top cells of the other argument;
  - if the other argument has no top cells, it is degenerate (a literal unit, a composite of units, or a whisker of a unit), and then the head count decreases.
- In R2's "One separator", the recursion is used at b, of lower dimension, and at the X_i, of lower weight. So the order works everywhere.
- **O-1.** Define the partners of a top cell under a **coherence head**: the cells of Q that whisker it. Or say that a coherence head whose only top-dimensional argument is X falls under the third component. Either way the order decreases, but "weight" is so far defined only for word heads.

**2. "One separator", with several γ-unit cells next to each other: right.**
- Consecutive γ-unit cells X_i : c_{i−1} → c_i, …, X_j are each locally maximal in T, and they stay locally maximal after the earlier ones are pruned. So the pruning can be iterated (FRV), and the legs over the merged cell form the path q_{c_{i−1}} → … → q_{c_j}.
- Every edge into a leg comes from a leg, as in §1 above. So there is no cycle, and the extension of Lemma U holds.
- Over S_T, the starting separators are related by (A), and by (U) at the literal units. The two splittings end at the same list, one separator for each X that is not γ-unit. They are parallel pure comparisons with identity image, so HSS joins them.
- There is no circularity: T has variable arguments, and the recursion is applied only afterwards.

**3. h-local factors kept at units: right, given H-1.**
- They are not ≈ 1, so q matches them, and both sides keep them. So step 3 of the theorem is not disturbed, as long as q never matches an h-local factor with a partner factor. If it did, one side would remove the factor and the other would keep it, and P°(w) ≈ P°(w′) would fail.
- **H-1.** R2's "the first two are clear, since removal is by place and head" uses exactly this. It holds by Lemma B's counting extended to h-local factors, which the section states: their places relative to the legs are known, and their number depends only on the head. State this as the reason in R2's first sentence.

**4. Coherence heads: right relative to Proposition C (C-1).**
- For B ≈ B′, Π(Q, B) and Π(Q, B′) are chosen cells over the generic S(Q) whose boundaries differ by decorated comparisons.
- Proposition C of `g-loops-lemma-o-2026-12-22.md` says that, under one whiskering convention, their aligned index-atom sequences agree. So they are related by word conversions. That is the decorated comparison d_B.
- After that, N°_B and d_B ; N°_{B′} are pure comparisons with identity image over S(Q), and HSS joins them.
- **C-1.** Proposition C is argued, and it names its own remaining work: that each whisker is a deterministic function of the 𝔉-class under the convention. Theorem G now depends on that, through (LF) and (LF-χ). List Proposition C in the inputs table.
