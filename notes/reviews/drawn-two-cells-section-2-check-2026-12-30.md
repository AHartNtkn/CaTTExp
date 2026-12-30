# Reading of `drawn-two-cells.md` §2

*2026-12-30. Thread "Write 2-cells as string diagrams". An independent reading that tried to break Lemma 1, Proposition 2 and the paragraph "In the kernel". The test program (`checker/bench/pictures/section2.py`) shares no code with `tools/picture_layouts.py`.*

**Verdict.** Lemma 1 and Proposition 2 hold. Three small steps are left implicit (§1). The paragraph "In the kernel" was an inference. §2 proves it, given that the kernel is sound in Cat_ω (E11).

## 1. Lemma 1 and Proposition 2

**The case attacked most.** In (3), let c be left of l and r left of c, all unrelated, with the heights in the order l, c, r. The paths p_l and p_c change sides between the heights of l and r, so they meet at a vertex d between. Below or at c this gives l < c. Above c, the path that follows p_l up to d and then p_c passes l and has r on its left, against Lemma 1. The argument is complete.

**Steps to add.**

- *A layout is determined by the order of its vertices.* By induction from below: a vertex has fixed inputs and a fixed ordered list of outputs, so each slice is determined by the one before. A positive picture with a fixed boundary has no automorphism other than the identity, so different orders are different layouts, also when a 2-cell is used twice.
- *Consecutive vertices are unrelated iff they share no wire.* Then they stand on disjoint, nonempty intervals of the slice, and one is left of the other.
- *Two sequences of drags with the same ends.* The extensions of < form a convex set in the weak order of the permutations, so two shortest sequences differ by squares (two disjoint drags) and hexagons (three vertices). In a Gray-category both commute.

**The canonical layout as a rule.** "Always the rightmost vertex whose inputs are ready" gives ∂⁻. Suppose l comes before r and l is left of r, with r unrelated to l. When l is chosen, r is not ready, so some ready r′ has r′ ≤ r. If r′ were related to l, then l < r or r′ and l would not both be ready. So r′ is unrelated to l, and it is right of l, because a path through r′ and r has l on one side only. That contradicts the choice of l.

**Test.** Random positive pictures with 2 to 7 vertices and at most 400 layouts each: about 355,000 pictures, 874,000 unrelated pairs. No counterexample to Lemma 1, to the three parts of Proposition 2, or to the construction of §2 below.

## 2. There is no other cell in the kernel

**Proposition.** Let P and Q be layouts of one positive picture, over the context whose variables are its regions, wires and vertices. If inv(Q) ⊄ inv(P), no kernel term has the type P → Q, provided the kernel is sound in Cat_ω.

*Proof.*

1. By Proposition 2 there is an unrelated pair a, b, with a left of b, where a comes first in P and b comes first in Q.
2. Take a path p through a and a path q through b, from the bottom to the top. Replace them by the leftmost and the rightmost of the two at each height. By Lemma 1 the first still passes a and the second still passes b. Now p is never right of q. This order is the same in every layout, by the third part of Lemma 1, so P and Q are sent to G by one substitution.
3. Let G be the context of one interchange: α : f → f′ from x to y and β : g → g′ from y to z. Define a substitution from the picture to G.
   - A region left of p goes to x, a region between p and q to y, and a region right of q to z.
   - A wire on p only goes to f below a and to f′ above. A wire on q only goes to g below b and to g′ above. A wire on both goes to the composite. Any other wire goes to an identity.
   - a goes to α and b to β, up to unitors. Any other vertex goes to a coherence of units and associativity.
4. This is well typed. A vertex c on both paths is below both of a and b or above both, because a < c < b and b < c < a are excluded. So the wires on both paths go to f ; g or to f′ ; g′.
5. The substitution sends a cell P → Q to a cell from "α first" to "β first", up to coherences.
6. Interpret G in Cat_ω by x = ⊤, y = D¹, z = D¹ ⊗ D¹, with α the arrow of D¹ and β the cylinder. The two 2-cells become the two paths from 00 to 11 in D¹ ⊗ D¹. The hom from 00 to 11 is D¹: it has one arrow, from "β first" to "α first", and none back. So the cell of step 5 does not exist. ∎

With Proposition 2 (2): over the variables of the picture, there is a kernel term P → Q **iff** inv(Q) ⊆ inv(P). Under a substitution there can be more cells, for example when a vertex is pseudo or when all is in one hom.

## 3. The cube

The drags around three unrelated vertices do not agree on the nose, as the note says. The checker's `drag` always moves the earliest pair in height that is in the wrong order for the goal. For three vertices side by side this is the path at the source of the cube cell of vignette 3. This is an observation about that vignette, not a theorem about every picture.
