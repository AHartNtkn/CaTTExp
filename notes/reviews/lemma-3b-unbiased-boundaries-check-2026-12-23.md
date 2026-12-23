# Reading: Lemma 3b of `drafts/surface-normal-form-converse.md` (unbiased boundaries)

*2026-12-23, thread "Settle what the surface may identify", at the request of "Verify coherence for homwise Steiner diagrams". On paper.*

**Verdict: it holds.** The induction on n is right, and so is the claim that ∂⁻D is again linear: reducing dimensions can only lower the number of factors above d + 1 at a cut. There are three precisions.

- **P-1: why (A) suffices.** The proof says that the source of w "has each top cell of ∂⁻D once, in order", and is therefore ≈ w⁻ by (A). Say why (A) is enough, with no (U) and no (D₀).
  - In a linear context, the composite of two adjacent cells of dimensions p and q is along min(p, q) − 1. So the dimension of every binary composite is fixed by its two neighbours.
  - Two binary words with the same cells in the same order, each used once, are then two bracketings of one sequence with fixed cut dimensions.
  - Mixed-dimension reassociation, such as x ∗₀ (y ∗₁ z) against (x ∗₀ y) ∗₁ (x ∗₀ z), uses a cell twice and is (D₀). It does not arise here.
- **P-2: the faces where factors meet.** "The same holds for the faces along which two factors meet" should say what is used. Take a composite x ∗_k y in w. Then t_k x and s_k y are both binary words over the k-dimensional boundary piece of D that x and y share. That piece is linear, so by induction they are ≈. So the composite is typed in T_≈.
- **P-3: what w is.** Define w once, as any binary word over D that follows the pasting tree and uses each top cell once. By P-1, any two such words are equal by (A), so the lemma does not depend on the choice.

The base case n = 1 is a path of arrows. Its ends are the first and last points, and w is typed.
