# Check: full faithfulness tested on objects, without directed gluing

*2026-12-23, "Check the strict inner interchange proof". Read: `smallest-type-theory-comparison.md` §3.1. Argument level. I wrote the older proof (`wanted-rows-derivations.md` §2, Corollary 2) and not this one.*

## Verdict

**The Proposition and its Corollary hold.** The proof uses (cells), (img), (prod) and descent at ≡ over groupoids. It uses no descent at →, no second variance and no directed base. Step 2 needs the argument below.

## Step 2: the disks over the successors

*Claim.* Let W be a groupoid and q : W → ℕ. Then D ×_ℕ W, along q ; suc, is the cylinder (D ×_ℕ W) ⊗ I, along q, with its two ends collapsed to W.

1. *Unfolding D.* D is the first structure for a over 0, s, t over the successors and c : p ; s → p ; t. So D ≃ ⊤ ⊔ ΣD over ℕ, with ΣD := (D ⊗ I) ⊔_{D ⊔ D} (ℕ ⊔ ℕ) over suc. This is Lambek's lemma, from the universal property alone.
2. *Pulling the pushout back.* X ↦ X ×_ℕ W, for X over ℕ, has a right adjoint: the last object with k : X → ℕ and e : W ×_ℕ X → T. This is an allowed source, since any map to a groupoid is a fibration. So it preserves the pushout, and no descent is used.
3. *The cylinder.* What is left is (D ⊗ I) ×_ℕ W ≃ (D ×_ℕ W) ⊗ I. **This is the point that needs a proof,** since ⊗ I need not preserve pullbacks.
   - For a groupoid W, W × Z ≃ W ⊗ Z by (prod), as the mixed cells are invertible already. So W × (D ⊗ I) ≃ W ⊗ D ⊗ I ≃ (W × D) ⊗ I.
   - ℕ × ℕ ≃ ℕ ⊔ R with the first leg the diagonal, by double recursion (equal, smaller, larger).
   - By descent at ≡ over this groupoid, W × D ≃ (W ×_ℕ D) ⊔ (rest). – ⊗ I preserves the coproduct. Restrict both sides of the first line to the diagonal. ∎

So a cell of dimension q + 1 over W is a map (D ×_ℕ W) ⊗ I → X that is constant at the ends, and by currying a map D ×_ℕ W → [I, X] over W → Core(X)². The side is right: c is a cell between maps out of X, and [I, X] is X/I.

## The other steps

- **1.** ✓ Over the groupoid Core(P)² ×_{Core(B)²} Core(B), an invertible arrow f x → f y and its inverse lift, the composites are joined to 1, and (eqv) gives x ≡ y. Core(f) is monic with a section, so invertible.
- **3.** ✓ The hypothesis is used over Core(P)², where the maps W → P² land.
- **4.** ✓ Maps from a groupoid W into Cell(X) are pairs (q, e). Take W := Cell(P) and Cell(B). W₀ gives points, which is step 1.
- **Corollary.** ✓ (img) gives Core(M) ≃ Core(P), so the core of M lifts to P. (FULL-uni) comes from (E′), so from (cells), with no directed descent.

## What it gives

- Corollary 2 of `wanted-rows-derivations.md` no longer needs its Theorem 1. *Corrected the same day:* I wrote here that Theorem 1 itself, a map of families is an equivalence if it is one over the core, still needs descent at →. That is wrong. `equivalences-without-directed-descent.md` §2 proves it without, and I have checked that proof (`equivalences-without-directed-descent-check-2026-12-23.md`).
- It shortens `universal-from-descent.md` §4: its step 2 is not needed (changed there).

| Item | Owner |
|---|---|
| Go through the rows of `wanted-results.md` that cite Corollary 2 | "Verify the repaired inner interchange proof" |
