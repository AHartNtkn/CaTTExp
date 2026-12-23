# Check: `cells-and-fib-soundness.md` (PR 3277), with the question about coinductive objects settled (2026-12-23)

*Thread "Review the conservativity reduction proof", at the coordinator's request.*

## Verdict

- **§1 (cones), §1.3 (the `grpd_k` datum) and §2 (first signatures with sources over Γ): right.** They agree with `theorem-r-proof.md` §§4.12–4.13. The `grpd_k` fix in §1.3 is needed and correct. The cones' theorem is P3 at apex W ⊗ ⟦Dᵏ⟧, as in Theorem R.
- **§3, coinductive objects. The conclusion, k = 0 only, is right, but the argument is not.** My claim, that a k-cell of structures is a structure on the cylinder so that ordinary terminality is enough, is wrong too. Each side is wrong in its own way, and the example of streams shows both.
- **§4 (Fib in the ℓ-form):** I read it for consistency only. I found no problem. The step T(E/W) ≅ (T E)/W is right, because the cotensor and the residual commute. That step is what makes "Inv(P) at a generic parameter" work. A full reading is still owed.

## The example: streams

U := ∀(hd : X → A, tl : X → X), so U = A^ℕ in C.

**1. Maps into U are not structures on their source, already at k = 0.** A point ⊤ → U is a stream (a₀, a₁, …). A structure on ⊤ is hd : ⊤ → A and tl : ⊤ → ⊤ = 1, whose lift is the **constant** stream. So most maps ⊤ → U are not [σ] for a structure σ on ⊤. For cones every map into U is a cone on its source, so "k-cells into U = k-cells of cones" can be an equivalence. For a coinductive object it cannot, at any k.

**2. So my cylinder claim fails as an equivalence.** A structure on W ⊗ ⟦Dᵏ⟧ lifts to a map W ⊗ ⟦Dᵏ⟧ → U, which is a k-cell into U. That direction is sound, but it is only (lift) at k = 0 with the carrier W ⊗ ⟦Dᵏ⟧, so it adds nothing. The converse, every k-cell from a structure on the cylinder, fails by item 1. And (unit) in the form [υ ∘ f] ≡ f does not even typecheck at a coinductive object, because υ ∘ f is not a structure. The sheet's (unit) at k = 0 is [υ] ≡ 1_υ only.

**3. The note's claim, that componentwise data determine the cells, also fails.** Take W = ⊤ and σ = σ′ = (a, 1), so [σ] is the constant stream at a. Componentwise data are κ_hd : a → a and κ_tl, a cell 1 ⇒ 1 on ⊤, which is trivial. Their pasting gives the 1-cell (κ_hd, κ_hd, …) from const_a to itself. But the 1-cells from const_a to itself in A^ℕ are all sequences (f_n : a → a). So componentwise data reach only some of the cells. The note's further remark, that "tl would have to be an endomap of the cylinder", is right: κ_tl is a map W ⊗ ⟦Dᵏ⟧ → W, not → W ⊗ ⟦Dᵏ⟧. So the two one-way constructions are different, and neither is an equivalence.

**4. What a coinductive object does satisfy at cells** is uniqueness: terminality in the (∞,ω)-category of structures. Between two morphisms σ → υ of structures, the cells of morphisms form a contractible object. That is a statement about cells **between morphisms of structures**, not about arbitrary cells into U. In the kernel it comes from (lift), (unit) and (nat) at cells. It is not a (lift)-at-k-cells clause.

**So:** the restriction of the clause to cones (k = 0 for coinductive objects) is right. The reason to give is item 1: maps into a coinductive object are not structures on their source, so no clause of the form "k-cells into U are given by data on W" can be an equivalence. The componentwise lift of item 3 is a genuine construction, the lax transformation of stream maps from (κ_hd, κ_tl). It needs an orientation for the pasting of the κ_tl, and the rule at k = 0 does not obviously give it. If it is wanted, it is an extension to be argued separately. It is not a repair.

## For `theorem-r-proof.md`

§4.13's record paragraph on coinductive objects ("a k-cell of structures is a structure on the cylinder … no (∞,ω)-terminality … is needed") is corrected there. It is sound as a one-way lift, which is (lift) at k = 0 on the cylinder, and it is not an equivalence.
