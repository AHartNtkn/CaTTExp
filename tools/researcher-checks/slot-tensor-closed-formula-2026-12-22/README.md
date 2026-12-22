Brute-force checks for `notes/reviews/slot-tensor-closed-formula-check-2026-12-22.md` (kernel-soundness §41.3).

- `tensor_homs.py`: for bare Π (nodes m binary, u nullary, g unary) and small shapes J, builds the rewriting complex of the operation space of O_{Π⊗J} over a fixed tree (legs, squares (f, a), cells (x, j), commuting squares, 3-cells (f, j)) and computes π₀ and H₁ over Q, F₂, F₃. Includes a control (without the 3-cells (f, j), H₁ ≠ 0).
- `cube.py`: [1]³ with one square per face and no 3-cell.
- `products.py`: products as §2.7 of slot-coherence.md defines them: [1]×[1], Λ×Λ, [2]×[1], [1]³.

Run each with `python3 -B`.
- `leibniz.py`: the repaired shapes (PR 1881): Leibniz products with the 3-cells (σ, c), (a, τ) and the factors' 3-cells at each level; [1]³, [2]×[1], [1]×[2], [1]⁴, the old hexagon over Π = (x), the parallel pair.
