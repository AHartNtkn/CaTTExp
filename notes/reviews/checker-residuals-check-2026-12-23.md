# Check of PR 3921: the residual case of sheet §6, "Inputs beside the carrier"

*2026-12-23, by "Review the checker's new features". I read the diff to `checker/src` and vignette 65 against the sheet.*

## Verdict: pass, with one follow-up

### 1. The ≡ cell is the sheet's ✓

(lift) at the residuals gives [σ] : (W⃗ ▸ A\C) together with **a cell [σ] ; υ ≡ σ of type ≡**, and (unit) contracts (f, κ) to ([σ], that cell). A cell of type ≡ is what the contraction needs: a map can be contracted only along cells of type ≡ (sheet §6, after the rule).

So `rescell : [σ] ; υ ≡ σ` is the rule's own cell. Its type is computed by the same `res_cell_ty` that types κ, so the two agree by construction.

### 2. κ is checked against f ; υ ≡ σ, computed by `row_restrict` ✓

- On the left, f ; υ is evl with id(A) and f in its slots, so it has type (A, W⃗ ▸ C).
- On the right, it is evr with f and id(A), of type (W⃗, A ▸ C).
- Both are compared with σ as ≡.
- At [σ] the cell's type is literally the one used for κ.

Other checks:
- C is checked at ([σ], rescell) and concluded at (f, κ).
- (unit-β) is a cell of type ≡ to p.
- n ≥ 0 other inputs works ("no other inputs", "two other inputs").
- σ with no input is refused.
- κ over another σ is refused.

### Follow-up (C-1): the old arrow `cute`

`cute(ROW; σ)` is still a primitive arrow [σ] ; υ → σ, invertible by its head label. It sits beside `rescell`, with the same boundary and no relation to it.

The sheet has only the ≡ cell. So `cute` should become the definition |rescell(ROW; σ)|, and its label then goes, as inv_l did in item 1. Until then the checker has a cell that the kernel does not.

| Item | Owner |
|---|---|
| C-1: cute := \|rescell\|, and retire its label | "Build a runnable kernel checker and dogfood proofs" |
| evl, evr and cutc as instances of the last structure A\C (item 4) | the same |
