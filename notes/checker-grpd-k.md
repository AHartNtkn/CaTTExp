# The datum of `grpd_k` in the native checker, for every k ≥ 2

*Thread "Build higher groupoid conditions", 2026-12-30 (S94). Built in `checker/src/grpdk.rs`; checked terms in vignettes 212 and 29.*

`Grpd(C, k)` stands for the two entries of Inv(ev_k), for the universal k-cell ev_k of C (sheet §4, "Object data"). Before, the checker built them only at k = 1.

## The object of k-cells

[⟦Dᵏ⟧, C] is the limit of the cone

```
Δ_k(C) := (W : ⋆,  s₀, t₀ : W → C,  s₁, t₁ : s₀ → t₀,  …,  m : s_{k−1} → t_{k−1})
```

and ev_k is its entry υ_m. This is a last signature of the sheet, §6, so nothing is added. `cell_sg` and `ev` in `rocq/Kernel/Notions.v` are the same signature and the same cell.

The other choice is the residual C/⟦Dᵏ⟧, with ⟦Dᵏ⟧ as a first structure. The checker has that form at k = 1 (`grpd.rs`, vignette 72). At higher k it needs maps out of ⟦Dᵏ⟧ with inputs beside it, so (shape) at k, which the checker does not have. The cone needs only (lift) and (nat), and it is the same construction at every k. At k = 1 the two forms give the same condition: vignette 212, part 3, derives each datum from the other.

## use_k

Let θ be a k-cell between maps W → C. Then σ := (W, s₀, t₀, …, θ) is a structure of Δ_k(C), and h := [σ] : σ → υ is a morphism.

1. For each entry e after W, (nat) gives a cell N_e(τ, h) : (σ_e moved along the N below e) ≡ h_W ◃ τ_e, for every h : σ → τ. At h = 1_σ it has to be given. There each N below e contracts, along (nat-β), to the term that was given for it, so what is left is a coherence.
2. At τ := υ and h := [σ] the last one is N_m : θ moved ≡ [σ]_W ◃ ev_k.
3. [σ]_W ◃ ev_k has Inv by (coh), from the datum.
4. Over a generic context in which the right sides of the N are variables, all N contract, and [σ]_W ◃ ev_k becomes θ. So θ has Inv.

Vignette 212, part 2, writes these steps out at k = 1. The checker writes them at every k, checks each coherence by the rule, and compares the types of the two resulting entries with those of Inv(θ).

A `Grpd(C, k)` parameter of a `let` is filled by Inv(ev_k) of the argument. As ev_k is itself a k-cell into C, a datum at k = 1 fills it at k = 2.

## What is left

- θ between maps with several inputs, and θ of level above k. Both follow from the cube of a cell (`checker-use1-higher-levels.md`, PR 4624): they are built and check, and go in once that PR is merged.
- Inner gaps, as for use₁ (same note).
- The relative datum of a map, and `Grpd` entries at a carrier of a signature.
