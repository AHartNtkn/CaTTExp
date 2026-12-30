# The datum of `grpd_k` in the native checker, for every k ≥ 2

*Thread "Build higher groupoid conditions", 2026-12-30 (S94). Built in `checker/src/grpdk.rs`; checked terms in vignettes 212, 236 and 29.*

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

## Several inputs, and levels above k

The steps above need a structure of Δ_k(C), so a cell between maps with one input. For θ of level ℓ ≥ k in the last gap of (W⃗ ▸ C), the cube of [checker-use1-higher-levels.md](checker-use1-higher-levels.md) ("One step, repeated") reduces to that case. Let M := L^ℓ(θ) : (W⃗, I, …, I ▸ C), with ℓ copies of I, and let z be the value of M at i in the last k copies.

1. z is a cell of level k in the last gap of (V⃗ ▸ C), where V⃗ is W⃗ and the other ℓ − k copies of I. At k = 1, z is the cell N of that note, and use₁ takes several inputs. At k ≥ 2 there is one more step.
2. Curry M along the last k copies of I, one at a time: ĥ : (V⃗ ▸ R) with R := C/I/…/I. The universal cells of the residuals compose to U : (R, I, …, I ▸ C), with a cell r : U after ĥ ≡ M.
3. The value of U at i in all copies of I is a cell z_U of level k between maps R → C, with one input. So z_U has Inv by the steps above, and ĥ ◃ z_U has it by (coh).
4. Along r, ĥ ◃ z_U becomes z. So z has Inv.
5. From z on, everything is as at k = 1: the values at i in the other ℓ − k copies have Inv by (coh), and the last one is θ up to moves.

So use_k at every level ℓ ≥ k follows from use_k at level k and one input, and (T-cum) holds as data: ev_{k+1} is a cell of level k + 1 into C, so `Grpd(C, k)` fills a `Grpd(C, k + 1)` parameter. An object with data at two levels uses the lower one, which gives every inverse that the higher one gives (vignette 236, part 4).

## What is left

- Inner gaps, as for use₁ (same note).
- The datum of a product, or of another cone of legs, at k ≥ 2 (next section). At k = 1 it is in PR 4678.
- The relative datum of a map, and `Grpd` entries at a carrier of a signature.

## The datum of a cone of legs at k ≥ 2: a plan

*Not built and not read. Found in the review of PR 4673.*

Let L be the limit of a cone with legs π_j : L → A_j, for example C × D, and let every A_j have the grpd_k datum. Wanted: Inv(θ) for θ : a → b of level k in the last gap of (W⃗ ▸ L). At θ := ev_k this is the datum of L.

It is not enough to combine the cells e_j : a ▹ π_j ≡ b ▹ π_j that the legs give. For that, a cell a ≡ b into L would have to be built from its legs, with the boundary of a and b held fixed, and (unit) of L does not say this for cells. (unit) does say it for maps, so the cells are first turned into maps, by the cube.

1. Let M := L^k(θ) : (W⃗, I, …, I ▸ L), and let N be M with i in the last I. N is a cell of level 1 in the last gap. As in "Several inputs, and levels above k", Inv(N) gives Inv(θ), without any datum on L.
2. N is a cell of level 1 into a cone of legs, so Inv(N) follows from Inv(N ▹ π_j) for every j. This is the case k = 1 of PR 4678.
3. M ▹ π_j ≡ L^k(θ ▹ π_j), by (nat) for the first signature (C : ⋆, s₀, t₀ : W → C, …, m) at the morphism π_j. At the identity it is a coherence, as for N_e above. So N ▹ π_j has Inv if the same cell N(θ ▹ π_j) of the cube of θ ▹ π_j has it.
4. θ ▹ π_j is a cell of level k into A_j, so it has Inv: e_j, and d_j : |e_j| ≡ θ ▹ π_j. By (con) at (≡) over e_j and d_j, it is enough to have Inv(N(|refl_a|)) for a cell a of level k − 1.
5. **What is left, the lemma:** Inv(N(|refl_a|)). It says that the cube of |refl_a| does not depend on its last I. At k = 1 the cube is [a, a, |refl_a|], and N is |refl_a| up to moves. At k ≥ 2 it needs the (unit) of (arrow) for cells at j = 1, …, k − 1, by induction on the copies of I.
