# The datum of `grpd_k` in the native checker, for every k ≥ 2

*Thread "Build higher groupoid conditions", 2026-12-30 (S94). Built in `checker/src/grpdk.rs`; checked terms in vignettes 212, 236 and 29. For cones of legs: `checker/src/grpdlim.rs`, vignette 260.*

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

Nothing here needs an input: W⃗ can be empty. Then θ lies between points of C, that is maps ( |> C), its name is a point of the residual, and the steps are the same. This holds at k = 1 and for a cone of legs too (vignettes 236 and 260, "points").

## A cone of legs

Let L be the limit of a cone with legs π_j : L → A_j, for example C × D. If every A_j has a `Grpd` entry at k or below, then every cell θ of level ℓ ≥ max(k, 2) in the last gap of (W⃗ ▸ L) is invertible (`checker/src/grpdlim.rs`, vignette 260). At θ := ev_k this is the grpd_k datum of L. (At k = 1 and ℓ = 1 it is built by Λ on cells, vignette 75.)

It is not enough to combine the cells that the legs give, e_j : a ▹ π_j ≡ b ▹ π_j for θ : a → b. For that, a cell a ≡ b into L would have to be built from its legs with the boundary of a and b held fixed, and (unit) of L does not say this for cells. It does say it for maps. So θ is first turned into a map, out of the free ℓ-cell.

**The free ℓ-cell.** Let F be the first structure of

```
Σ := (C : ⋆,  s₀, t₀ : W⃗ → C,  …,  s, t : s_{ℓ−2} → t_{ℓ−2},  m : s → t)
```

with entries υ_e. θ with its ends is a structure of Σ on L, so (lift) gives f : F → L with υ_m ▹ f ≡ θ, up to moves. Let y_e := υ_e ▹ f, and let f° : F → L be the lift of (L, y_{s₀}, …, y_s, y_s, |refl|): the same cells, with an identity for the last one.

1. **At a leg.** The cell y_m ▹ π_j goes into A_j, so its Inv e : y_s ▹ π_j ≡ y_t ▹ π_j, d : |e| ≡ y_m ▹ π_j comes from the datum of A_j. Let τ° be the structure (A_j, y_{s₀} ▹ π_j, …, y_s ▹ π_j, y_s ▹ π_j, |refl| ▹ π_j) of Σ. Then f ▹ π_j is a morphism υ → τ°, by coherences over e and d. f° ▹ π_j is one too, by coherences alone.
2. By (unit) of F both are ≡ [τ°]. So f° ▹ π_j ≡ f ▹ π_j for every j.
3. By (unit) of L, K : f° ≡ f.
4. υ_m ▹ f° is |refl| up to moves, so it has Inv by (coh). Along K, υ_m ▹ f has it, and so does θ.

The cells of a morphism υ → τ are over the terms υ_e⟨h⟩ of (nat). To write them as coherences, each υ_e⟨h⟩ is compared with the explicit whiskering υ_e ▹ h_C, moved along the entries below it. That comparison is one (nat), whose value at 1_υ is a coherence by (nat-β), as for N_e above.

The construction is the same at every ℓ and for any number of inputs, and it uses only (lift), (unit), (nat) and coherences. The legs may themselves be cones of legs.

## What is left

- Inner gaps, as for use₁ (same note).
- A limit whose diagram has arrows or cells, at k ≥ 2. The steps under "A cone of legs" apply, but step 3 needs (unit) of that limit, with cells for the arrows of the diagram.
- The relative datum of a map, and `Grpd` entries at a carrier of a signature.
