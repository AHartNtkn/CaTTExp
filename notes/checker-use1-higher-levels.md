# use₁ above level 1 in the native checker: a route through the cell after I

*Thread "Build a runnable kernel checker and dogfood proofs", 2026-12-23. This is a plan for the checker, at argument level. Nothing in it has been checked yet.*

## The problem

Rebuild item 2's first slice (PR 3960, `checker/src/grpd.rs`, vignette 72) derives use₁ at level 1 from the datum Inv(ev₁) of a `grpd 1` object C. The input is a cell θ : f → g in the last gap of (W⃗ ▸ C), and the derivation uses its transpose θ̂ := cutc(r; [f, g, θ]). After that slice, the corpus still reads the label for about 230 cells into a `grpd 1` variable at level 2 or 3, where the variable has the datum.

A level-2 cell θ : a ⇒ b, with a, b : f → g, has no transpose of that kind. The arrow at j = 1 makes θ a level-1 cell R between multimaps (W⃗, I ▸ C), but R sits in the gap *before* I. Its transpose along I would be a level-1 cell into C/I, and to make that cell invertible we would need C/I's own datum, which we do not have.

## The route

The sheet's "other side of I" (§11) gives a level-1 cell N in the *last* gap of (W⃗, I ▸ C) instead. Level 1 in the last gap is exactly the case the first slice already covers.

1. **Ends.** P := [f, f, 1_f] and Q := [g, g, 1_g], built by the arrow at j = 0 along a copy I₂ of I.
2. **The middle cell.** R := [P, Q; p′, q′, r′] : P → Q, by the arrow at j = 1, in the gap before I₂.
   - p′ := mv(b; κ₀(P)⁻¹, κ₀(Q)⁻¹) and q′ := mv(a; κ₁(P)⁻¹, κ₁(Q)⁻¹).
   - r′ : P[i] ; q′ → p′ ; Q[i] is θ, moved along the unit cells of P[i] and Q[i].
3. **The whole square.** M := [P, Q, R] : (W⃗, I₁, I₂ ▸ C), by the arrow at j = 0 along I₁.
4. **The cell we want.** N := M with i in the slot of I₂, a cell M[x₀ at I₂] → M[x₁ at I₂] in the last gap of (W⃗, I₁ ▸ C). It is level 1, so the first slice gives Inv(N).
5. **Back to θ.** The square M[i, i] is the total cell of M with i at both slots.
   - Read along I₁ first, it is R's cylinder, which κᵢ(R) identifies with r′, and so with θ up to moves.
   - Read along I₂ first, it is N's transposed square, the Gray cell N ⊗ i. Since N is invertible, this cell is invertible by (INV-fac), or by (OP-inv) on the planar head whose top generator is N.
   - So θ gets Inv from Inv(N), by conjugating through the moves. Each move is a coherence whose ≡ entries contract, as in the first slice.

Level 3 is the same one dimension up: (arrow) at j = 2, which PR 3956 provides, in step 2, and the level-2 case in step 4. So the construction is an induction on the level.

## What has to be built

- ≡-inverses (`sym`), as a generic coherence.
- The two readings of M[i, i] as one planar head, and the ≡ between M[i, i] and each of R's cylinder and N's square. These are generic coherences over the cylinder context.
- Inv of a planar head from Inv of its top generator. `inv_coh_rule` does this for coherence heads whose top cells have Inv.

## What this does not cover

- use₁ in an inner gap with general inputs on the right. On the sheet this is derived by Theorem GT′ (`notes/grpd-k-cotensor.md` §4).
- grpd_k for k ≥ 2, whose datum is Inv(ev_k) at [⟦Dᵏ⟧, C] and needs (shape) at k.
