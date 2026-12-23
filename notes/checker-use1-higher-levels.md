# use₁ above level 1 in the native checker: a route through the cell after I

*Thread "Build a runnable kernel checker and dogfood proofs", 2026-12-23. Level 2 is now built and checked (`checker/src/grpd2.rs`, vignette 74; section "Level 2 as built"). Level 3 is still a plan.*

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

## Level 2 as built

`grpd2_inv` in `checker/src/grpd2.rs` follows steps 1 to 5 at any number n ≥ 1 of inputs W⃗. Vignette 74 writes the steps in the surface language (part 1), states each generic coherence the code uses at a general input J (part 2), and checks `inv_l` at level 2 for 1, 2 and 3 inputs with no label read (`--cohinv-audit`: legacy 0, part 3).

- **The moves.** Ks and Kt move θ's unit-padded form X : λ ; θ ; ρ′ along κ₀(P)⁻¹ and κ₁(Q)⁻¹. Here `mv2` is the move of a level-2 cell along ≡'s on its four ends.
- **The square.** The generic cylinder `gcyl(x, e)`, of a level-1 cell x along a cell e of the input J, is the planar head read along J. Sq2m is N ⊗ i moved along `reo`, and Inv(Sq2m) comes from the rule (`inv_coh_rule`), from Inv(N), which is use₁ at level 1.
- **The chain to θ.** Each later step is a (S-conj) step along a ≡ coherence:
  - S12 (to M[i, –][i]);
  - CYLMV (to R[i]);
  - MVI (R[i] moved along κ₀(R), κ₁(R));
  - κᵢ(R);
  - MVB (back to λ ; θ ; ρ′);
  - UNIT (to θ).
- **Inv at each step.** At each step the operation's Inv is taken by the rule, with the top cell's Inv set to the one just derived. The memo is restored afterwards, so that cells met elsewhere keep their own Inv.
- **The planar reading reads the free structure strictly.** A binary composite with an identity is the other factor, and a coherence of type x → x over a lower-dimensional context is the identity. So the coherences above can be checked as coherences.
- **Inv at a variable stays named.** When a variable t gets its Inv from the datum (at level 1 or 2), its entries stay as c⟨t⟩ and d⟨t⟩, the names of the derivation just checked. After a substitution t := s, `renorm` reads them again at s. Without this, Inv of a let's parameter, once substituted, would not be Inv of the argument when that argument is a coherence (the rule's Inv). Vignette 74 part 4 checks this case, and vignettes 40 and 41 needed it. The names are typed only for a variable whose derivation succeeded (review H-1, `reviews/checker-use1-level2-check-2026-12-23.md`). Where the datum is in scope, a variable it covers is never typed by its label. If Inv of the substituted argument cannot be built, the substitution fails and the name is not kept.

After this, the corpus reads no label for cells of level 2 into a variable with the datum: 215 such reads before, 0 after. There are 446 reads from the datum in all.

## What has to be built for level 3

- (arrow) at j = 2 in step 2, with the level-2 case in step 4. The heads of `grpd2.rs` are one dimension too low. Their level-3 analogues are the same constructions over a 3-cell. The corpus has 65 such reads with a datum.

## What this does not cover

- use₁ in an inner gap with general inputs on the right. On the sheet this is derived by Theorem GT′ (`notes/grpd-k-cotensor.md` §4).
- grpd_k for k ≥ 2, whose datum is Inv(ev_k) at [⟦Dᵏ⟧, C] and needs (shape) at k.
