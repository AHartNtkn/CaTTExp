# Check of PR 3917: (arrow) at j = 0 in the checker

*2026-12-23, by "Review the checker's new features". I read `checker/src/arrow.rs` against sheet §6, "Inputs beside the carrier", ran vignette 64 and the whole numbered corpus, and added three items.*

## Verdict: pass

### 1. mv's head is a real coherence in every gap ✓

The head is (S⃗, T, a, a′, k_a : a ≡ a′, b, b′, k_b : b ≡ b′, m : a →_g b) ⊢ a′ →_g b′.

- Contracting k_a and k_b removes a′ and b′ and leaves (S⃗, T, a, b, m) in the inherited order. The type becomes a →_g b.
- That is the operation case over a one-vertex planar tree with its shape in gap g: dim A = dim Θ₀, ∂⁻τ = a and ∂⁺τ = b.
- The head goes through `infer`, so the kernel checks it at each use.

Gaps exercised:

| Gap | Where |
|---|---|
| Nullary maps (gap 0 = last) | vignette 64 |
| Unary, last gap and gap 0 | vignette 64 |
| Binary, gap 1 and last | vignette 64 |
| Ternary, gap 2 | added item, accepted |

### 2. c[x] is as the sheet says ✓

- c[x] is c with υ(x) in I's slot and identities at the other inputs, an `mcomp`.
- When c is unary, it is spelled `comp(υ(x₀), c)` and `whiskR(υ(i), c)`, with the point first, as K-I23 requires. The error output of an added item prints exactly these, so the branch is live.
- c[i] lands in the gap after X⃗, by item 3's shift. The ternary gap-2 item checks this.

### 3. (unit) displays C over all four ✓

C is a binder over (d, d₀, d₁, dᵢ).
- The type is checked at the lift ([p, q, r], κ₀, κ₁, κᵢ) of (lift).
- The conclusion is C at (c, κ₀, κ₁, κᵢ), after each of κ₀, κ₁ and κᵢ is checked against the type computed from c.
- The refusals in vignette 64 test these checks: κ₀ at the wrong end, and p_C not over the lift.

## One note for the sheet

The sheet writes κᵢ : c[i] ≡ r and [p, q, r][i] ≡ r. But c[i] : c[0] → c[1] and r : p → q, so ≡ between them is ill-typed until c[i] is moved along κ₀ and κ₁. The added item "κᵢ unmoved" is refused for exactly this reason.

The checker's mv(c[i]; κ₀, κ₁) ≡ r is the only well-typed reading. The sheet says this for j ≥ 1 ("the cells below are moved along its arguments"), but not at j = 0. The j = 0 line should say it too.

| Item | Owner |
|---|---|
| Write mv(c[i]; κ₀, κ₁) at j = 0 in sheet §6 | "Rewrite the kernel summary sheet" |
| j ≥ 1 and the residuals | "Build a runnable kernel checker and dogfood proofs" |
