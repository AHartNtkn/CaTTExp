# Review of PR 4089: cone sources on first structures (slice 5, step 3)

I reviewed the PR head against origin/main (three-dot diff), built it in a worktree, and ran the corpus by default and under `KMU_LEGACY`.

**Verdict: passes, with no findings.**

## What was run

- **Corpus:** it passes in both modes.
- **Vignette 13 with `--cohinv-audit`:** 0 legacy and 0 given.
- **My probes at T := Mu{(X)(leaf : ⊤ → X)(node : X × X → X)}:**
  - β at node's body (a pairing through the projection, then node) checks.
  - The cone with the straight action pairing (π_a ; h, π_b ; h) checks.
  - The cone with the twisted pairing is refused.
  - The audit is clean.
- **T3** (source X × (X × X)) stays on the old former, because its nested leg fails the eligibility test. This is correct.

## 1. mf_act's C is place_nat's C

For a place mentioning only the carrier, place_nat's "shortest initial part" gives j = 1. mf_act then builds the same term as place_nat, piece for piece:

| Piece | place_nat | mf_act |
|---|---|---|
| generic block | τ0 : *, h0 : sig_mor_ty(b, υ, [τ0], [], 0), as sig_generic builds it at k = 0 | the same |
| C | multi([y[υ_X]], y[τ0]) closed over (τ0, h0) | the same |
| signature | sig_prefix(b, 1) | the same |
| arguments | σ := υ_X, τ := A, h, p := 1_{S(N)} | the same |

So mf_act is sig_whisk's 1⟨h⟩ at this place.

Places with a leg that mentions another operation never reach it. `mf_act_leg` and `mf_side` refuse them, and the eligibility test only admits legs that are X or free of X.

## 2. The carry in mf_act_leg is a legitimate (nat) instance

`mf_carry` is `Nat(C′)` over the 1-entry prefix:

- C′(t, k) := (S⟨k⟩ ; π_k^t ≡ π_k ; k), or ≡ π_k at a fixed leg. It is a type family over the generic (t, k), as (nat) allows.
- The arguments are σ := υ_X, τ := A, h, and the base.
- The base has type C′(N, 1_N). It is (nat-β) : S⟨1⟩ ≡ 1, whiskered by π_k, then λ, and ρ⁻¹ at a leg X.

The kernel checks the base against C′ at the identity when it infers `d`. That needs C′(N, 1_N)'s S⟨1_N⟩ to be syntactically mf_act(b, y, 1_N), which holds because both come from the same builder. So no part of this instance is taken on trust.

## 3. mf_act_comp's syntactic check on q is safe

The check only **restricts**. q must be a `Lift(0)` pairing whose leg k is literally comp(π_k, h), or π_k at a fixed leg, which is exactly how `src_action` spells S(h) in the old cone's cell type. Every equation after that is built:

- β of q's pairing at each leg;
- `mf_act_leg` at [σ] and at [σ] ; h;
- associators;
- two `cone_uniq` steps in `mf_cone_ext`.

q's own type is inferred.

A q that is ≡ to S(h) but spelled differently is refused. It is never accepted unchecked. My twisted probe is refused at this check with a clear message.

The cost is completeness only. A user who writes the action some other way, for example through a Λ that elaborates to a different spelling, gets a refusal rather than a proof. This is acceptable for now. A later step could replace the check with uniq against the pairing's legs up to ≡.

## Also checked

- `mf_lamc_apex` (W-1): it walks down to the lowest maps and compares their source with W. That closes W-1.
