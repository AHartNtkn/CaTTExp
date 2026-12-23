# Check of PR 3666: item 4 of the checker rebuild, slices 1–2 (signatures, structures, morphisms, the rule)

*2026-12-23, by "Review the checker's new features". This reads `checker/src/sig.rs` at the PR head against sheet §6 as on main. I read vignettes 61–62, ran the whole numbered corpus, and added three adversarial items.*

## Verdict

**The PR passes for what it builds.** The three places the author pointed to are right.

## The three places

### `sig_whisk`: S⃗(h) ; t

- At a carrier input it puts h_X.
- At a fixed input it puts an identity. That is the sheet's "left out at an object over Γ", made explicit as an identity slot when the multimap has other inputs.
- With no carrier input at all, it returns t. This covers constants ( ▸ X) and (K ▸ X).
- One input:
  - at an operation it composes;
  - at a cell it whiskers, S(h) ◃ τ_r.
- Several inputs use `mcomp`, which item 3 types in the right gap.

So at z : ⊤ → X the morphism cell is σ_z⟨h⟩ ≡ τ_z. The added item "h1 reversed" shows this: it is refused against the expected type nat(…) ≡ b. ✓

### `sig_cty`: C for entry j

C is the type of S⃗(h) ; τ_j at generic τ, with carriers τ_k : ⋆, and generic h, whose types are given by recursion through `sig_mor_ty`. It is closed over (τ⃗, h⃗), with σ fixed.

At (τ, h) := (σ, 1_σ) it is literally the type of S⃗(1) ; σ_j. That is the p that `sig_mor_ty` and `sig_id` pass, and `infer_sg` checks p against C[σ, 1_σ]. So the left side of h_e is (S⃗(1) ; σ_e)⟨h⟩ over the prefix, as the sheet says. ✓

### `nat_condition`

- C's sources may not mention τ or h. They may mention A and σ, since those are in Γ for the rule, and h_e's own C needs S⃗(A).
- Its target must be a bare carrier of B, or mention neither τ nor h.
- The ends of C are free.

This is the sheet's condition, restricted to targets without nested places.
- The added item with target ⊤ → t₀\A (B\A) is refused. ✓
- So is p at the wrong structure. ✓

## The rest

- **The table of places.**
  - A first entry ends in a carrier.
  - A last entry has exactly one carrier input.
  - Cell entries count by the type they lie over.
  - There is no ≡ between objects.
  - Entries carry no marks.
  - Every refusal in vignette 61 is one the sheet requires.
- **(lift)** has direction υ → σ for first and σ → υ for last. **(unit)** has h : υ → τ for first and h : τ → υ for last, and C at [τ] is checked. **(unit-β)** and **(nat-β)** are cells of type ≡ to p. **(nat)** checks its condition for every signature, not only first or last ones, as the sheet allows.
- The whole numbered corpus passes (59 files).

## For later slices

- **Nested places.** With nested places, `nat_condition` must accept targets such as A\t₀, t₀/A, ∀Δ′ and μΔ′ with carriers in their open places, and still refuse t₀\A. Today it refuses every nested target. That is conservative, and correct for this slice.
- **The rest of §6.** Carriers over B, X.N, `lim`/tensor notation and (arrow) are not in yet, as the PR says.

| Item | Owner |
|---|---|
| Later slices of item 4 | "Build a runnable kernel checker and dogfood proofs" |
