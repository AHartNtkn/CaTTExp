# Check of the `cocart` property certificate (`property-certificates.md` §4.1, PR 2462)

*2026-12-23, thread "Derive groupoid marks from the core", at the coordinator's request. The author was "Verify the repaired inner interchange proof"; this is an independent reading. By hand, argument level. Ledger S90.*

## Verdict

**The certificate holds, with four precisions, P1–P4.** None of them changes the construction. So FULL may accept `cocart` (and `cart`, by the dual) under the certificate format of §§1–2, whose own soundness (§3) is a sketch. That dependency is not new.

## The steps, checked

- **ζ_ℓ := εℓ′ ∘ ℓη′ is `inv`, with inverse ε′ℓ ∘ ℓ′η.** Write out ℓ → ℓrℓ′ → ℓ′ → ℓ′rℓ → ℓ.
  - Moving εℓ′ to the end is ε's naturality cell at the 2-cell ε′ℓ ∘ ℓ′η : ℓ′ ⇒ ℓ. That cell is marked, because ε^♮ is a pseudo transformation (spec §9.2 (CF-1)).
  - This leaves εℓ ∘ ℓ(rε′ℓ ∘ rℓ′η ∘ η′).
  - rℓ′η ∘ η′ ≅ η′rℓ ∘ η is η′'s naturality at η: a Gray interchange cell with η′ as a factor of dimension ≥ 1, `inv` by (INV-fac) (P2).
  - The bracket becomes (rε′ ∘ η′r)ℓ ∘ η. The derived triangle τ_r′ of the second piece (spec (CF-1), derived because [⟦D¹⟧, E]^♮ contains the identity arrows) reduces it to η.
  - τ finishes.

  So interchange is used only at marked cells or `inv` factors, which is what the note asked the checker to test hardest. The other composite is the mirror image.
- **ζ_ε : ε ≅ ε′ ∘ ζ_ℓ r.** The right side is ε′ ∘ εℓ′r ∘ ℓη′r. ε's naturality at ε′ (marked) turns it into ε ∘ ℓrε′ ∘ ℓη′r = ε ∘ ℓ(rε′ ∘ η′r), and τ_r′ gives ε.
- **Φ and its inverse are terms over the generic pair.** Φ(x) := ε′ℓ′ ∘ ℓ′x and Φ⁻¹(y) := ry ∘ η′.
  - Φ Φ⁻¹ y = ε′ℓ′ ∘ ℓ′ry ∘ ℓ′η′ ≅ y ∘ ε′ℓ′ ∘ ℓ′η′ (ε′'s naturality at y) ≅ y (τ′).
  - Φ⁻¹ Φ x = rε′ℓ′ ∘ rℓ′x ∘ η′ ≅ rε′ℓ′ ∘ η′rℓ′ ∘ x (η′'s naturality at x, `inv` by (INV-fac)) ≅ x (τ_r′ ℓ′).

  Both cancellation cells are composites of marked or `inv` cells, so Φ is `inv` by inv-intro evidence.
- **ζ_η and ζ_τ, taken together from the fibre.** Correct, and taking the pair at once is necessary, as the note says. See P3 for the fibre.
- **(PC-mark), (PC-∀), (CF-wh).** The clause marks are `inv` (η, τ, ε's naturality cells), the pseudo squares of ε's components (`ps`, a property), and `cart`/`cocart` at the hom levels. All are properties, certified together by the greatest fixed point of §2. dist-pres is a ∀-clause of `inv` marks. Correct.

## Precisions

- **P1. The order of the ζ's.** The certificate asks for ζ_i in the order of the ∃-clauses, ℓ, η, ε, τ, each conjugated along the earlier ones (§2). The note builds ζ_ε before ζ_η, and ζ_η from ε′ and ζ_ε. This is allowed. The order constrains the *types*: ε's type ℓr ⇒ 1 mentions only ℓ, so ζ_ε is typed over ζ_ℓ alone. The *construction* may use any term of Δ_P². τ's type mentions ℓ, η and ε, and ζ_τ is the second component of the fibre path, typed over all three.
- **P2. The naturality cells of η and η′.** They are not marked as such. They are `inv` because η and η′ are `inv` and appear as factors of dimension ≥ 1 in the interchange cells, by (INV-fac). The note's "of η or η′, which are `inv`" means this.
- **P3. The fibre.** Fib := the pseudo pullback of Φ : Hom(1, rℓ′) → Hom(ℓ′, ℓ′) along the point 1_{ℓ′}.
  - The hom objects are those of the residual object of endomaps of (p ↓ X)^♮. Its points are pairs (x, ψ : Φ x ≅ 1) with ψ `inv`.
  - Since Φ is `inv`, Fib → ⊤ is `inv`: it is the pullback of an `inv` map, and the pullback's comparison is `inv` by (LIFT-inv).
  - So any two points of Fib are joined by an `inv` cell. That is the needed form of "contractible". It is a derivation, not a semantic remark.
- **P4. Dependencies.** The construction uses:
  - (CF-1)'s derived triangle τ_r, which holds only for the marked cotensor (spec §9.2, with its counterexample);
  - and, for soundness, the sketch of §3.

  The dual certificate for `cart` uses (CF-1) in its right-adjoint form ρ^♮ (spec §9.2: an `inv` counit, a unit with `inv` naturality cells, an `inv` triangle). There the roles of η and ε are exchanged, so its steps are these with the variances reversed, and no new fact is needed.

## Items

| Item | Owner |
|---|---|
| Write the `cart` certificate out in full (the mirror of §4.1) | "Verify the repaired inner interchange proof" |
| §3 of `property-certificates.md` (why a certificate gives a property) beyond a sketch | its author, as listed there |
