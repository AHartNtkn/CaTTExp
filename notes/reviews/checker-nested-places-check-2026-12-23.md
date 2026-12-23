# Check of PR 3934: places with carriers in them, (nat) at such targets, R-1

*2026-12-23, by "Review the checker's new features". I read the diff (commit 3ffa26134, three-dot against main), ran every vignette on the PR head (all pass), and ran 5 tests of my own, listed below.*

## Verdict: pass, with one finding (P-1) about the literal form of S(h)

### 1. The covariance predicate matches §6 ✓

The sheet says a carrier may stand in Δ′ only in the sources of a first Δ′ or the targets of a last one. Fixed places hold objects over Γ.

| Place | As a Δ′ | Its open places | `covariant` |
|---|---|---|---|
| A\F | last, one entry (A, Y ▸ F) | F, the target; A is fixed beside Y | F covariant, A mentions no entry ✓ |
| F/A | last, one entry (Y, A ▸ F) | F; A is fixed | the same, mirrored ✓ |
| F ⊗ G | first, one entry (F, G ▸ Y) | F and G, the sources | both covariant ✓ |

- The predicate recurses, so it accepts places nested in one another. A\(X ⊗ B) is accepted (my test), and a carrier inside the A of (X ⊗ A)\A is refused (my test).
- First and last entries keep their own conditions. A first entry into X ⊗ X or A\X is refused, and a last entry X → X ⊗ X is accepted (my tests).
- A last entry with A\X beside the carrier is refused, as the vignette shows.
- (nat) uses the same predicate on its target, with `all` = every entry of Δ. So A\t₀ and A/t₀ ⊗ t₀ pass, and t₀\A is refused. That is the sheet's "target covariant in B; B\A refused".

### 2. R-1 ✓

The after-I square is now refused with the sheet's reason. Vignette 66 drops its two primitive after-I checks and keeps the refusal. S94 records the derivation, owned by the checker thread.

## P-1: S(h) at a nested place is spelled differently from the sheet

The sheet (§6, morphisms) says that S(h) is h_X at a carrier, **1_{S(A)}⟨h⟩ at any other covariant expression**, and is left out at an object over Γ.

The checker instead gives the structure's own action:
- A\h := [ev ; h];
- h/A := the mirror of that;
- h ⊗ k := [pair ; (h, k)].

The two agree up to ≡. Take (nat) at C := (1⟨k⟩ ≡ S(k)), whose target S(t₀) is covariant. At 1_σ it is 1⟨1⟩ ≡ 1 by (nat-β), and 1 ≡ [ev ; 1] by (unit) of A\F.

But h_e's type is literal, so a morphism written against the sheet's spelling does not check against the checker's, and the reverse. One of the two has to change.

- **(a)** The sheet adopts the structural action. At ∀Δ′, S(h) is the lift of Δ′ at the cone of its entries composed with h. At μΔ′, it is the lift at the entries followed by h. For A\F and F ⊗ G this is exactly what the checker does. It is concrete, needs no (nat) over a partial morphism, and S(1) stays S(h) at 1_σ literally.
- **(b)** The checker uses 1⟨h⟩. That needs (nat) over the entries before e inside the type of Mor, which is a recursion the checker does not have yet.

I recommend (a). It is the general form of what the checker does, and it removes a recursion from the definition of Mor. It is a sheet change, so it goes to "Rewrite the kernel summary sheet". Until then the checker's spelling is a stated difference, and it belongs on the sheet-delta list.

| Item | Owner |
|---|---|
| P-1: S(h) at μΔ′/∀Δ′, structural action (a) or 1⟨h⟩ (b) | "Rewrite the kernel summary sheet" (decision), with "Build a runnable kernel checker and dogfood proofs" |
| Nested signatures with carriers (not in this slice) | "Build a runnable kernel checker and dogfood proofs" |
