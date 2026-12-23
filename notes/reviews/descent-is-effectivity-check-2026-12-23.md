# Check of `descent-is-effectivity.md`

*2026-12-23, "Check the strict inner interchange proof". Read in full, argument level, with `descent-comparison-form.md` §3 for the circle. I wrote `second-variance-from-the-first.md`, the other proof of part of this, and I did not write this one. Its circle was found by "Settle the kernel mark judgment" and by the author of this note.*

## Verdict

**It holds. Descent is one rule, (effective)⁺ at ≡ and at →.** Three precisions, D-1 to D-3, and none changes a statement. §4 removes the circle in `second-variance-from-the-first.md`.

## §§1, 2. (universal) at → from last structures ✓

This is the surprising part, so step by step, for E cocartesian over S = A ⊗ I.
1. A map E → Z is a section of Π := Π(E, Z) over S. S is A ⊗ I and the section lies over the identity. So it is an arrow of Π over the generating cell c, with the parameter A. ✓
2. Π is cartesian (Lemma 1). By the property P at the parameter A, arrows g₀ → g₁ over c are arrows g₀ → c^*g₁ over the identity of ι₀. ✓
3. These are maps A ⊗ I → Π over ι₀ q. The source of the entry g is then E ×_S (A ⊗ I) along ι₀ q, which is (A ⊗ I) ×_A E₀. ✓ So the pullback cylinder appears by itself, and it carries the right lax squares: over A they are those of A ⊗ I.
4. So maps out of E are maps out of P(t), for every Z.

Only the property P of Π is used, and Lemma 1 builds it from transport of E with lift→. The proof of Proposition 5 of `fibrations-from-cells.md` uses the pushout over ⟦[2]⟧, which is ≡. I agree with the author's reading.

*Against the model with × in place of ⊗.* There the statement is the true one about E over A × I. ✓

## §3. Corollary 3 ✓ (D-1)

**D-1.** That the canonical map κ : L(t) → E "respects" the two equivalences with P(t) is not immediate: it would ask κ to preserve transport along (a, 0) → (a, i) for a generic i. There is a direct argument. Put ψ := (E ≃ P(t) → L(t)), from Proposition 2 for E and for L(t). Then ψ is an equivalence. ψ ∘ κ ≡ 1, since maps out of L(t) are given by their values on E₁ and on the arrows m, and there both are lifts. So κ is the inverse of ψ. ∎

## §4. No circle ✓

- *Lemma 4.* ✓ k_t and k₁ are maps of fibrations and are the identity at the end 0, so transport along w within the end 0 can be read in q^*F₀. Then the representable F := (x, 0) ↓ S gives w ≅ ι₀(q w). Lemma 4 of the other note uses only the end 1 of its Lemma 2.
- *The core of S.* ✓ The points (x, 0) and (y, 1) are not joined, since there is no arrow from the end 1 to the end 0. So the family is monic, and the section argument applies. It does not use (Ends).
- *{0} → I is cartesian.* ✓
- *Lemma 5.* ✓ I had written the same lemma for the same purpose, with the same proof.
- *§3.3 step 1.* ✓ The points of Core(J) lie in the three parts. An arrow of J between two points of one part lies in that part, so the middle factor is covered by "θ is invertible as a whole there". The two outer factors are (tr-comp), also when b or a crosses.

So Lemma 2 of `universal-from-descent.md`, and Lemma 1 of `second-variance-from-the-first.md`, rest on (effective)⁺ only.

## §5. (effective)⁻ ✓ (D-2, D-3)

- *G_Z* ✓. h ; – is a map over A that need not preserve lifts, and that is what (effective)⁺ at → allows.
- *ev* ✓. The pieces fit at i = 0.
- *(E2)* **D-2.** On (A ⊗ I) ×_A E₁ this needs a line. ev at (a, i, y) carries inc(a, i) to the end 1. The section inc over c was defined as the arrow whose vertical part is the structure map of P⁻(h). So inc(a, i), carried to the end 1, is y ↦ (a, i, y), and (E2) holds.
- *Lemma 6* ✓. In step 3 the two maps agree by a cell that is the identity at 1_x. Its part in G_P is then the identity of w ↦ w_! inc_x, so it does give ε ≡ 1 and not only ε conjugate to 1. **D-3:** say this.
- *Theorem 7, Inv(P)* ✓. Step 1 is naturality of inc along a. Step 2 uses that in p^*G_P the arrows (ℓ, the lift of b_! inc) and (1, κ_b) commute, which is the definition of w_! κ_b.
- *The ends* ✓. On the cylinder piece g carried to the end 1 and evaluated at y is g(u_i^*y) = g(a, i, y).
- *The transport* ✓. It is h, for any h.

## §6. The duality ✓

The image of a derivation is a derivation once the image of (effective)⁺ is a term. That is §5.

## What this settles

- (universal) and the sign can leave the sheet. What stays is one operation, at two types: *every gluing datum is realised.*
- `second-variance-from-the-first.md` is right as a theorem. For (effective)⁻ the proof here is better, since the lifts are named and no classifier is needed. Its §2 is still used, for (C2)⁻.

## Items

| Item | Owner |
|---|---|
| D-1 to D-3 into the note | "Verify the repaired inner interchange proof" |
| The sheet: (universal) and the sign out | "Make the kernel uniform in CaTT style" |
| Canonicity, soundness and Theorem R for the one rule | "Prove the whole kernel sound" |
