# Self-duality for today's rules, and what happens if the sign leaves descent

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request. It extends `reviews/self-duality-check-2026-12-23.md` (D1–D6) to the rules added today. D is the total dual: it reverses cells of every dimension, keeps maps, and keeps the order of ⊗. Argument level.*

## Verdict

| Rule | D-image |
|---|---|
| (lift), (unit) at arrows into a limit | **an instance of the same rule** (E1) |
| Fib(X) by lifts, and maps of fibrations as lifts | **Fib⁻ by lifts.** D exchanges the variances, as before (E2) |
| (universal), (effective) at T and v | **the same rule at T and −v,** with the ends of the cylinder exchanged (E3) |
| `grpd_k` on carriers, (prod), the new arity entry Inv(sq) | the same, or variants by D4 (E4) |
| **With the sign in descent** | the rule set is closed under D. **Self-duality is a symmetry**, and the proof is rule by rule |
| **Without the sign** (`second-variance-from-the-first.md`) | D sends D⁺ to D⁻, which is not a rule. **Self-duality becomes an admissibility theorem**, which rests on that note's theorem (E5) |

## E1. Arrows into a limit

Data: κ : f ; p → f′ ; p, r : u → v of dimension j with source X, and m : ∂(κ, r), the total cell of the chain (⟦D¹⟧, ⟦Dʲ⟧) with κ first.
- *Order.* D keeps the order of ⊗, so κ stays in the gap after W and r after X.
- *The type at j = 1.* Dκ : Df′ ; p → Df ; p and Dr : Dv → Du. Reversing the 2-cell and the composites in m : (f ; υ_r) · (κ ; v) → (κ ; u) · (f′ ; υ_r) gives
  ```
  Dm :  (Df′ ; υ_{Dr}) · (Dκ ; Du)  →  (Dκ ; Dv) · (Df ; υ_{Dr})
  ```
  This is ∂(Dκ, Dr) of the rule at κ′ := Dκ, f₁ := Df′, f₂ := Df, u′ := Dv, v′ := Du. ✓
- *Every j.* ∂(κ, r) is the type of the top generator of ⟦D¹⟧ ⊗ ⟦Dʲ⟧. Since (K ⊗ L)° ≅ K° ⊗ L° (D1) and globes are self-dual, D sends it to the type of the top generator for the dual chain. That chain has to be listed again in canonical order, as in D3.
- *The cells of type ≡* in the moves (h_u, the lift cells) are reversed, so the image uses their inverses, as in D2.
- [κ, m] : f → f′ goes to [Dκ, Dm] : Df′ → Df. The two conclusion cells and (unit) go to the same clauses.
- The side condition "no `grpd_k` datum on the carrier" is kept, since D sends the datum to the datum.

## E2. Fib(X) by lifts

- *The comma.* T E has uni : pr ; p → cod. D reverses it to cod → pr ; p, so D(T E) is the comma X ↓ p of the cartesian variance.
- *The lift.* ℓ : pr → α becomes α → pr. c : (ℓ ▹ p) ; |o| ≡ uni becomes a cell of type ≡ from D uni to |Do| ; (Dℓ ▹ p), with the composite reversed. That is the cartesian c, up to inverting cells of type ≡ (D2).
- *L, Q and P.* In L, Q and P the cells v, a, k, r are reversed, and P(v) = (t ◃ ℓ) ; v becomes Dv ; (t ◃ Dℓ). That is P of the cartesian form, which `fibrations-by-lifts.md` §1 states as "L, Q with their cells reversed".
- *j.* P is a map, and D keeps maps, so Inv(P) goes to Inv(DP).
- *The parameter W* stays on the left.

So D(Fib⁺) = Fib⁻. A map of fibrations in the lift form (ℓ ▹ h is a lift) goes to the cartesian lift form.

## E3. Descent

*At →.*
- D(A ⊗ I) = DA ⊗ I°, and I° ≅ I by exchanging 0 and 1. The reversed c is then the generating arrow.
- L_→(h) is E₀ ⊗ I with its vertical squares inverted, glued to E₁ along h : E₀ → E₁ at the end 1. Its image is DE₀ ⊗ I glued to DE₁ at the end 0 along Dh : DE₀ → DE₁. Renamed (E₁′ := DE₀, E₀′ := DE₁, h′ := Dh : E₁′ → E₀′), this is exactly L⁻(h′) of `second-variance-from-the-first.md` §1.
- The vertical arrows [I, E₀] ×_{[I, A]} A go to the same object, by the swap.
- The new entry Inv(sq) goes to Inv of the dual square, and "m is a lift" goes to its cartesian form (E2).

So (universal)⁺ and (effective)⁺ at → go to (universal)⁻ and (effective)⁻ at →.

*At ≡.* The pushout goes to the pushout with its cell reversed, a named variant by D4. Fib⁺ goes to Fib⁻. The same holds.

This is the statement already on the sheet: "the duality … exchanges the variances and the ends of c, so B with C and E₀ with E₁, and h goes the other way". ✓

## E4. The rest of today's changes

- *`grpd_k` on carriers.* Inv(ev_k) goes to Inv of the reversed universal cell, which is again the datum.
- *(prod).* × has no cells, so D(×) = ×, and the tensor's mixed cells are kept as mixed cells (D1).
- *Sources N ×_P X "of either variance".* They go to sources of the other variance, which are allowed.
- *(img) and (cells).* These are as in D4. The disks D go to the variant with s and t exchanged.

## E5. If the sign leaves the two rules

`second-variance-from-the-first.md` proves D⁻ (that is, (universal)⁻ and (effective)⁻ at both T) from D⁺ and the rules of §6 with (prod).

**What D does then.** By E3, D sends each instance of D⁺ to an instance of D⁻. D⁻ is no longer a rule. So **the rule set K⁺ is not closed under D. Its image is K⁻, the kernel with D⁻ in place of D⁺.** All other rules are self-dual (E1, E2, E4 and the old check).

**What survives.** The theorem "the D-image of every derivation is a derivation" still holds, as an admissibility theorem. Replace each image of a D⁺ instance by the derivation of D⁻ from `second-variance-from-the-first.md`. The types agree:
- D⁻'s conclusions are Inv-data and a fibration structure, which are properties;
- the derived terms have the same types as the images.

That derivation uses only (lift) at arrows, last structures, (cells), (img), (eqv), (prod) and D⁺. Their images are derivable in K⁺ again: D⁺'s image by the same theorem, and the others because they are self-dual. So there is no circularity. Each instance of D⁺ maps to one instance of D⁻, and each D⁻ is then replaced once.

**What changes.**
1. *The proof is no longer local.* PR 3160 and Rocq PR 3227 translate rule by rule. Without the sign, the case D⁺ needs the whole second-variance theorem as a lemma: the classifier B⁻ = Bᵒᵖ, El⁻, and Propositions 2 and 6. For Rocq this means formalising that construction before self-duality can be stated for K⁺.
2. *It depends on an unread note.* The note is marked unread, and its §7 lists four things to check. Until that is done, self-duality of K⁺ is conditional.
3. *Sizes.* The image of a short derivation can be long: every gluing of contravariant families goes through the classifier, as the note's §6 says. Nothing that I know of uses the size, but any argument that halves its cases by duality needs to be reread. That includes "soundness at v = − follows from v = +" on the sheet. It becomes unnecessary rather than wrong, since K⁺ has only v = + to make sound.
4. *A choice appears.* K⁺ and K⁻ are two kernels, D-images of each other, with the same derivable judgments by the theorem. Choosing K⁺ is a convention. That is fine by standard 14, but the sheet should then say "D is an admissible operation, not a symmetry of the rules". The sheet's sentence "The kernel has no term for the duality, so both signs are in the rules" would be replaced by "… so D⁻ is derived".

**Recommendation.** The sign can go once the second-variance note has been read. Before that happens:
- state self-duality in S.3 and on the sheet as admissibility, conditional on that note's theorem;
- give the Rocq port the translation of D⁺ instances as a separate lemma, the second-variance theorem, rather than as a case of the rule-by-rule map.

If the reading fails, keep the sign. Then the symmetry form holds by E1–E4.

## E6. Descent as one rule, with the pullback

*Added 2026-12-23 at the coordinator's request, for the sheet's present §7: (effective) for cocartesian families only, at ≡ and →, with G_→(h) := ((A ⊗ I) ×_A E₀) ⊔_{E₀} E₁ glued at the end 1 (`descent-is-effectivity.md` §7), and two clauses at both types (`descent-one-rule.md` §2, read in `reviews/descent-one-rule-s2-check-2026-12-23.md`).*

**The D-image is (effective)⁻ with P⁻, exactly.**
- *At →.* D keeps limits, colimits and the order of ⊗. It exchanges the ends of I, and it sends Fib⁺ to Fib⁻ (E2). So
  ```
  D G_→(h)  =  ((DA ⊗ I) ×_{DA} DE₀) ⊔_{DE₀} DE₁,   glued at the end 0 along Dh : DE₀ → DE₁
  ```
  Put E₁′ := DE₀, E₀′ := DE₁ and t := Dh : E₁′ → E₀′. Then this is P⁻(t) := ((A′ ⊗ I) ×_{A′} E₁′) ⊔_{E₁′} E₀′, glued at the end 0, of `descent-is-effectivity.md` Proposition 2. The image of the type, a Fib⁻ structure with Inv of the maps from E₀′ and E₁′ into the ends, is the type of Corollary 8 there with P⁻(t). The match is on the nose, as it was for L (E3), and Corollary 8 is stated with P⁻ first.
- *At ≡.* The pseudo pushout goes to the pseudo pushout of DB ← DA → DC, with Inv(Dh), and Fib⁺ to Fib⁻. That is Corollary 8 at ≡.
- *The clause on lifts,* if it were kept, goes to its cartesian form (E2). It is not kept, since it is derived. Its derivation dualises too: Proposition 2 holds for both variances, and the proof of `descent-one-rule.md` §2 uses only Proposition 2, the pushout and the two clauses.

**So E5 applies, with a shorter replacement.**
- The sign has left (sheet §7), so self-duality is admissibility, not a symmetry of the rules.
- Each image of an (effective)⁺ instance is replaced by one instance of the derived (effective⁻) (sheet §11; `descent-is-effectivity.md` §5, Corollary 8, checked in `reviews/descent-is-effectivity-check-2026-12-23.md` §5). Before, the replacement was the whole of `second-variance-from-the-first.md`.
- §5's construction uses (effective)⁺, (DESC-maps)⁺, last structures and (lift) at an arrow. Their D-images are derivable in K⁺: (effective)⁺ by the same replacement, the others because they are self-dual (E1, E4). The replacement is applied once per instance, so there is no circularity.
- *Types.* The conclusions are a fibration structure and Inv entries, which are properties. So the derived term and the image have the same type, not just equivalent ones.

**What changes from E5.**
- Point 2 of E5 (an unread note) is gone. The replacement rests on §5, which is checked, and on Proposition 2, which uses no descent.
- Point 1 stays in a smaller form. The Rocq translation of derivations needs (effective⁻) as a lemma, not the classifier of the second-variance note.
- The sheet's sentence (§7, *Why one variance*) already says this: "It sends a derivation to a derivation, with the image of (effective) replaced by the derived term. So self-duality is admissible, and no rule states it." ✓ S.3 should cite Corollary 8 as that derived term.

## Open

| Item | Owner |
|---|---|
| A reading of `second-variance-from-the-first.md` (its §7) | its author, "Check the strict inner interchange proof", to arrange; this review does not read it |
| S.3 and the sheet: E1–E4 (rule by rule), and the admissibility wording of E5 if the sign goes. Since E6 the sheet has the wording; S.3 should cite Corollary 8 of `descent-is-effectivity.md` as the derived term | "Make the kernel uniform in CaTT style" |
| Rocq: E1–E4 on today's rules; if the sign goes, the second-variance theorem as the lemma for the D⁺ case | "Verify the repaired inner interchange proof" (as asked), with "Move the formalization to Rocq" |
