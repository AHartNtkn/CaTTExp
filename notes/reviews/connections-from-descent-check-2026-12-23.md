# Check of `connections-from-descent.md`

*2026-12-23, by "Find unbiased rules for the kernel", at the coordinator's request. It reads §§1, 2 and 4. By hand, argument level. I had found the same construction of m⁺ and m⁻ on my own before I read the note, so this is less independent than a reading from outside. I = ⟦D¹⟧. In a square (I, I ▸ X) the first I is the direction of u, and the second is that of the arrows of X. "Pasting along the first I" composes squares as arrows in the first I.*

> **Correction 2026-12-23** (found by the author of the note, its §3a). The proof of the law in §3 below, and of the Lemma in §4, has a gap. Step 4 says that a cell of [I, I] is invertible if its components are. To make the inverse from the components is (lift) at cells, which is S113. So (Q′) is **not** proved from the rules without it. "P_u has a section" and "Z is idempotent" are conditional in the same way. §§1 and 2 are not affected. With (lift) and (unit) at cells everything here is settled: `fibrations-from-cells.md`.

## 0. Verdict

| | |
|---|---|
| §1, the connections | **Correct and not circular, for a definition of Fib with u, v and j₀** (§1) |
| The same for the definition with only ℓ and c | **The proof does not go through** (§2). So the choice between the two definitions matters |
| §2, the fold | Correct, sides checked |
| §4, u cannot be pseudo | Correct |
| §3, cancellation laws | **Both wait for S113.** The proof of the first in §3 has a gap, and so has the reduction of the second in §4 (correction above) |

## 1. Circularity

What the proof of Proposition 1 asks for, in order:
1. *The inputs of (DESC).* F_B = F_C = (⊤ → ⊤). Here T ⊤ = [I, ⊤] ≃ ⊤ because ⊤ is last, and every entry, j and j₀ included, is an entry between objects ≃ ⊤. No square is used. e := 1.
2. *The type of (DESC).* It mentions ι_B*, tr_c and maps of fibrations. Their definitions use α, u and whiskering. I checked the one place where a square could enter, the element of Fib for a base change ι_B* glue: its u needs a square in [I, X′], and the base here is ⊤, so that square is trivial. **For a general base the statement of (DESC) contains a base change, and with it m⁺.** So (DESC) should be introduced in this order: first over points, then the connections, then in general. As one rule it can be stated without this, if the restrictions are given as maps E_B → ι_B*E over B that are invertible and commute with α. That should be said in the sheet.
3. *The use.* Only e₀ and u at the one point (e₀, c). That E is I, and that the fibres are ⊤, is not used.

A comma projection is nowhere assumed to be a fibration.

*Step 5.* v makes the component at the end 1 constant, so the 2-cell of the square is c ⇒ p ℓ_t up to units, and j₀ gives p ℓ_t ≡ c. No statement about Hom_I(0, 1) is needed. Without j₀ one would get a directed 2-cell c ⇒ p ℓ_t and no way to remove it. So j₀ is used in an essential way.

## 2. With ℓ and c only

In the form (E, p, α, o, ℓ, c, Inv P), the cell ℓ : pr_E ⇒ α lies over the universal arrow by c. At the point (e₀, c) this gives p ℓ_t : (I ▸ I) and a cell p ℓ_t ≡ c. That is an arrow and not a square. The square is the component of u in [I, X]. To get it from ℓ one needs the map that sends f to the square from f to 1, and that is m⁺.

To get squares from ℓ one can take t with a parameter I. But t : I → T E is an arrow of T E, whose component in [I, X] is a square already. So I see no way with constant data. This is not a proof that there is none.

So `fib-as-adjunction.md` §3 is right to keep u, v and j₀. The other choices are to add the connections, or to have (lift) at cells (`cells-of-structures.md` §5). With (lift) at cells the ℓ-form is enough.

## 3. The law for pasting along the first I

> **Proposition (given (lift) at cells, S113).** m⁻ and m⁺ pasted along the first I, over their common side 1_I, give the degenerate square: const₀ → 1_I → const₁ is ≡ the arrow c ∘ pr : const₀ → const₁ of maps I → I.

*Proof.*
1. *u for 1_X.* For X := I put u_f := f ∘ m⁺ for the universal arrow f of I. This is a cell u : 1 ⇒ η ∘ cod of maps [I, I] → [I, I], with components m⁺ in [I, I] and the constant square over cod. Its comma component is invertible, because the 2-cell of m⁺ is.
2. m⁻ curries to a map M : I → [I, I] with M(0) ≡ 1₀ and M(1) ≡ c, that is, an arrow M : 1₀ → c of [I, I].
3. The interchange cell of u with the arrow M is a 2-cell in [I, I] between
   - M ; u_c, which is m⁻ followed by m⁺, and
   - u_{1₀} ; η(cod M). Here u_{1₀} is m⁺ after a constant arrow, so it is constant. And cod M is m⁻(–, 1) ≡ c. So this is η(c), the degenerate square.
4. *This 2-cell is invertible.* Its component at dom is the interchange cell of the universal arrow f with M. That is the 2-cell of the square m⁻, which is invertible by j₀ at v = −. Its component at cod is constant. Its comma component is the 3-cell that u's comma component gives at the arrow M. That comma component is an invertible cell between maps out of [I, I], so its value at any arrow is invertible. A cell of a lax cotensor is invertible if its three components are: this is the inverse of a structure, taken entry by entry. ∎

The step "invertible if the components are" uses cells between maps into [I, I] only for the direction from the cell to its components, and inverses. I expect this to need nothing from S113, since inverses of a cell of [I, I] are again found from ≡-cells. **It is the point to check.**

*What it gives.* Write fold for the first square of Proposition 2, and K for the pasting that goes back. For a square S out of (y, g f), going to (y, f) by the fold and then back by m⁺, or the other way, needs one law for each order. The law above gives the order that starts and ends at the squares out of (y, f) with a cell b g ≡ h below. Hence **P_u has a section** for T Y and for the comma projections: every arrow out of (y, f) over b ∘ g factors through u. What is missing is that the factor is unique.

*Proof.* Let S go from f to f″, with a below at the end 0 and b ∘ g at the end 1. K S is S pasted along the second I with the square k from g to 1 whose sides are b ∘ g and b, that is, m⁺ at g followed by the degenerate b. Then
```
fold · K S  =  (1_f over m⁻_g) followed by (S over (m⁺_g ; b))
            ≡  (1_f followed by S)  over  (m⁻_g ; m⁺_g ; b)          interchange of the two pastings
            ≡  S  over  the degenerate square of b ∘ g   ≡   S.      the law
```
The two pastings of a 2 × 2 array of squares agree by the coherence rule over ⟦I₂⟧ ⊗ ⟦I₂⟧. ∎

## 4. The other law

*This is (Q) of the note's §3a, which its author wrote while I was reading. We agree on where it stands. §3 above is (Q′).*

Let Z be m⁻ and m⁺ pasted along the **second** I. Its sides in the first I are c, and those in the second are constant. So Z is an endo-cell of c, given as a multimap.

> **Lemma (given (lift) at cells, S113).** Z followed by m⁺ along the first I is m⁺. And Z is idempotent. So **the second law, Z ≡ 1, holds iff Z is invertible.**

*Proof.*
- Read m⁺ as u_c, and Z as an arrow c → c of [I, I]. As in §3, the interchange cell of u with Z gives Z ; u_c ≡ u_c ; η(cod Z), and cod Z is constant. It is invertible, because its dom component is the 2-cell of the square Z, a composite of invertible ones. So Z ; m⁺ ≡ m⁺.
- Z ; Z = Z ; (m⁻ over m⁺) = (1 ; m⁻) over (Z ; m⁺), where the first Z is split as the degenerate square on 1₀ over Z. This is m⁻ over m⁺, that is Z.
- An invertible idempotent is ≡ 1. ∎

*What would finish it.*
- *Every 2-cell of ⟦D¹⟧ is invertible,* or Hom_I(0, 1) ≃ ⊤ with a parameter on the left. Z is such a 2-cell, so either is enough. The present proofs of the second (`descent-comparison-form.md` Lemma 5, `connection-marks.md` Lemma 1) use that a comma projection is a fibration, through Lemma 3 of the former and through 0 ↓ I in the latter. So **as they stand they cannot be used here.**
- *Partial result, not circular.* Hom_I(1, 1) ≃ ⊤ and Hom_I(1, 0) ≃ ∅, with parameters. (DESC) with F₀ = ∅ and F₁ = ⊤, in the comparison form, says that {1} → I is a fibration. An arrow of I that starts at 1 is then ≡ p of its lift, by v and j₀, and the lift lies in ⊤. So it is constant. Dually for arrows that end at 0.
- *And:* for every fibration F over I, transport along any w : 0 → 1 agrees with transport along c. By (DESC-maps) each point k of F₁ that is c_!(e₀) gives a map of fibrations from the glued E with fibres ⊤ to F, and w_! in E has only one value. So no family over I can tell w from c. To turn this into w ≡ c one needs the family 0 ↓ I, which is the circle again.
- The mirror image of §3, with the two factors of I ⊗ I exchanged, would give the second law. It needs descent for a cylinder ⟦D¹⟧ ⊗ R. For R = ⊤ that is the present rule, but the definition of T E would have to use the other cotensor, so Fib would be another notion.
- **(unit) at cells** (`cells-of-structures.md` §5) gives it at once: Z and 1 are two cells with the same components.

## 5. Should the restored (lift) hold in every dimension?

The question was put with (nat) at cells in mind.
- (nat) at a cell c of any dimension gives, for a morphism with entries of type ≡, one more cell of type ≡. It follows from (nat) at multimaps by currying, so it adds nothing directed. It cannot replace (lift) at cells, as `cells-of-structures.md` §4 says.
- **The universal property should be true in every dimension.** Interchange gives the components of a k-cell into a limit for every k. If the way back is there for k = 1 only, then a limit is known up to its 2-dimensional part, and the decorated model in its §3 (sketch there) can be repeated one dimension higher. So a statement for one dimension would leave the same gap in the next.
- **The rule need not mention general transfors.** The smallest form with content in every dimension is the second case there, for every j: a cell between the last entries of two structures that agree elsewhere gives a cell between the lifts, with its (unit). In terms of objects: the tensor suspension of ⟦Dʲ⟧ is ⟦Dʲ⁺¹⟧. It chooses no boundary, and it is one rule for each numeral j, as (shape) is. The transfor forms are then theorems, if the conjecture there holds.
- Its (unit) is as important as its (lift). §4 shows that the squares without uniqueness are already there, and that what is missing for T Y is only uniqueness.

## 6. Items

| Item | Owner |
|---|---|
| A reading of §3, step 4, and of the Lemma of §4 | requested from the coordinator |
| Z invertible, without comma fibrations. Settled if the comparison of S113 (b), or (lift) at cells, is assumed | "Settle chapter 8's multimap judgment" (S113) |
| The order "(DESC) over points, connections, (DESC)", §1 item 2 | "Make the kernel uniform in CaTT style" |
