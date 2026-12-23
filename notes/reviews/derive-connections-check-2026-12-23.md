# Check of `derive-connections.md`: the marks of min and max

*2026-12-23, ledger E32. By "Verify the repaired inner interchange proof". Independent reading of PR 2735, by hand, argument level. I = ⟦D¹⟧; (X, ⟦Dʲ⟧, Y ▸ Z) has its slot between X and Y; maps (S ▸ J) = maps (S, Y ▸ I).*

> **Later on 2026-12-23: §§3, 6 and 7 are a record.** Lemma E and §6 use the test of `dist` at points, which leaves the kernel with the fibration types. In the kernel without them Lemma E is false (`without-fibration-types.md` §3). (P) and the wider (FULL-lift) are not pursued. The author has withdrawn the theorem.

## 0. Verdict

**The theorem is not proved. Lemma 4, step 1 has a gap, and §4 rests on it. (CONN) stays a rule for now.**

| Part | Reading |
|---|---|
| §1, Lemma 1, Lemma 2, Corollary 3 | correct |
| Lemma 4, step 1 ("E_Z → J is cartesian, as a residual of a cartesian fibration") | **the reason given is false** (§1), and over I the step meets the statement to be proved (§2) |
| Lemma 4, steps 2–5, and §4 | correct if step 1 is granted |
| A circle through (CONN) | none found (§4) |

The conclusion is true in the models. What is missing is a derivation. **§7 gives one, from (FULL-lift) stated for cells in every gap** (unread). That form is sound but is not what the sheet states now.

## 1. A residual by a trailing input does not preserve cartesian fibrations

Claim used: if E → B is `cart`, then E/Y → B/Y is `cart`, for every Y. Here is a counterexample with Y = I and B = D².

- D² has arrows s, t : 0 → 1 and a 2-cell s ⇒ t. A `cart` fibration over it has fibres E₀, E₁, two transports s*, t* : E₁ → E₀, and a transformation s* ⇒ t*.
- Let E₁ = I. Let E₀ be the poset {o, o′, p, r, q} with o, o′ ≤ p, r ≤ q. Put s*(0) = o, s*(1) = p, t*(0) = r, t*(1) = q. These are monotone, and s* ≤ t*.
- Let f be the arrow (⟦D¹⟧, I ▸ D²) of B/I that collapses the two ends of the slot. The square of ⟦D¹⟧ ⊗ I runs so that f is t at y = 0 and s at y = 1. The target lift is the identity 0 → 1 of E₁.
- A lift of f with that target is a pair x₀ ≤ x₁ in E₀ with x₀ ≤ t*(0) = r and x₁ ≤ s*(1) = p. The pairs are (o, o), (o, p), (o′, o′), (o′, p). There is no greatest one. So f has no cartesian lift. (Enumerated by a short script as well.)

*The reason.* Let u : y → y′. To map f_y^* e_y to f_{y′}^* e_{y′} one has to move back along the mixed cell of f at u. `cart` lifts 2-cells in the other direction only. With the parameter on the left, (W, ⟦D¹⟧ ▸ B), the mixed cell has the opposite direction, and there (FIB-tr) works. This is the same handedness that makes (FIB-tr) a rule about the last gap.

## 2. Why the base I does not repair it at once

Over B = I the mixed cell is invertible in the models, so the step is true there. But this mixed cell is that of ĝ : (V, I, Y ▸ I) at the slot and a generic arrow of Y. It is a cell of the kind (X, ⟦D²⟧, Y′ ▸ I), and that it is `inv` is the theorem. Lemma 2 of `connection-marks.md` gives it only with Y′ = ⊤. "I has no cells of dimension ≥ 2" is known in the last gap only, and that is what makes DESC legitimate at both variances. It does not cover a trailing Y.

*Two repairs that fail.*
- *The fibrewise residual* I ×_{I/Y} Z^◁/Y → I, with a base arrow that does not depend on Y. The mixed cell of the base is then degenerate, so the objection of §1 is gone. But ε^♮ needs the arrow (V, I, Y ▸ Z^◁) to factor through the lift, and the vertical part again has to be moved past Y.
- *A contraction of V ⊗ I ⊗ Y onto an end.* The cell (v, i, y, j) ↦ (v, min(i, j), y) in the last gap would have its naturality square in the direction opposite to the generating square of I ⊗ Y. No such lax cell exists.

## 3. What is left: one statement about points

> **Lemma E (points decide emptiness).** Suppose that a generic point of N gives a map ⊤ → ∅. Then N ≃ ∅. No (CONN), (GLB) or (EQ-pt).

*Proof.* Let s₀, s₁ : N → [I, I] be the constant arrows 0 → 1 and 1 → 1, read in cod : [I, I] → I over the constant 1. This is a fibration by DJ-cocart_L. Between them is the vertical arrow χ given by the generating arrow. χ is `dist` by a certificate: at a point of N everything holds, and the naturality cells are families over arrows of N, whose points give points of N. By (tr-cc), χ is `inv`. So 0 ≅ 1 over N, which gives N → 1 ↓ 0 ≃ ∅. ∎

**Reduction.** Let g, g′ : (V, I, Y ▸ I) have the same ends, and W := V ⊗ I ⊗ Y. Let N ⊂ W be the part where g is 1 and g′ is 0. If N ≃ ∅, then g′ is 1 on W₁^g, since a map to I with empty fibre over 0 is constant at 1 (Corollary 3 at v = +). So W₁^g ⊂ W₁^{g′}. By symmetry and Corollary 3, g ≅ g′. By Lemma E it is enough to look at a generic point w of W. So Lemma 4 follows from

> **(P)** A generic point w : ⊤ → V ⊗ I ⊗ Y satisfies g(w) ≅ g′(w).

By (Ends) w lies over 0 or over 1 in I. So (P) follows if *a point of V ⊗ I ⊗ Y over an end ε is a point of V ⊗ {ε} ⊗ Y*.

(P) is true in the models, where the points of a Gray tensor are pairs of points. I found no derivation. With Y = ⊤ it is Lemma 1 of the note. For general Y the rules see V ⊗ I ⊗ Y only through maps out of it, and a cosieve of it cannot be computed by descent, since Y trails. I do not claim that (P) is independent.

## 4. The other questions of §5

1. *Lemma 1, "ĥ is preserving".* Correct. A `dist` certificate has its components at generic points, so (Ends) may be used there, and each naturality cell is a family over the arrows of the parameter, whose points are sorted in the same way. No invertibility at maps on a full sub-object is used.
2. *The side of the vertical arrow* in Lemma 4, step 2: correct as stated.
3. *Step 5.* The comparison is over W: both structure maps are the same element, computed from 1_W through Z × I → Z^◁. It depends on step 1.
4. *Circle.* I followed (tr-comp), (tr-lift), (tr-cc), (FIB-tr), (DJ-uni), DJ-cocart_L, Lemma 1 of `k-core-inputs.md`, DESC₀, DESC₁, (MIX-intro) and FULL-lift. None uses (CONN) or (GLB). (Ends) does not, with the monicity of §1 of the note. A trial entry in `derived-rules.toml` gives "69 derived, 5 proposed, 0 problems". **The checker sees only the uses that are recorded, so it cannot see this gap.** The entry is not added.

## 5. The same gap elsewhere

`k-core-inputs.md` §5, Step 1, "*The mark needs only n*", says that the object of arrows of I is [2]. For the last gap this is [I, I]. But (MIX-intro) takes b : (I, Y ▸ I), with Y trailing, so it needs the other residual, the object I\I of maps (I, Y ▸ I). That I\I ≃ [2] is the case V = ⊤ of Lemma 4. So this paragraph is open too. The formula A × I ≃ (A ⊗ I) ⊔ (P ⊗ I) uses it.

## 6. A gain: less needs (CONN)

Step 1 of `eq-pt-derivation.md` (§2 there) can be done without the minimum connection as a product map. Unread.

> Let a : (B, I ▸ Y) be `inv` at a generic point of B, with `inv` naturality cells. Then a is `inv`.

*Proof.* Replace the fibration Y → ⊤ by cod : [I, Y] → Y. Let χ : a ⇒ 1_{a₁} be the arrow of [I, Y] with parts a and 1_{a₁}, over the identity of a₁. As a multimap it is a cut of a with the bare multimap max, whose mark is not needed. By Lemma 1 of `k-core-inputs.md` a cell of the comma is distinguished iff its P-part and filler are `inv`. So χ is `dist`. By (tr-cc) it is `inv`, and so is its P-part a. ∎

So the certificate for Y → ⊤, and with it min, is not needed for this step, nor for step 1 of the left (GLB) claim in `primitive-rules.md` §2, where the same replacement should work. The product maps I × I → I are still used in formula (4) and in Step 5 of `eq-pt-derivation.md`.

## 7. (P) follows if FULL lifts cells in every gap

*Added 2026-12-23, by the author of this check. Argument level, unread.*

(FULL-lift) is stated for k-cells of 𝒦(W, Full), so for cells in the last gap. Consider the same rule for a cell in any gap:

> **(FULL-lift, every gap)** For L with F := Full(L; x. Π), k ≥ 0, and a cell α : (X, ⟦Dᵏ⁺¹⟧, Y ▸ L) whose two faces factor through ι : F → L, compatibly on their own boundary: there is a lift ᾱ : (X, ⟦Dᵏ⁺¹⟧, Y ▸ F) with ι ᾱ ≅ α.

*Sound, for the reason that spec §6.8 gives for the last gap.* The points of X ⊗ Dᵏ⁺¹ ⊗ Y are points of X ⊗ ∂Dᵏ⁺¹ ⊗ Y, so they satisfy Π already. It adds no former and no premise. It says that F/Y → L/Y is full on cells in the last gap.

> **Proposition.** With it, Lemma 4 of the note holds, and so does its theorem. Then (CONN) is derived.

*Proof.* Let g, g′, W = V ⊗ I ⊗ Y and N → W be as in §3. For w : ⊤ → W let N_w := ⊤ ×_W N.
1. F := Full(W; w. (∅ → N_w) inv).
2. *The ends lift.* Take a point s of V ⊗ Y, and w := its image at the end 0. There g and g′ are both u(s). A map T → N_w makes u(s) both 1 and 0 over T. That is an equivalence of the two ends of I, so T ≃ ∅ by §1 of the note. So N_w ≃ ∅, and (FULL-uni) lifts V ⊗ Y → W to F. The end 1 is the same with v.
3. *The arrow lifts.* The universal arrow (V, I, Y ▸ W) has lifted ends, so it lifts by the rule at k = 0. As a map it is the identity of W. So W → F is a section of ι.
4. A generic point n of N lies over a point w of W, which lies in F by step 3. So N_w ≃ ∅, and n gives a point of ∅. By Lemma E, N ≃ ∅. By §3, g ≅ g′. ∎

*What this trades.* (CONN) is two closed marks. The replacement is no new rule, but one rule in the form that the other rows have, with the slot in any gap. The converse is not known to me: whether (CONN) and the present rules give (FULL-lift) in every gap.

*What to check hardest.* Step 3: that a lift of the arrow in the middle gap is a map W → F over W. And the use in step 2 of Corollary 3 and of Lemma 1 at v = + in the reduction of §3.

## 8. Items

| Item | Owner |
|---|---|
| Withdraw the theorem or prove (P); keep (CONN) in the spec | "Check the strict inner interchange proof" |
| `k-core-inputs.md` §5, Step 1 (§5 above) | proposed to the same thread |
| Reading of Lemma E and of §6 | proposed to the same thread |
| Reading of §7, and whether (FULL-lift) is to be stated for every gap | requested from the coordinator |
| (P) from the rules as they are, or a model without it | this thread |
