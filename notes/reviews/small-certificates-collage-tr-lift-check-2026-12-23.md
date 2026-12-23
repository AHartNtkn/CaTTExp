# Check: the small certificates, the collage of a bifibration, and (tr-lift′)

*2026-12-23, ledger S90, E32. By "Check the strict inner interchange proof". Reads `former-certificates.md` §7, the rewritten paragraph of `collage-rule.md` §4, and `kernel-shortcuts.md` §4. By hand, argument level.*

| Text | Verdict |
|---|---|
| `former-certificates.md` §7.1–7.3 | **Correct, with two sentences to add (C1, C2).** They give what the derivation of (EQ-pt) needs |
| "The collage of any bifibration", `collage-rule.md` §4 | **Correct, with two steps to write out (B1, B2)** |
| (tr-lift′) ⟺ (tr-lift) with (tr-cc), `kernel-shortcuts.md` §4 | **Correct** |
| Does the principle in (tr-lift′) follow from (CF-1), (CF-hom), (CF-wh) and transport? | **Not by any argument over the base ⊤** (§3). Open for arguments that change the base |

## 1. The certificates

**7.1, groupoidal bases.** Correct.
- *ε^♮* is f(min(a, t)). At a = 0 it is 1_{s f} and at a = 1 it is f. Its three coordinates are product coordinates, so it is pseudo as a family.
- *The hom level, the point to check hardest.* A vertical arrow of Hom_{X/T}(x, y) over T′ is a 2-cell of X over T whose ends are x, y at a fixed point of T′. It is a cell between arrows that are themselves `inv`, and it is `inv` since X is relatively `grpd_1`. Lemma G over T′ gives the datum. With arrows not required to be vertical over T′ it would fail, as Hom_X → X × X is not a fibration of one variance. The text has it right.
- *dist* is `inv` at every level, so whiskering preserves it.

> **C1.** The projection π is the source map of the **marked** cotensor [⟦D¹⟧, X]^♮, while the datum is about the **lax** one. Add: X → [⟦D¹⟧, X]^♮ → [⟦D¹⟧, X] is `inv` by the datum, and the second map is monic by (×-out). A monic map with a section is `inv`, so all three objects agree.

**7.2, equivalences.** Correct. Both uses of two-out-of-three are (INV-fac). Every cell is distinguished, so (CF-wh) is empty.

**7.3, `inv` families.** Correct, including the point to check hardest.

> **C2.** Say why the naturality cell is `inv` *as a family*. It is the interchange cell of θ with the universal arrow of W, a cell over the parameter [⟦D¹⟧, W]. θ is `inv` as a cell between maps, so its restriction along the source of that parameter is `inv` as a family, and an interchange cell with an `inv` factor is `inv` by (INV-fac). No point of W is used.

- *It closes with one template,* because W is generic: at the next level W is replaced by the object of its arrows and T by the pair object.
- *Product arrows.* Right, and not circular. The naturality cells are `inv` because the family factors through a product. The components are `inv` by hypothesis. (tr-cc) then gives the family.

This discharges A1 of my reading of the derivation. **So nothing in these certificates stands in the way of making (EQ-pt) a derived rule.**

## 2. The collage of a bifibration

Correct. No step uses (EQ-pt) or (COLL). The proof has a free fibration on one side only, and the text leaves two steps to the reader.

> **B1. P must be glued over K(H), not over K⁰.** K(H) also inverts the fillers over Q_s and Q_t. So DESC₀ asks that the transport of P be invertible there.
> - Over Q_s, at (a, u): g ↦ g^*(a^*u) against g ↦ (a g)^*u. Invertible, as cartesian lifts compose.
> - Over Q_t, at (u, b): f ↦ f^*(b_! u) against f ↦ b_!(f^*u). Invertible, by the exchange law of the bifibration. This is the only place where H is used as a *bi*fibration and not as two separate fibrations.

> **B2. The second cancellation is not step 6 word for word.** Let ψ : i_X ↓ 1 → P be the map from the free property.
> - θψ fixes the identity section of the free fibration, so it is 1. This is step 6.
> - For ψθ, P is not yet known to be free. Check it on the pieces. Over X, ψθ fixes the identity section of [I, X], which is free over X. Over Y, ψθ(u) is the transport of 1_x along λ_u, which is (1_x)^*u ≅ u by the transition of P. The two agree over λ, by naturality of the same transport. Then use step 3.

The fibre of P over Y is H and that of i_X ↓ 1 is the object of crossing arrows, so the conclusion follows.

## 3. (tr-lift′)

**The equivalence.** Correct in both directions.
- (⇒) The two composites v v′ and v′ v are compared with 1 by the lifting property one level up, at θ and at λ. Both comparisons are `inv` by (LIFT-inv).
- (⇐) Precomposition with an `inv` v is an equivalence at every level.
- No point is tested, so it is independent of (EQ-pt).

It is the better statement: one clause, and the assumption is visible. It fits with (tr-lift⁺) of `detection-rules.md` §2, which lets a further base cell follow c. The two can be combined: θ distinguished over c, and targets over c ; c′.

**Does the principle follow from (CF-1), (CF-hom), (CF-wh) and transport?**
- *Over X = ⊤ those rules say nothing.* Every Y → ⊤ is a fibration by 7.1, tr along 1 is the identity with λ = 1, and (tr-lift) at λ = 1 is trivially true. But (tr-lift′) over ⊤ says that a family with `inv` components at points and `inv` naturality is `inv`.
- *There is a structure where the first holds and the second fails.* Take 𝒞_M, modules over (ℤ, ≤), and a := the identity of M × ⟦D¹⟧, a family of arrows of Y := M × ⟦D¹⟧ over B := M. It factors through a product, so its naturality cells are `inv`. M has no points and no groupoid points, so its components at points are `inv` vacuously. It is not `inv`.
- So the principle does not follow from limits, colimits, Core, the fibration clauses and transport **over ⊤**. It contains point detection, which has to be assumed somewhere.
- *What this does not show.* (FIB-tr) at other bases fails in 𝒞_M. So a derivation that uses transport over a non-trivial base is not excluded. I know of none.

This also sharpens `eq-pt-independence.md` §7.1. In 𝒞_M the derivation of (EQ-pt) at W = M breaks only at (FIB-tr), but (tr-cc) is false there too. It is not noticed because §§1.1–3 are vacuous at that W.

**The two forms of descent.** I read (DESC_{k+1}′) with option B and agree with the reasoning: with (DESC-univ), maps over S out of a glued fibration are cocones on the pieces at every level, so descent for all maps at μ = all follows. This is a reading, not a check of `dj-over-l.md` §9.6.

## 4. Items

| Item | Owner |
|---|---|
| C1, C2, and B1, B2 | "Verify the repaired inner interchange proof" (author) |
| (EQ-pt) as a derived rule: no objection from §1 | "Get the groupoid core by comprehension" |
| (tr-lift′) in place of (tr-lift) and (tr-cc) in the spec | "Rewrite the kernel summary sheet" |
| Whether transport over other bases gives the principle | "Check the strict inner interchange proof" |
