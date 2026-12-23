# Reading of `primitive-rules.md` §§2–4, and the (GLB)/(CONN) circle

*2026-12-23, by "Get the groupoid core by comprehension", at the coordinator's request. Argument level. I read the note against spec §3.3, §6.9 (the derived Core rules), the sheet's (G-abs), (tr-cc) in chapter 9, `former-certificates.md` §§7–8, `connection-marks.md` and `reviews/components-test-check-2026-12-23.md` §4.*

## Verdict

**No circle, but only one of the two can go.** There are three things: (GLB) on the left, (GLB) on the right, and (CONN). The dependencies are:

- §2 of this note: (GLB) on the left follows from the min connection's mark, through the certificate for Z → ⊤ (`former-certificates.md` §7.1, whose ε^♮ is f(min(a, t))).
- `connection-marks.md`: the connections' marks follow from (GLB-Σ) on the **right** parameter alone. Its proof of the theorem says "The restriction of X is not needed", and its Lemma 3 handles an arbitrary X. The case Y = U′ uses the source clause (line 2 of the order), which comes from Core and (G-abs). Spec §6.9 derives Core with (MIX-intro) at an unrestricted X (the premise of (CORE-uni) is at a generic X). So no left (GLB) is used.

So the order "right (GLB), then the connections, then §2, then left (GLB)" is a real order, not a circle.

**Both cannot go at once.** If (CONN) and (GLB) on both sides are all removed, nothing gives the min connection's mark. §2 needs it, `connection-marks.md` needs the right (GLB), and §2 does not dualize (the note's own remark: no duality of the kernel reverses ⊗). The only other route to mix(I | I) is (MIX-intro) with arbitrary X and Y. That is `tgt` at (1, 1), line 7 of the order, and it comes after (EQ-pt), which uses §7.1. So that route is a circle. No model separating the three is known. The question "is mix(I | I) for min derivable from the rest" is therefore open (standard 1). It is item Q below.

**Which one to keep: (CONN).** If §2 holds, the choice is between:

| Keep | Kernel has | Use of (GLB) left |
|---|---|---|
| **(CONN)** | two closed marks, and no premise with a restricted parameter anywhere | none: §2 replaces every left use |
| (GLB-Σ) on the right | one restricted-premise form, used only to prove two marks | none |

With (CONN) kept, the restricted-premise form leaves the kernel. `connection-marks.md` then proves that (CONN) and right (GLB-Σ) are equivalent over the rest, which is a theorem and not a removal. So the spec change held at "Derive groupoid marks from the core" changes as follows. It should **not** remove (CONN). It should remove (GLB) from (MIX-intro) on both sides, once §2 is checked. If §2 fails, the earlier change stands: (GLB-Σ) on both sides, and no (CONN).

## §2: correct, with P1–P3

The three "check hardest" points.

1. *Verticality.* The template's naturality is over V₁ = [I, V]_T, the arrows vertical over T. In step 3, T is the pair object (W × Z) × (W × Z), so a vertical arrow of the hom fibration fixes both ends. This is the hom clause (CF-hom) at the generic pair, as `former-certificates.md` §5 reads it. It holds.
2. *The form of (G-abs).* The sheet's (G-abs) takes G with its `grpd_1` datum, q : Y → G and r : P → Y, and lifts sections given at the generic point g. Take G := U, Y := W₁ ×_T U and P := the object of inverse data (cells, the inverse and the two cancellations, all limits over Y). The fibre Y_u is the pullback along u. It is an object in the context u, so the second premise can be instantiated with A := Y_u and a := its universal family ΣY_u → W, with poles x_u and y_u. This is the data form (G-abs) accepts. It holds.
3. *Core.* Spec §6.9 lists the inputs of (CORE-uni), (CORE-cons), (CORE-tail) and (CORE-grpd). The only (MIX-intro) is at a generic X, with no (GLB). Lifting a point of T to Core(T) is (CORE-uni) at W := ⊤, with a trivial premise. It holds.

Precisions:
- **P1 (n ≥ 2).** Step 4 applies (tr-cc), which is about 2-cells pr₀ ∘ s ⇒ pr₁ ∘ T, so it is about 1-cells θ between maps. For an n-cell, first curry n − 1 dimensions into the cotensor Z^{⟦D^{n−1}⟧}, a limit, so the certificate for Z → ⊤ still applies. Or say that the claim is at n = 1 and that higher cells follow by (S-conj). Either way, state it.
- **P2 (the claim covers every left use).** (GLB)'s premises are at X := U and X := U ⊗ ΣA, with U `grpd_1`. The claim's premises are the cases U := ⊤. So every proof that meets (GLB)'s premises meets the claim's. The left uses on main are: (EQ-pt) step 4 (`eq-pt-derivation.md`), (GRPD-intro-rel) in `groupoid-core.md` (E27 kernel term), `grpd-k-cotensor.md` item G (iv), and `k-core-closure.md` (K1). K1 still cites "SUB-uni's tail premise", which is gone. Its test is a left use, so the claim covers it, but the citation is stale. Say in §2 that the claim subsumes these uses, and list them.
- **P3 (the translation for (MIX-intro)).** "Take θ := the square … curried on the right, so that it is a family over [I, A] in the last gap" needs (×-out) and the source clause to move W′ to the right, as in Lemma 3 of `connection-marks.md`. Name those steps, because they are line 2 of the order and must not use (GLB).

## §3: correct

The derivation of (A1) from (a′) checks: s ∘ tt = r ∘ (u, tt) = c ∘ (u, 0 ∘ tt) ≅ u, and the initiality of the unit does the rest. The direction (a′) ⇐ (CEN) + (A1) is `residual-beta-gap.md` §3.4. So it is (a′) that goes. One fix: here I names the unit, while in `connection-marks.md` and §2 of this note it is ⟦D¹⟧. Use another letter for the unit.

## §4: correct

In the condensed model with global points, the discontinuous section breaks (G-abs). The collapsed G ⊗ I breaks (tr-lift) at a general χ. FULL holds by the sheaf F. The other rules are statements about all objects, and they hold with constant shapes. One addition: FULL also needs (FULL-lift) on cells. That holds for the same reason, since F is a subsheaf closed under the cells whose boundary lies in it. The open question as stated in the note (a model with (tr-lift) at every χ and no (G-abs)) is correct, and it is its owner's item.

## Open items

- **Q.** Is mix(I | I) for min derivable without (CONN) and without (GLB) on either side? A disproof needs a model with I posetal internally, where the connection's square is not a map out of I × I. Owner: "Check the strict inner interchange proof" (author of both notes).
- §2 P1–P3, the letter for the unit in §3, and the stale K1 citation in `k-core-closure.md`. Owner: the same thread.
- The spec change at "Derive groupoid marks from the core": keep (CONN), and remove (GLB) from (MIX-intro) once §2 is checked with P1–P3. I count this reading as the check, unless P1 turns out to need more than the currying.
