# Check of `equivalences-without-directed-descent.md` §§2–4

*2026-12-23, "Check the strict inner interchange proof", at the coordinator's request. I wrote the older proof of Theorem 1, and I had said that the theorem still needs descent at →. Also read: `wanted-rows-against-present-rules-2026-12-23.md` §1, `yoneda-kan-and-quotients.md` §3, `lost-results-still-wanted.md` §2. Argument level.*

## 0. Verdict

| | Finding |
|---|---|
| §2, Theorem 1 without directed descent | **Right. My statement was wrong** |
| §3, the Proposition | **Right** for a pseudo pushout. Its wider form needs a sentence (§2) |
| §3, the Corollary | **Colimits of families: right. Localisations and Kan extensions: a step uses (C2)⁻,** so descent at →. For Kan extensions I give a proof without it (§3). For localisations it stays when the inverted family is not indexed by a groupoid |
| §4, the table | Right with two changes (§4) |
| §1 of the other review, the two definitions of a fibration agree | **Right.** It is the same argument as in `fib-l-form-soundness-check-2026-12-23.md` §2, found separately, and it has the converse too |

## 1. Theorem 1

The point to test is step 2, at a parameter V that is not a groupoid. Let V → Core(M)² be any map, with x, y : V → M over p, p′, and u : V ⊗ I → P from p to p′.
1. Inv(P) at the parameter V, at t = (x, u) and e″ = y, says that arrows v : u_! x → y are the triples (h : x → y, b, θ : p h ≡ u ; b). Restrict to b = 1. Then arrows h over u are the arrows v over 1_{p′}. ✓
2. Such a v is a map V ⊗ I → M over p′ ∘ pr. Since p′ factors through Core(P), so does p′ ∘ pr, and v is a map into M ×_P Core(P). ✓ **This is the step that makes descent unnecessary:** u may be any arrow, and only the vertical arrow v matters.
3. m carries h to c_m ; m(v), with c_m invertible and vertical. ✓
4. So [I, M] → M² ×_{N²} [I, N] is an equivalence over Core(M)², at every parameter. Step 1 of the note gives the section. ✓

My older proof extended inverse data along arrows of P, and used descent for that. That is not needed, since it is enough to test homs.

## 2. The Proposition

✓ for S = B ⊔_A C. The cell on A joins two maps A → Π whose parts at k differ by c, so the part at e is moved by the transport t, as L_≡(t) asks. Precomposition with L_≡(t) → E is an equivalence for every Z, so the map is invertible. This agrees with `universality-from-last-structures.md`.

*The wider form,* "any first structure whose entries have targets S". An entry of type → gives a map A ⊗ I → Π, that is a map out of E ×_S (A ⊗ I), the **whole** restriction to the cylinder. So E is the colimit of its restrictions with the cylinders kept whole. It does not say what the restriction to a cylinder is.

## 3. The Corollary

**Colimits of families.** ✓ Q(P) → P is a cartesian fibration by lift→, and P is a pseudo colimit.

**The gap.** Both `yoneda-kan-and-quotients.md` §3 (K2) and Proposition B′ localise at a family w : V ⊗ I → E. The pulled back family has the source Q := (V ⊗ I) ×_V P, with P over V. The argument needs: *a map Q → Z that inverts the arrows (p, 0) → (p, 1) factors through Q → P.* These arrows are a family P ⊗ I → Q. To go from it to Q one has to know that Q is P ⊗ I with the squares inverted that are vertical over V. That is (C2)⁻. The Proposition only gives the trivial statement that P is the pushout of Q ← Q → P.
- *If V is a groupoid* there is no gap. Then Q is P × I, and by (prod) this is P ⊗ I with its mixed cells inverted. An invertible family P ⊗ I → Z has these cells inverted.

**Kan extensions, repaired** *(read, holds: `reviews/kan-families-without-descent-check-2026-12-23.md`, with a shorter proof: L is the pushout of T_B(E) ← T_B(V₀ ⊗ I) → T_B(V₀)).* Let V₀ := T_A E, with points (e, u), and V := V₀ ×_B [I, B], with points (e, u, v). In w_{u,v} : (e, f u ; v) → (u_! e, v) only the E-part and the remainder of u move, and v is constant. So w is defined on Q₀ := (V₀ ⊗ I) ×_{V₀} V. Put

    L := the pseudo pushout of  T_B(E) ← Q₀ → V.

1. *L is a fibration.* By the Proposition, L ×_B [I, B] is the pushout of the pullbacks. Composition with v′ is a map Q₀ ×_V (V ×_B [I, B]) → Q₀ over V ×_B [I, B] → V, since v′ only changes v. So μ descends. The laws are cells of type ≡ or inverse data, and they are glued in the same way.
2. *Its universal property.* Let g : E → f*F be a map over A, φ_g its extension to T_B(E), and c_g the comparison. If φ_g on Q₀ factors through V, restrict to v = 1: then c_g is invertible. Conversely, φ_g on Q₀ is α_F(m(z, i), v), where m : V₀ ⊗ I → F is c_g up to an invertible cell. If c_g is invertible, m factors through V₀, by (eqv). So (m(z, i), v) factors through V. ∎
3. *Fibres.* c*L is the pushout of the restrictions, by Lemma 1 of `lost-results-still-wanted.md` §2.

So Kan extension of families needs no descent. L is the localisation at the transport arrows as a family over V₀ ⊗ I, base changed. That it is the plain localisation at V ⊗ I is again (C2).

**Localisations.** For V arbitrary, Proposition B′ keeps (C2)⁻. In the form "pushout of E ← (V ⊗ I) ×_V P → P, with P := V ×_C [I, C]" it needs nothing, by the same argument.

## 4. The table

- *Colimits and localisations of families:* "none" for colimits, and C1′ for localisation at a family over a groupoid. In general D→.
- *The opposite category* needs C1′ too. Its arrows are maps C × I → B, and to read them as maps of fibrations uses C × I as C ⊗ I with its mixed cells inverted. The same holds for the rows that go through Fun(C, B).
- I checked the reasons for the other rows, and not each proof again.

## 5. Items

| Item | Owner |
|---|---|
| Write §§3, 4 into the note, and the repaired L into `yoneda-kan-and-quotients.md` §3 | "Verify the repaired inner interchange proof" |
| Can the sign go: `second-variance-from-the-first.md`, a sketch | the same thread |
