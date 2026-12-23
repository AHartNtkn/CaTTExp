# Check of `pushout-homs-operation.md` §6, and of Lemma 0, Lemma E⁺ and Proposition 3

*2026-12-23, thread "Get the groupoid core by comprehension". Argument level. Read: `pushout-homs-operation.md` §6 (by "Check the strict inner interchange proof"); `wanted-results.md` §4 Lemma 0 and §5.1 Proposition 3; `invertible-cells-by-coherence.md` §4, Lemma E⁺ and its Corollary (PR 2902).*

## Verdict

| Item | Verdict |
|---|---|
| §6.1, (susp) from (N1) | **Holds**, with one input to state (P2) and the variance settled (P3) |
| §6.2, (arr-loc) | **Holds.** Step 3 rests on Lemma 0 (P4) |
| Lemma 0 (`wanted-results.md`) | **Gap in the last step.** "t with t ≡ refl contracts too" is not a contraction: t is a loop. It is Lemma E⁺, so Lemma 0 uses (eqv), and through it completeness (L1) |
| Lemma E⁺ | **Holds.** Step 1 needs the generalisation made explicit (L2) |
| Corollary: Y → [⟦D¹⟧, Y] is monic | **Holds,** given E⁺. This is the correct proof of Lemma 0 |
| Proposition 3, (cen) | **Holds** at argument level, with one step to cite (L3) |

So §2C of `core-and-points-operations.md` and §6.2 here are free of (susp), (gen) and (CONN). They use (eqv). That is legitimate, and it cannot be avoided (L1).

## `pushout-homs-operation.md` §6.1

**P1. (N1) for arbitrary maps is sound, and the descent used is the one for arbitrary maps.**
- In ∞-categories, maps over S between the cocartesian unstraightenings of F and G, which need not preserve cocartesian edges, are the lax natural transformations F ⇒ G. See Haugseng, Hebestreit, Linskens and Nuiten, arXiv:2011.08808, on lax transformations and two-variable fibrations.
- A functor out of the Gray cylinder S ⊗ I is such a lax transformation. So a fibration over S ⊗ I is the same as (X, Y over S, any map X → Y over S).
- Step 1 needs this form. The diagonal Y → Y × Y does not preserve lifts, as the note says.
- The gluing along Y ⊗ ∂I → ⊤ ⊔ ⊤ that follows is ordinary pseudo descent for a pushout.

**P2. Step 2 uses one more input than it lists: how an (N1)-glued fibration lifts higher cells.**
- In the kernel a map of fibrations preserves lifts of cells of every dimension. Over Y ⊗ I the 2-cells are the Gray squares, and E's lift of a square is the comparison cell of the diagonal.
- To say that a map E → F "preserves lifts as soon as it commutes with α", one needs that the lifts of squares in an (N1)-glued fibration *are* the comparison cells of its datum, and the same for higher cells.
- That is either part of (N1), as its action on cells, or it is (N3). So, to answer the note's question: **(N3), or a clause of (N1) that says the same, is used in step 2.** At the level of arrows, step 2 is right: preserving the lift in the I-direction makes the cell g(y) → φ_y!(a) invertible, and the pairs (g, invertible cell) over a fixed a are contractible.
- Step 2 also uses the gluing for maps, along ΣY's pushout. That is the same descent applied to maps, and the note lists it.

**P3. The variance is fixed, and it decides the cylinder.**
- For a map f over S that does not preserve lifts, the comparison runs from (transport, then f) to (f, then transport).
- In step 1, from (y′, y) to (y′, y′), by the arrow y → y′ in the second factor.
- A cocartesian fibration lifts a base 2-cell σ : p ⇒ q to p_! → q_!. So the square of the cylinder must run from "the I-direction first" to "the Y-direction first".
- After the collapse this is φ_y ⇒ φ_{y′}. So Hom(s, t) ≃ Y covariantly, and the check at Y = D¹ comes out as wanted.
- **Use the cylinder whose square runs from the I-first path to the Y-first path.** Under the project's convention for ⊗, that is either Y ⊗ I or I ⊗ Y. Define ΣY from that same cylinder. With the other cylinder, use cartesian fibrations and (N1) for them.

**P4. Step 3 (Yoneda) holds.**
- The equivalence is built from maps: 1_s ↦ the point of E_s in one direction, and step 2 at a := 1_s in the other. The composites are identities by uniqueness.
- The map at t sends y to φ_y!(1_s) = φ_y.
- Only maps are used, so there is no circle with the higher cells.

## §6.2, (arr-loc)

Steps 1 and 2 hold.
- In step 2, g on (1_a, u) runs from 1_a to u. In L its I-direction is collapsed, and the two ends i₀, i₁ : V → V ⊗ I are both sections of the projection. That gives the cell of type ≡.

Step 3 holds, and it is exactly where Lemma 0 is used.
- Two maps L → L that agree on both legs need their two cells on V ⊗ I to agree.
- Both cells are between maps that factor through V. Since constants L → [I, L] are monic, cells over V ⊗ I between such maps are the cells over V. Restricting along i₀, they agree by the construction of the cell on V.
- So §6.2 depends on Lemma 0 in the form of the Corollary, at every level. It uses (eqv) through it.

## Lemma 0, Lemma E⁺, the Corollary

**L1. Lemma 0 as written has a gap, and the gap is E⁺.**
- After contracting c′ := c and s := refl, what is left is t : c ≡ c, a loop, with a filler |t| ≡ 1.
- Neither end of the filler is a variable, and t is a loop. So no contraction step applies. "c ≡ refl for a loop" is one of the examples that the invertible-cells rule refuses, as it should.
- The pair (t, filler) is joined to (refl, refl) by Lemma E⁺, which uses (eqv).
- **Replace the last step of Lemma 0 by the Corollary of `invertible-cells-by-coherence.md` §4,** and drop "uses nothing". It uses (eqv).
- This cannot be avoided. In a model that is not complete, a loop t with |t| ≡ 1 need not be trivial. Then σ* is not monic, because the kernel pair has the extra points (c, c, refl, t, filler).
- The correction "σ* is monic but not fully faithful", now in the note, is right. The reason I gave in the first check (ev₀ ⊣ const) was wrong for the lax cotensor.

**L2. Lemma E⁺ holds. Make step 1 explicit.**
- At t = 1, the comparison ê° is built from u : |ℓ⁻¹| ≡ 1 and d₀ : |ℓ| ≡ 1, where u is made from d₀⁻¹ and the cancellation. It is to be compared with the cancellation |ℓ⁻¹ · ℓ| ≡ 1.
- This comparison is **not** a coherence over the context (x, ℓ : x ≡ x, d₀ : |ℓ| ≡ 1), because that context does not contract: ℓ is a loop.
- It is a coherence after naming the ends by variables, as for Lemma R in §3. Put g := |ℓ| and h := |ℓ⁻¹| as variable arrows x → x, and a := the functoriality cell |ℓ⁻¹ · ℓ| ≡ h ; g as a variable with a variable end. The context (x, g, h, d₀ : g ≡ 1, k, a : k ≡ h ; g) contracts: first g := 1 and d₀ := refl, then k := h ; 1 and a := refl.
- Both routes are terms over it, and they have the same value in 𝔉: in each, d₀ and d₀⁻¹ occur once and cancel, and a and a⁻¹ occur once and cancel. Then instantiate.
- Say this in step 1. "By interchange of ≡-cells" alone reads as a coherence over a context that does not contract.
- Steps 2 and 3 now use the data with two inverses, so the gap S3′ of the earlier check is closed.

**The Corollary holds,** given E⁺.
- The filler is a cell of type ≡, because the components of an invertible cell of the lax cotensor are invertible.
- The correspondence is natural in W. So the diagonal Y → Y ×_{[D¹,Y]} Y has an inverse, by Yoneda for maps.
- The higher cells follow by `brep-without-higher-cells.md` §2.

**L3. Proposition 3, (cen).**
- Steps 1, 2 and 4 hold.
- Step 3, "maps out of a product are determined by their restriction along κ", is the left-hand comparison G ⊗ ⟦Dʲ⟧ → G × ⟦Dʲ⟧ with the groupoid on the left. The note says that this comparison is invertible by the present rules. Cite that lemma at step 3. Without it step 3 would be (cen) again.
- The converse ("the source clause of spec §8.1") is terse, but correct at argument level.
- (cen) is true in Cat_ω: in a Gray square with one invertible side, the interchanger is invertible.
- The note's decision not to add (cen) until a result needs it follows from its own survey. Record it in the ledger as an open item with an owner.

## Open

| Item | Owner |
|---|---|
| L1: replace the last step of Lemma 0 by the Corollary, and say that it uses (eqv) | "Verify the repaired inner interchange proof" |
| L2: write out step 1 of E⁺ with variables for the ends | "Make the kernel uniform in CaTT style" |
| P2: (N3), or a clause of (N1) for higher lifts, named as an input of §6.1 step 2 | "Check the strict inner interchange proof", with "Settle the kernel mark judgment" (owner of (N1)) |
| P3: the cylinder for ΣY and for (N1), fixed by the convention for ⊗ | "Check the strict inner interchange proof" |
