# The comparison (universal) at → from descent, directly

> **Reading path:** Superseded as a route to (universal) by [`descent-is-effectivity.md`](descent-is-effectivity.md) §§1–2, which uses no descent. Kept because Lemma 2 step 1 is the cited proof of (lax-sq) (S113), and Lemma 1 is cited by `second-variance-from-the-first.md`.

*2026-12-23, ledger S109. Thread "Check the strict inner interchange proof", found while reading (C2). Argument level, **read, correct** (`reviews/universal-from-descent-check-2026-12-23.md`), with its precisions U-1 to U-4 written in; §§1, 2 also in `reviews/wanted-rows-against-present-rules-2026-12-23.md` §2. Step 2 of §4 was replaced after that reading. For the sheet of PR 3267: (DESC), (DESC-maps), both variances; (lift) and (unit) at arrows into a limit, so that commas, free fibrations and base changes are fibrations (`fibrations-from-cells.md`); (img), and (cells) for (E′).*

## 0. Result

> **Theorem.** Let E → S be a fibration over S := B ⊗ I, with ends E₀, E₁ over B and transport t : E₀ → E₁. Then L(t) → E is invertible.

L(t) is that of `descent-comparison-form.md` §1: E₀ ⊗ I with the squares at vertical arrows inverted, glued to E₁ along t. So (DESC) and (DESC-maps) give (universal) at →, which is what `descent-forms-translation.md` §1 needs.

The proof is one use of encode–decode. It does not use (C2), (COLL′) or the collage lemma (§5.1 of `universality-new-kernel.md`), and it gives (C2) and that lemma back (§5). (universal) is not used, so there is no circle.

*Notation.* m_e : e → t(e) is the arrow of L(t) or of E at e : E₀. For a : e → e₁ in E₀ write a = ā ∘ λ_{pa}, with λ_{pa} : e → (pa)_!e the lift of pa and ā vertical (N3, `alpha-lift-cocartesian.md`). For u in x ↓ B, u_!e is the transport. "Free on g : Y → E₁" is Y ↓ E₁ → E₁, the free fibration. e is the generic point of the whole end E₀, so everything is a family over W := E₀.

## 1. The arrows of S

> **Lemma 1.** From the end 0 of S, arrows (x, 0) → (y, 0) are arrows x → y of B, and arrows (x, 0) → (y, 1) are pairs x → z → y of B, through (u, v) ↦ (v, 1) ∘ c_z ∘ (u, 0). From the end 1, arrows (x, 1) → (y, 1) are arrows x → y, and there are none to the end 0.

*Proof.* Glue C over S by (DESC) at → from x ↓ B over the end 0, the free fibration on x ↓ B → B over the end 1, and the unit η : x ↓ B → (x ↓ B) ↓ B. This η is any map over B, not a map of fibrations. Let F be a fibration over S with transport s. By (DESC-maps) a map of fibrations C → F is
- a map of fibrations x ↓ B → F₀, that is a point f of F₀ over x;
- a map of fibrations out of the free one, that is a map g : (x ↓ B) → F₁ over B;
- a cell g ≡ (u ↦ s(u_! f)).

The pair of g and the cell contracts. So maps C → F are the points of F over (x, 0). By the encode–decode lemma C is (x, 0) ↓ S. From the end 1 take ∅ over 0 and x ↓ B over 1. ∎

This is (3) of the researcher's proof, H_{B⊗I} ≃ [I, B] ×_B [I, B], without the collage of a bifibration.

## 2. Fibrations over L(t)

Let V be the object of vertical arrows of E₀. L(t) is glued by pseudo pushouts from E₀ ⊗ I, E₁, and V ⊗ I along V ⊗ ⟦D²⟧ → V ⊗ I, the collapse of the 2-cell.

> **Lemma 2.** A fibration F over L(t) is given by fibrations F₀, F₁ over E₀, E₁ and a map s : F₀ → t*F₁ over E₀ with s ∘ d_! ⇒ t(d)_! ∘ s invertible for vertical d. Maps of fibrations over L(t) are pairs of maps of fibrations over E₀ and E₁ with a cell of type ≡ joining them to the transports.

*Proof.* By (DESC) at → and ≡ this holds before the attachment of V ⊗ I. For the attachment, let G be a fibration over V ⊗ ⟦D²⟧ in which the cell between the two transports r₀, r₁ : G₀ → G₁ is invertible. *Claim: G is pulled back from V ⊗ I.*
1. ⟦D²⟧ is I ⊗ I with two opposite sides collapsed. Indeed a map W ⊗ I ⊗ I → T is an arrow of the limit [I, T], so by (lift) and (unit) at arrows it is (k₀, k₁, φ). Collapsing the sides makes k₀ and k₁ identities, and φ is a map W ⊗ ⟦D²⟧ → T. By (DESC) at ≡, fibrations over V ⊗ ⟦D²⟧ are those over (V ⊗ I) ⊗ I that are constant on the collapsed sides. So G is one of these. By (DESC) it is two fibrations H₀, H₁ over V ⊗ I, glued from r₀ and r₁, and any map h : H₀ → H₁ over V ⊗ I that is the identity at the ends.
2. h is fully faithful. By Lemma 1 a crossing arrow of V ⊗ I is v ∘ c ∘ u. By N3 the arrows of H_j over it, from f to y, are the vertical arrows v_! r_j(u_! f) → y. h acts on them by composing with the given cell between r₀ and r₁, which is invertible. On the other arrows h is the identity.
3. The core of H₁ lies in its ends ((Ends), `collage-equivalence-new-kernel.md` §6), so it lifts to H₀. By (E′) h is an equivalence. It is then a map of fibrations (Lemma E of `descent-finite-colimits.md`).
4. So (H₀, H₁, h) ≃ (H₀, H₀, 1), and this one is pulled back along the collapse, since the composite of the collapses (V ⊗ I) ⊗ I → V ⊗ ⟦D²⟧ → V ⊗ I is the first projection.

*Maps.* Maps between two fibrations pulled back along the collapse are, by (DESC-maps) over (V ⊗ I) ⊗ I, pairs h₀, h₁ with h₀ ≡ h₁. So they are the maps over V ⊗ I (H5 of the check of the homs note), and the attachment adds no datum and no condition. ∎

*Why this has to be proved.* The earlier (DESC₀) had data for a marked 2-cell in the index. The present (DESC) glues along one arrow or one ≡ only.

## 3. The arrows of L(t) from the end 0

Let Φ : (pe ↓ B) → E₁ be u ↦ t(u_! e). Define C over L(t) by Lemma 2:
- C₀ := e ↓ E₀, and C₁ := the free fibration on Φ, with objects (u, k : t(u_!e) → y);
- the map C₀ → t*C₁, a ↦ (pa, t(ā)).

The condition holds: for d vertical, da has the image pa and the vertical part d ∘ ā, and t(d ∘ ā) ≡ t(d) ∘ t(ā).

> **Lemma 3.** C is (e, 0) ↓ L(t), with (u, k) read as k ∘ m_{u_!e} ∘ λ_u.

*Proof.* Let F be a fibration over L(t), with transport s along m. A map of fibrations C → F is
- a point f of F₀ over e, as above;
- a map g : (pe ↓ B) → F₁ over Φ, since C₁ is free;
- a cell σ of type ≡ between the two maps out of e ↓ E₀

      A(a) := s(a_! f)     and     Ψ(g)(a) := t(ā)_! g(pa).

It is enough that for given f the pairs (g, σ) form a contractible object.
1. Restriction along u ↦ λ_u sends a map A′ out of e ↓ E₀, over t, to a map ρ(A′) out of pe ↓ B. As λ_u has the vertical part 1, ρ(Ψ(g)) ≡ g.
2. Every A′ has a comparison κ : t(ā)_! A′(λ_{pa}) ⇒ A′(a), its value at the arrow ā : λ_{pa} → a of e ↓ E₀. This, and a ≡ ā ∘ λ_{pa}, use Inv(P) of the fibration as a whole map, at every parameter. So κ : Ψ(ρ(A′)) ⇒ A′, naturally in A′.
3. Let 𝒜 be the sub-object of the A′ with κ invertible. It is monic. Ψ(g) is in 𝒜, and on 𝒜 both composites of Ψ and ρ are the identity, by cells natural in g and in A′. So Ψ is an equivalence onto 𝒜.
4. A is in 𝒜: a_! f ≡ ā_!(λ_! f), and s commutes with the transport along the vertical ā, by Lemma 2.

So the pairs (g, σ) are the fibre of Ψ at a point of 𝒜, which is contractible. By encode–decode C ≃ (e, 0) ↓ L(t). The generator 1_e goes to 1, and the reading of (u, k) follows by transport. ∎

From the end 1: ∅ over E₀ and y ↓ E₁ over E₁ give (y, 1) ↓ L(t) in the same way.

*A remark on step 3.* That ρ Ψ ≡ 1 is not enough, since a section need not be monic. The comparison κ is what makes it one.

## 4. The theorem

1. *The arrows of E.* By Lemma 1 and N3, arrows (e, 0) → (y, 1) of E are pairs of u : pe → z and an arrow t(u_!e) → y of E₁. Arrows between points of one end are those of E₀ or E₁, and there are none from 1 to 0. So L(t) → E induces an equivalence on arrows from an end to an end: it sends k ∘ m ∘ λ_u to the same composite.
2. *It is enough to test arrows between objects.* By `smallest-type-theory-comparison.md` §3.1, a map is an equivalence if it is one on arrows over the core of its source, and the core of its target lifts. The cores of L(t) and of E are those of the ends: for E this is 3, and for L(t) the same argument applies, since {0} → I is a cartesian and {1} → I a cocartesian fibration (the first without the cartesian variance of descent: `descent-is-effectivity.md` §4, consequences of Lemma 4), so that pulling back to an end preserves the pushouts that make L(t). So 1 is what is needed.
3. *Objects.* The core of E lies over Core(S), and S lies over I. By (Ends) and E ×_I {j} = E_j it is Core(E₀) ⊔ Core(E₁), which lifts to L(t).
4. So L(t) → E is invertible. ∎

The cartesian statement is the image under the total dual, which reverses cells of every dimension and keeps the order of ⊗. All inputs hold in both variances.

## 5. What follows

- **(C2).** For a fibration G → B take E := (B ⊗ I) ×_B G. Its transport is 1. So G ⊗ I with its vertical squares inverted is (B ⊗ I) ×_B G.
- **The collage lemma, §5.1 of `universality-new-kernel.md`.** E is ((B ⊗ I) ×_B E₀) ⊔_{E₀} E₁: put (C2) into the theorem.
- **(COLL′)** is not needed for either.

## 6. Inputs, and what to check

| Input | Where |
|---|---|
| Encode–decode for a family of sources | `descent-and-what-it-gives.md` §2, checked |
| N3, lifts are cocartesian in families | checked; its shape input is now (lift) at arrows |
| (Ends), and (B ⊗ I) ×_I {j} ≃ B | `collage-equivalence-new-kernel.md` §6 and K §2, checked |
| (E′), from (cells) | `one-comparison-principle.md` Proposition 1, checked |
| Commas and free fibrations are fibrations | `fibrations-from-cells.md` |

*For a reader:* Lemma 2 (the claim about ⟦D²⟧), and step 3 of Lemma 3. Step 2 of §4 was replaced on 2026-12-23 by a statement that is read (`reviews/full-faithfulness-on-objects-check-2026-12-23.md`).
