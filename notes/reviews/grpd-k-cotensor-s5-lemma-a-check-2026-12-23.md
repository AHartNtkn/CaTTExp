# Reading of `grpd-k-cotensor.md` §5: the relative datum and cells between strong morphisms, by Lemma A

*2026-12-23, by "Get the groupoid core by comprehension", at the coordinator's request (PR 2697). Argument level. Read against Lemma A and Lemma B of `object-mark-certificates.md` §1, §1 and §8 of the note, and spec §9.3 (the relative datum).*

Lemma A's hypotheses are: r : E → P, h : P → E, `inv` cells ε : r h ⇒ 1 and θ : h r ⇒ 1, maps a, b : W → E, and an `inv` φ : r a ⇒ r b. Its output is ψ : a ⇒ b with r ψ ≅ φ, both `inv`.

## Verdict

- **Absolute items 2 and 3:** the hypotheses hold.
- **The relative datum over a fixed base:** the hypotheses hold. One claim in the text is wrong: the B-component of Ψ is not an identity (R1).
- **A moving base:** the reduction as written uses a datum on the base that need not exist. A direct application of Lemma A works instead (R2).
- **Cells between strong morphisms:** Lemma A as stated does not apply. It gives cells between maps, and what is needed is a cell between two given cells with fixed ends. A short extra lemma, A⁺, closes this (R3).

## 1. Absolute items 2 and 3

r := d_A and h := s_A. ε := ε_A is the datum. θ : s_A d_A ⇒ 1 is Lemma R at A (s_A ≅ r_A, then ζ_A), which is `inv`. W := C_kR, a := C_{k−1}(p) ∘ s_R and b := s_A ∘ C_k(p). Then χ : d_A C_{k−1}(p) s_R ≅ C_k(p) d_R s_R ⇒ C_k(p) is the cotensor's naturality cell followed by C_k(p) ▹ ε_R. χ′ : d_A s_A C_k(p) ⇒ C_k(p) is ε_A ▹ C_k(p). Both are `inv`, by (LAM-inv) on coherence components and (INV-fac). So φ := χ′⁻ ∘ χ is `inv`. Every hypothesis holds, and nothing about p is used. The conclusion "every map between objects with data is strong" holds.

## 2. The relative datum, fixed base

E := C_{k−1}A, P := P_A = C_kA ×_{C_kB} C_{k−1}B, r := c_A = ⟨d_A, C_{k−1}q⟩ and h := s_A. ε := ε_A : c_A s_A ⇒ 1_{P_A} is the relative datum itself (spec §9.3, `grpd-datum.md` §7.1.4). It is a cell **into the pullback**, so it has a C_kA-component, a C_{k−1}B-component and the pullback's comparison.

*θ (relative Lemma R).* s_A ≅ r_A d_A s_A ≅ r_A π₁, where the second step is r_A ▹ π₁(ε_A), and π₁(ε_A) is `inv` because projections preserve `inv` (INV-fac). Then s_A c_A ≅ r_A π₁ c_A ≅ r_A d_A ≅ 1, using the pullback's cell π₁ c_A ≅ d_A and ζ_A. All are `inv`. This uses only ε_A's first component. **It holds.** State the two cells π₁(ε_A) and π₁ c_A ≅ d_A, which the note leaves implicit.

*φ.* For p : R → A over B with its triangle τ : q_A p ≅ q_R, let P_p : P_R → P_A be induced by C_k(p), the identity of C_{k−1}B, and C_k(τ). Put W := P_R, a := C_{k−1}(p) s_R and b := s_A P_p. Then r a ⇒ P_p comes from ε_R, pushed along P_p, and r b ⇒ P_p is ε_A ▹ P_p. Both are `inv`, so φ is too. **The hypotheses hold.**

- **R1.** "The B-component of Ψ is the identity cylinder, because both sections agree on C_{k−1}B" is not right as stated. The sections do not agree on the nose. ε_R and ε_A each have a C_{k−1}B-component, and in the canonical datum of §8 that is the cell r(α) ▹ p ≅ b. So the B-component of Ψ is an `inv` cylinder between those components, transported along τ. Also, strongness at ε for the **relative** datum is the whole Ψ, a cylinder in P_A, and not only its projection to C_kA, because ε lives in P_A. Neither point changes the conclusion.

## 3. A moving base

The text says: "first make b strong by the absolute case at B, then run the fixed-base case over the pullback of A along b". The absolute case at B needs B to carry the absolute datum. The relative datum exists for the case where it does not (§8: "For a sort A over a base B … d_A alone is not an equivalence"). So this step is not available in general.

- **R2.** Apply Lemma A directly. For p over b : B_R → B_A with τ : q_A p ≅ b q_R, the map P_p : P_R → P_A is induced by C_k(p), C_{k−1}(b) and C_k(τ). φ is built exactly as in §2, from ε_R and ε_A. No datum on B and no pullback of A along b is needed. Replace the sentence with this.

## 4. Cells between strong morphisms (step 5 of Proposition B.1)

What is needed is: given two 1-cells x, y : f ⇒ g between f := C_{k−1}(p) s_R and g := s_A C_k(p′), and an `inv` 2-cell Φ : d_A x ⇛ d_A y, a 2-cell x ⇛ y over it. Lemma A gives a cell between **maps** W → E. Read with E := the internal hom [C_kR, C_{k−1}A] and r := d_A ∘ –, it gives a cell between f and g, not a cell between x and y with f and g fixed. With E := [I, –] in place of the hom, the ends of ψ are not identities. So "Lemma A, applied to that hom object one level up" needs one more statement.

- **R3. Lemma A⁺ (on homs).** *Given (r, h, ε, θ) as in Lemma A and f, g : W → E, the map r_* : Hom_E(f, g) → Hom_P(r f, r g) over W has the inverse φ ↦ θ′g ∘ h φ ∘ (θ′f)⁻, with `inv` cells both ways.* Here θ′ is the corrected cell of Lemma A's proof, with r θ′ ≅ ε r. *Proof sketch.* The composite r_* ∘ (inverse) is conjugation by r θ′ ≅ ε r, followed by the naturality of ε at φ. That is the same computation as Lemma A's last line, now read as a cell between maps of hom objects. The other composite is the naturality of θ′ at ψ. All naturality cells are `inv` by (INV-fac). The hom objects are limits (pullbacks of [I, E] → E × E), and conjugation is a map out of them by composition coherences. So everything is a term.

  With A⁺, apply Lemma A to the equivalence r_* (with W := the context of x and y). This gives the cell at s, and r_* of it is the cylinder at ε. One level up, apply A⁺ to r_* itself, and so on. Each level is a finite term, by induction on the external level. This is what "every higher level is the same" means. The note should state A⁺ and cite it, and add it to `object-mark-certificates.md` §1 next to Lemma A, since Lemma B's cylinder has the same shape.

## Open items (owner: "Derive groupoid marks from the core", author of §5)

R1 (wording), R2 (replace the moving-base step), and R3 (state Lemma A⁺ and use it in step 5). After them, both bullets can drop "unread".
