# Check: projections at conjugation evidence (`mark-schemes.md` §9.6, Lemma F) and the lid lemma (`grpd-datum.md` §4.1)

*Thread "Check the DJ over L derivation", 2026-12-22. Argument level. The texts read are those on main after PRs 1725 and 1735.*

**Verdict.** The lid lemma is **CORRECT**. Lemma F is **CORRECT WITH FIXES**. The weak point its author named, step 3, holds, and the induction does not climb in dimension. But step 3 as written inverts a cylinder, and neither the note nor the spec constructs inverse cylinders. Doing so at every face is the same triangle problem again. The fix (G1) avoids the inversion. With G1–G4 the definition of the projections at conj evidence stands.

## 1. The lid lemma

Checked in both cases, with the convention x̃ : x⁰ ; ỹ → x̃_s ; x¹ for cylinder cells.
- *m = 1.* A^± are 0-cells of H. e_a : A⁻ → B⁻ and e_b : A⁺ → B⁺, so e_a⁻ ; F ; e_b : B⁻ → B⁺.
- *m > 1.* The cells of the cylinder over the faces of dimension ≥ 1 of ∂Dᵐ = Σ∂Dᵐ⁻¹ form a cylinder over ∂Dᵐ⁻¹ in hom_H(a_s, b_t), from A^± ; e_b to e_a ; B^±. The step at m = 2 checks by hand: the two components are the 2-cells Ã^±. Induction then gives G. The cylinder λ ▹ B^± has components λ whiskered by the faces of B, together with the Gray cells of λ with those faces. These are `inv` by (COH-inv), since λ is `inv`, and by (INV-fac).
- One precision: e_a⁻ must be e_a⁻ˡ, the inverse that λ cancels (λ_t : t⁻ˡ ; t → 1). At m = 1 either inverse works.
- The induction is on m for every hom at once. Each step uses the lemma at m − 1 in another hom, so it is well founded. Only existence is claimed, and only existence is proved.

## 2. Lemma F

**What holds.**
- *Inverse data.* Promoting bi-invertibility data to (u, u⁻ʳ, ρ, λ′) with one `inv` triangle τ : u ; λ′ ≅ ρ ; u is standard. The bicategorical argument uses only 2-dimensional equalities, which become `inv` 3-cells, and these are pastings of destructors and coherences. So τ is `inv` by (COH-inv) and (DES-inv).
- *m = 1.* With u⁻ = u⁻ʳ the filler F ; e_b ⇛ u ; u⁻ ; F ; e_b is ρ⁻ˡ whiskered, then rebracketed.
- *Steps 1, 2 and 4.* Steps 1 and 2 use Lemma F at k = m − 1 with its filler, which is the induction hypothesis. In step 4, ψ : G ≅ L F′ is literally parallel to G, so composing the step-1 filler with Z⁻ ◃ ψ changes no face of the cylinder.
- *No climb in dimension.* Step 3 applies the lid lemma at dimension m in hom_H(a_s, b_t), for existence only. The lid lemma has its own induction, which never calls Lemma F. Lemma F calls itself only at k. Its addition, that the lid of an `inv` F is `inv`, holds because the lid is F whiskered and composed with `inv` cells.

**G1 (the gap in step 3).** Ψ is formed by "composing the inverse of the second [cylinder] with the first". The second cylinder is the action of ρ on G. An inverse of an `inv` cylinder needs, at each face x, a cell x¹ ; ỹ⁻ → x̃_s⁻ ; x⁰. That cell is built from x̃⁻¹ whiskered by x̃_s⁻ and ỹ⁻, and it needs cancellation cells whose compatibility across the faces of x is a triangle condition again. That is the problem step 3 is solving, and §9.6 does not construct it. *Fix:* do not invert. Act with the cell ρ⁻ˡ : 1 ⇛ u ; u⁻ on G. The action of a term on a cylinder accepts any cell, so this gives a cylinder from G (after a unitor) to L M G directly. Then compose it with L Φ. The boundary becomes N_{ρ⁻}(L B) followed by L λ′_B. τ, composed with λ_ρ, gives an `inv` 3-cell (ρ⁻ˡ ; u) · (u ; λ′) ≅ 1_u, and its action on B joins that boundary to the identity cylinder. The rest of step 3 is unchanged.

**G2 (what "at every face at once" rests on).** It is the naturality construction N of spec §5.2 for the term x ↦ x ∗₀ B, applied to the 3-cell of G1. That gives one cell for each face of B with matching boundaries, by construction. The cylinder must then be identified with the pieces step 3 has in hand. That takes three comparisons:
- N of a whiskered cell against N on a whiskered term ((ρ ∗₀ u) ∗₀ B against ρ ∗₀ (u ∗₀ B));
- N of a vertical composite against the composite of the N's;
- N of an identity against the identity cylinder.

Each pair has equal strict image, so RC (§5.1) joins them, but only on the *generic* cylinder context: pasting, hence strong Steiner, with variables in place of u⁻ ; u and of the identities. Substitute afterwards. The context with ρ : u ; u⁻ ⇒ 1 is not a pasting context, so RC cannot be applied after substituting. State this order.

**G3 (citation).** "Terms act on cylinders (spec §5.4.3)" cites the wrong section, since §5.4.3 is cocones and transfor shapes. The action is N, §5.2, on the cylinders of §5.3.1. The "Relies on" line has the same citation.

**G4 (reading a cylinder in the hom).** A cylinder over Dᵐ in H read as a cylinder over Dᵐ⁻¹ in hom_H(a_s, b_t), from A ; e_b to e_a ; B, has the same cells but agrees with the other reading only up to rebracketing of the whiskered composites. The lid lemma is unaffected, because it claims existence only. Lemma F's filler has a prescribed type, so conjugate it by the RC cell on the generic cylinder context, as in G2. Add one sentence.

## 3. The definition and what follows

The clause-by-clause transport is right: C_{i−1} is acted on by the endpoints of A_i, Lemma F gives c′ᵢ with its filler, and the filler extends C_{i−1} to C_i. ∀-clauses use the converse half of Lemma F, which also needs G1's mirror: act with λ⁻ˡ rather than inverting. "(S-conj) adds no primitive term" and the gluing remark follow. For Inv, the comparison with the (DES) heads at t′ is right, since Inv is a property.

## 4. Owners

G1–G4 go to the author of §9.6, "Verify the repaired inner interchange proof". Agda encoding is not started; standard 9 asks for it once G1 is applied, and the same thread owns it.
