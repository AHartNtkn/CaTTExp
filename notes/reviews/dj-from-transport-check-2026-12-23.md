# Check of `dj-from-transport.md`: directed J from transport along lax cells

*2026-12-23, thread "Verify the repaired inner interchange proof". Ledger S95 (b), S58. By hand, at argument level. Read against spec §9.2 as of today (the uniform (tr-lift), (tr-cc) derived) and `former-certificates.md` §§5, 7, 8.*

## 1. Verdict

- **The result holds, with one gap in (DJ-sec), repaired here at argument level (§3).** The gap is point 2 of the note's §6. (c3) is false in a hom fibration as stated, and the step "N_λ(φ̃) is `inv`" uses it there.
- **(DJ-uni) is correct** at every level, given that hφ̃ is distinguished. It uses only the absolute (tr-lift).
- **It reads the present rule.** (DJ-uni) applies (tr-lift) at χ := hφ̃, which is not of the form λ_c ▹ s, so it needs the uniform form. (tr-cc) enters twice, only through the derived statement.
- **S95 (b) stands:** no template concludes Inv. The repair needs one more certificate, which concludes `dist`, with `plain` `inv` members, so (FIB-coind) allows it.

## 2. The four points

**1. (a) and (b): right.** An arrow (v, θ : v f ⇒ f′) of X has θ as the naturality cell of φ at it. So N_φ at a family of arrows of X is the family of fillers, and at φ̃ this is a coherence. For (b): the naturality cell of φ̃ at (v, θ) goes from (v f, θ) to (f′, 1) in the next comma, over θ. Its filler compares 1 ∘ θ with θ, which is a coherence again. The same form recurs at each level.

**2. (c3) in a hom fibration: false as stated.** The hom fibration is a fibration *over T := E × E*. There `dist` tests the naturality of a family over W only along the arrows of W that are vertical over T (`former-certificates.md` §8, W₁ := [⟦D¹⟧, W]_T). Also, (FIB-tr) and (tr-lift) are rules for an absolute fibration, and the total duality D does not change that.
*Counterexample.* Take C = ⊤ and W = ⟦D¹⟧, sent to (x, x) → (y₀, y₁) by an arrow g : y₀ → y₁ that is not invertible. A point of the hom fibration over W is f₀ : x → y₀, f₁ : x → y₁ and α : g f₀ ⇒ f₁. Let α′ be another such 2-cell, and let m : α ⇛ α′ be a 3-cell that is not invertible. The family (f, α) ⇒ (f, α′) with components 1_{f₀}, 1_{f₁} and naturality cell m has distinguished components, and W has no non-degenerate vertical arrow. So it is `dist` over T, it lies over an identity, and it is not `inv`.
N_λ(φ̃) is a family over X of this kind: its ends e and h(x) vary with x. So its invertibility does not follow from (c1) and (c3). The conclusion is true in the models, because its naturality along an arrow of X is again a value of λ. That is what §3 uses.
For λι in (DJ-sec) the use of (c3) is fine: there W = ⊤ and the fibration is E itself.

**3. The naturality family at φ̃: covered.** A cell between maps V → X is a map V → [⟦D¹⟧, X], and N_λ(φ̃) is N_λ restricted along it. This gives the components of N_λ(φ̃) as a family, but not its naturality over X, as in point 2.

**4. Complete evidence: met.** The evidence for hφ̃ is made of (tr-mark), the closure certificates and the certificate of §3, all finished, moved along `inv` cells. In (DJ-uni) with a variable h, the hypothesis supplies the evidence.

## 3. The repair

> **Lemma N [argued].** Let λ : f ⇒ g be a `dist` family between maps W → E, over c. Let z : a ⇒ b be a cell between maps V → W such that N_c(z) is `inv`, as a family over V. Then N_λ(z), between g z ∘ λ a and λ b ∘ f z, is `inv` as a family over V.

*Proof.* Show that N_λ(z) is `dist` as a family of arrows *over ⊤* (for general T, over T → T). Then (tr-cc) over ⊤, with the identity, makes it `inv`, as in (c3) at c = 1. The `dist` evidence is a certificate with one template and its dual. The template is the Lemma with p a fibration over a generic T, λ and z vertical over T, and conclusion "N_λ(z) is `dist` for the terminal fibration over T".
- *Components.* At a point v, N_λ(z_v) is distinguished in the hom fibration and lies over an `inv` cell. The lift of an `inv` cell is `inv` (§8.1 of `former-certificates.md` with (CYL-ind)), and N_λ(z_v) is that lift up to the comparison ε^♮, which is `inv`. So it is `inv`.
- *Naturality.* Let β be the generic vertical arrow of V, and let z_β := N_z(β), a cell between b(β) ∘ z and z ∘ a(β). Its ends agree, so it is a *vertical* arrow of W₁ over T₁ := E ×_T E. The naturality cell of N_λ(z) at β is N_{N_λ}(z_β), up to whiskering with `inv` cells and coherences. This is the interchange of three cells, λ, z and β. Now N_λ is `dist` over T₁ by the naturality clause of λ. And N_{N_c}(z_β) is `inv`, because by the same identity for c it is the naturality cell of the `inv` family N_c(z). So this is an instance of the dual template, one level up. ∎

What the counterexample lacks is λ: an arbitrary family in the hom fibration has no reason to have distinguished naturality along β, while a family of the form N_λ(z) has it from λ's own evidence at the next level.

*In (DJ-sec).* Take z := φ̃ and c := φ. N_φ(φ̃) is `inv` by (a). So N_λ(φ̃) is `inv`, and the rest of §2 of the note goes through: hφ̃ ≅ λ ∘ (λι!)⁻.

*Status.* The identity "naturality of N_λ(z) at β is N_{N_λ}(z_β)" is used as a pasting identity and is not written out as a term. It is the step a second reader should look at. In C and D the conclusion of the Lemma can be seen directly: its components at a cell x of V are values of λ at cells of W, distinguished over invertible cells, and globes detect invertibility (`kernel-soundness-53-54-check-2026-12-23.md` §3).

## 4. Smaller points

- **J1. (c3) for an absolute fibration, "by (CYL-ind) on c, take c = 1".** T lies over the end c₁, so c cannot be contracted with T fixed and T not in the telescope. Say: move T back along c, which gives T° over c₀ and an `inv` cell m : T° ⇒ T over c. Then m⁻ ∘ χ is distinguished over an identity, by (c2), and (tr-cc) applies to it and 1_s.
- **J2. (c2)** needs only a composite with an `inv` family, which is (S-conj). So the note does not depend on the general composites of `former-certificates.md` §8.3, which are unchecked. It does use §8.1 and §8.2, also unchecked.
- **J3. What (DJ-sec) in the spec says.** Spec §9.4 states that h preserves cocartesian cells. The note proves only that hφ̃ is distinguished. The rest follows. Let τ : x ⇒ y be a family in X whose filler is `inv` as a family. N_φ̃(τ) is `inv`, since its part in C is that filler, so hτ ∘ (hφ̃ x) ≅ hφ̃ y, and both hφ̃ x and hφ̃ y are distinguished. Let λ′ be the lift of h x over πτ. Then λ′ ∘ hφ̃ x is distinguished, so hφ̃ y ≅ w ∘ λ′ ∘ hφ̃ x with w `inv`, by (tr-cc). By uniqueness of lifts through hφ̃ x, hτ ≅ w ∘ λ′, which is distinguished. Add this, so that the note gives the whole of DJ-sec_L.
- **J4. Encode–decode.** For dec ∘ enc one needs that dec preserves `dist` families (`dist-pres`), not only cocartesian arrows along pseudo squares. The counterexample of the note's §4 separates the two for general targets. The spec's step 4 there says "cocartesian-preserving". Since dec is a map of Fib out of a glued fibration, its preservation at all levels is what DESC gives, so this is a matter of wording.
- **J5. (DJ-uni), "the datum s and the property pseudo": right.** Both directions check. The cancellation is of `inv` cells whiskered by κ, and of the whiskering by hφ̃ι! ≅ 1.

## 5. What is left

| Item | Owner |
|---|---|
| Put Lemma N, J1 and J3 into the note, and write the pasting identity of §3 | "Find unbiased rules for the kernel" |
| Read `former-certificates.md` §§8.1–8.2, which this uses | "Find unbiased rules for the kernel" asks for it with the second reading; recorded in S95 |
| J4: wording of spec §9.4, step 4 of encode–decode | "Find unbiased rules for the kernel", with S58 |
