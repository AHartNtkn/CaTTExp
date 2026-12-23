# Lemma (L) at every globe dimension: C2 for every second factor

Status: in-house, argument level (citation level for C2 over D¹), 2026-12-23, thread "Extend classifiers and fibration colimits". **Checked** in `reviews/lemma-l-all-dimensions-check-2026-12-23.md`: holds, with precisions P1–P4. Ledger S59 and E32 (3), (8). (L) is the obligation recorded in `reviews/kernel-shortcuts-desc-marks-check-2026-12-23.md` for (DESC-univ) and `dj-over-l.md` §9.6 at index variables of dimension d ≥ 2.

## 1. Statements

Work in the ambient ∞Cat (Gepner–Heine), with the coinductive model as a full subcategory (§4). ⊗ is the lax Gray tensor. Let p : E → B be a cocartesian fibration over any base B (§4, "Any base"). Let K be any ∞-category.

- **C2(K).** The comparison κ_K : E ⊗ K → P(K) := (B ⊗ K) ×_B E is the localisation at V(K), the set of vertical mixed cells. These are the cells w ⊗ c with w a cell of a fibre E_b, that is, over the identity of an object b of B, and c a cell of K of positive dimension. (Check P1: a cell over the identity of a longer cell σ of B is a fibre cell composed with a lift, so C2 inverts the same cells with either reading, up to composites. With this reading, Step 1 below holds as written.)
- **(L)** is C2(D^{d−1}) at p := p_x : E_x → γ(x), with c_v = κ_{D^{d−1}}.
- `dj-over-l.md` §16.5 is C2(⟦D¹⟧). After its check (`archive/reviews/dj-c2-globes-2026-12-22.md`), it holds at citation level. Two inputs are used: the cone-collage G-tot over Dᵏ (Loubaton arXiv:2406.05425, Ex. 4.2.3.12) and Loubaton Prop. 3.1.3.2. Both are used only with the second factor [1].

**Theorem.** C2(K) holds for every K, so (L) holds at every d.

**Note on Loubaton Prop. 3.1.3.2.** It is stated for K an (∞,1)-category: "(D♯ × C) ⊗ K♯ → D♯ × (C ⊗ K♯) is an equivalence". It cannot be applied directly with K = Dᵈ⁻¹ for d ≥ 3. §16.5's G2/G3 use it with K = [1] and the cone as the marked factor C, which is within its hypotheses. The argument below never needs it beyond K = [1].

## 2. Two facts used throughout

**(F1) Localisations are detected by the target.** Let A → P be a localisation at a set S of cells. Suppose every cell of a set V ⊇ S is invertible in P. Then A → P is also the localisation at V, since maps out of P are maps out of A that invert S, and these invert V.

**(F2) Cells of V(K) are invertible in P(K).** A cell w ⊗ c of V(K) maps in the pullback to the pair of 1_b ⊗ c in B ⊗ K and the image of w ⊗ c under E ⊗ K → E. Both legs are degenerate: 1_b ⊗ c is an identity of B ⊗ K, and the image in E is an identity cell on w. A cell of a pullback with both legs invertible is invertible. This is G1 of the §16.5 check.

By (F1) and (F2), to prove C2(K) it suffices to show that κ_K is a localisation at *some* subset of V(K).

## 3. Proof

**Step 1. Closure under ⊗ D¹.** Assume C2(K) for every base. Then C2(K ⊗ D¹) holds.
- Put E_K := P(K) → B ⊗ K. It is cocartesian, as a base change (GHF Rem. 3.2.7).
- κ_K ⊗ D¹ : E ⊗ K ⊗ D¹ → E_K ⊗ D¹ is the localisation at the cells s ⊗ ω, for s in V(K) and ω a cell of D¹. The reason is that – ⊗ D¹ is a left adjoint, so it preserves the pushout ∐ Dⁿ → ∐ Dⁿ_inv that presents the localisation. Also Dⁿ_inv ⊗ D¹ is the localisation of Dⁿ ⊗ D¹ at the cells (generator) ⊗ ω, which is (L-inv), checked in S59. Each s ⊗ ω = w ⊗ (c ⊗ ω) lies in V(K ⊗ D¹).
- C2(D¹) applied to E_K over B ⊗ K: E_K ⊗ D¹ → (B ⊗ K ⊗ D¹) ×_{B⊗K} E_K = P(K ⊗ D¹) is the localisation at the cells w′ ⊗ ω with w′ vertical over B ⊗ K. A cell of E_K over an identity of B ⊗ K is (1_{(b,k)}, w) with w vertical in E, which is the image of w ⊗ 1_k. So these cells are images of the cells w ⊗ 1_k ⊗ ω of V(K ⊗ D¹).
- A composite of two localisations, the second at images of cells of the source, is a localisation at the union of the preimages. By §2, κ_{K⊗D¹} is the localisation at V(K ⊗ D¹).

**Step 2. Cubes.** C2(D⁰) is trivial, since κ is an equivalence and V is empty. Step 1 then gives C2(◻ⁿ) for every oriented cube ◻ⁿ = (D¹)^{⊗n} (GHC 2608.02592 §2.2: ◻ⁿ ⊠ ◻ᵐ = ◻ⁿ⁺ᵐ).

**Step 3. Closure under colimits in K.** Let K = colim_i K_i.
- E ⊗ K = colim E ⊗ K_i, since E ⊗ – is a left adjoint.
- P(K) = colim P(K_i). B ⊗ – preserves colimits. Base change along a cocartesian fibration preserves colimits, because cocartesian fibrations are exponentiable (GHC Thm 4.7.3).
- Localisations commute with colimits, since they are pushouts. So colim_i of the localisations κ_{K_i} is κ_K, and it is the localisation at the images S of the V(K_i). S ⊂ V(K). By §2 it is the localisation at V(K).

**Step 4. Every K.** Cubes are dense in ∞Cat (Campion arXiv:2209.09376; GHC Cor. 2.2.29, P(◻) ⇄ ∞Cat is a localisation). So every K, Dᵈ⁻¹ in particular, is the canonical colimit of cubes over it. Steps 2 and 3 give C2(K). ∎

## 4. Scope and what it gives

- *Any base.* (Corrected 2026-12-23. The earlier text said that the B_v are finite. They are not: γ(x) is any object.) In the model, finiteness is not needed. §16.5's step 1 uses DESC-univ only as a fact about the model: base change along a cocartesian fibration preserves every small colimit (GHC Thm 4.7.3). Every B is a small colimit of globes, being a colimit of objects of Θ, each of which is a finite colimit of globes. So C2(D¹), and with it the Theorem, holds over every base. Finiteness mattered only for an in-kernel derivation through the finite rule (DESC-univ), and (L) is a model lemma. Step 3 also needs no finiteness of the K_i.
- *The sign −.* For a cartesian fibration p, C2 holds in the same form, with the same factor order. coop = co ∘ op is a monoidal involution of ∞Cat that does not reverse the factor order (GHC Prop. 2.2.37: op and co are both monoidal into ⊠^rev). It preserves colimits, pullbacks and localisations, and it takes vertical mixed cells to vertical mixed cells. p is cartesian iff p^coop is cocartesian (GHF Def. 3.2.9: (p^coop)^co = p^op). (Dⁿ)^coop ≅ Dⁿ. So C2 for p is the coop-image of C2 for p^coop.
- *Coinductive model.* (Check P2.) Completion L is a strong monoidal reflector (`marks-soundness.md` 𝒱, Campion Cor. 3.15). P(K) is a pullback, and B ⊗ K has to be completed first, so what is needed is that completion of the base commutes with base change along a cocartesian E → LA. A → LA collapses coinductive equivalences Ẽ → ⊤. Over Ẽ the family E is constant, Ẽ × F, because Ẽ → LA factors through a point. Base change preserves the colimit, by exponentiability. Completion preserves products, so it inverts Ẽ × F → F. So the completion of A ×_{LA} E is E, up to the completion of E. Hence C2 restricts, and P(K) is computed the same way in both models.
- *What (L) means after this.* c_v is the localisation of E_x ⊗ Dᵈ⁻¹ at its vertical mixed cells. For every n, c_v ⊗ Dⁿ is again a localisation, by (L-inv), and so is c_v × Dⁿ. So restriction along c_v is an embedding of maps and of cells at every level, Gray and cartesian. On objects and on pseudo (cartesian) cells it is fully faithful: a map, or a pseudo cell, out of E_x ⊗ Dᵈ⁻¹ factors through P_v iff it inverts the vertical mixed cells. A *lax* cell whose two ends factor through P_v factors itself only if its naturality cells at the vertical mixed cells are invertible. That is not automatic.
- The uses recorded in the check of kernel-shortcuts §§3–5 need two things. One is uniqueness: two cells out of P_v that agree after restriction are equal, which is the embedding. The other is the factorisation of a cocone component at the object level. So the form above is enough for them. Any use of fullness for lax cells would need a separate check.

## 5. What to check hardest

1. Step 1's identification of the cells inverted by C2(D¹) over B ⊗ K with images of cells of V(K ⊗ D¹). This depends on the fibres of E_K being those of E.
2. Step 3: that the colimit of the localisations κ_{K_i} is the localisation at the images. This is only a statement about pushouts, but it is what makes (F1) applicable without describing V(K) for a colimit K.
3. That the C2(D¹) of `dj-over-l.md` §16.5 holds over every base, as Step 1 needs at B ⊗ ◻ⁿ (checked: it uses only that the base is a colimit of globes, with exponentiability).

*Checked 2026-12-23* (`reviews/lemma-l-all-dimensions-check-2026-12-23.md`), with P1 and P2 applied above. P3 of the check gives a shorter Step 4 that needs no cubes: Dⁿ⁺¹ is the pushout of Dⁿ ⊗ D¹ along Dⁿ ⊗ ∂D¹ → ∂D¹, so Steps 1 and 3 reach every globe. For (L), K = Dᵈ⁻¹ takes finitely many pushouts. (L) is a statement about the models. (DESC-univ) becomes derivable in the kernel only if C2(⟦D¹⟧) over an arbitrary base is derived from the rules (check P4). That derivation is the open item here.
