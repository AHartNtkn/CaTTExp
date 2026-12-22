# Independent check: response to `relative-groupoid-datum`

*2026-12-22, thread "Check the DJ over L derivation". The object is `notes/conjectures/answered/relative-groupoid-datum-analysis-2026-12-22.md` on main. I checked it against Campion, "The Gray tensor product of (∞,n)-categories", arXiv:2311.00205v1: Lemmas 3.6, 3.8, 3.11–3.13, Theorem 3.14, Corollary 3.15, Example 1.29 and Example 4.3, all read in the source. The check is by hand, at argument level.*

**Verdict: CORRECT, with two wording fixes.** Q1 is answered **yes** for every k ≥ 1. The datum is a section s, with an invertible cell ε, of the comparison c : C_{k−1}X → P := C_kX ×_{C_kB} C_{k−1}B, where C_j = [Dʲ, –]. It uses no Sub. Its space of solutions is contractible exactly when p is k-conservative.

## 1. The datum and Yoneda

- **c is the right comparison.** Map(W, C_{k−1}X) is Map(W ⊗ D^{k−1}, X). Map(W, P) is the derived pullback Map(W ⊗ Dᵏ, X) ×_{Map(W⊗Dᵏ, B)} Map(W ⊗ D^{k−1}, B). Under these identifications Map(W, c) is the orthogonality comparison for W ⊗ σ_k. So c is an equivalence iff W ⊗ σ_k ⊥ p for every W. This needs the kernel convention Map(W, [K, Z]) = Map(W ⊗ K, Z), which the response uses.
- **Contractibility.** Take r := (restriction along a face i with σ_k i = 1) ∘ π₁. Then r c = C(σ_k i) = 1. A solution gives c s ≃ 1, so c has a left and a right inverse and is an equivalence. Conversely, the space of pairs (s, ε) is the fibre of c_* over 1_P, which is contractible when c_* is an equivalence. An invertible cell between maps is a path in the mapping space, since the core of the lax hom has the mapping space as its objects. The remark that fixing s := r could leave a loop space of choices is right.

## 2. From the square to every level

Let 𝒯 be the class of arrows f such that W ⊗ f is in 𝓛 for every W, where 𝓛 is the class of arrows left orthogonal to p.

- 𝒯 is closed under colimits of arrows, because 𝓛 is: the comparison for a colimit of arrows is a limit of comparisons. 𝒯 is also closed under tensoring on the left, by associativity.
- Campion's Lemma 3.8 says ΣC ≃ (I ⊗ C) ⊔_{∂I⊗C} ∂I, natural in C. This exhibits Σf as the pushout, in the arrow category, of I ⊗ f ← ∂I ⊗ f → 1_{∂I}.
- So σ_j ∈ 𝒯 implies σ_{j+1} = Σσ_j ∈ 𝒯. Taking W = 1 gives σ_j ⊥ p for every j ≥ k.

**Correct.**

## 3. From every level back to the square

**The claim.** I ⊗ σ_j is built from σ_j, σ_{j+1} and identities by composition and pushouts in the arrow category.

- **j = 1.** This is Campion's Lemma 3.12 for t = σ₁ : I → 1. It factors I ⊗ I → ΣI → Σ1. The first arrow is a cobase change of ∂I ⊗ σ₁ = σ₁ ⊔ σ₁, by Lemma 3.8. The second is Σσ₁ = σ₂. **Correct.**
- **j > 1, with f = σ_{j−1}.** Campion's Lemma 3.6 gives the decomposition I ⊗ ΣC ≃ F(C) ⊔_{Σ(∂I⊗C)} Σ(I ⊗ C), natural in C. Applied to f, it is a pushout of three arrows:
  - F(f) uses two copies of σ_j glued over id_{∂I};
  - Σ(∂I ⊗ f) is two copies of σ_j glued at the poles. A coproduct is a pushout over the initial object, and Σ∅ = ∂I;
  - Σ(I ⊗ f) is the suspension of the inductive construction for σ_{j−1}. That construction uses σ_{j−1} and σ_j, so its suspension uses σ_j and σ_{j+1}. Suspension preserves pushouts and composition, by Lemma 3.11 and the pole argument above.

  So the induction gives exactly {σ_j, σ_{j+1}}. Campion states it more coarsely (Lemma 3.13, "Σf and all its suspensions"), but his proof gives the sharper form. **Correct.**
- **Avoiding 2-out-of-3.** Campion works with acyclic maps of a localisation, which satisfy 2-out-of-3. 𝓛 is a left orthogonal class and is only closed under composition, cobase change and colimits of arrows. The response uses only those operations, as it says. **Correct.**
- **All of 𝒯.** Tensoring on the left by I^{⊗n} commutes with all these operations, so by induction on n, I^{⊗n} ⊗ σ_j ∈ 𝓛 for all j ≥ k at once. The Gray cubes are dense (Campion, Example 4.3). So W ⊗ σ_k = colim (cube ⊗ σ_k) is in 𝓛. **Correct.**
- **From flagged to inductive.** Inductive Cat_ω is Cat^{f<0}_ω (Example 1.29). Corollary 3.15 gives the reflected strong monoidal tensor, and the reflector preserves colimits, so the pushout formulas and density carry over. **Correct.** I did not check the second citation, arXiv:2209.09376 Cor. 2.6, and it is not needed.

## 4. Which side the tensor is on

The proof as written tests W ⊗ σ_k with W on the left, and uses Campion's lemmas with the interval on the left (1 ⊗ C). That is consistent within the response: its Σ is Campion's, ΣA = (I ⊗ A)/∂.

The kernel's prompts describe suspension with the interval on the other side ("ΣA collapses the two ends of A ⊗ I"). So either the kernel's ⊗ is Campion's reversed, or the two suspensions differ by a duality. In either case the result holds **on both sides**:

- Campion's dual lemmas give it, as his proof of Theorem 3.14 says ("using dual lemmas").
- Alternatively, apply the odd duality D with D(A ⊗ B) ≅ D(B) ⊗ D(A). It fixes the globes and the σ_j, sends k-conservative maps to k-conservative maps, and W ranges over all D(W).

So the datum works with either residual, [Dʲ, –] or its left-hand counterpart.

**F1:** the response should say this, and state which tensor order its C_j uses relative to Campion's.

## 5. The walking 2-cell, worked through

Take k = 1. B has non-invertible arrows f, g : a → b and an invertible cell α : f ⇒ g. X is the walking 2-cell u : f′ ⇒ g′ over it.

- **The square.** Use the quotient I ⊗ I → ΣI = D² from Lemma 3.8. It collapses {0} ⊗ I and {1} ⊗ I, so the square has identities on those sides, f′ and g′ on the other two, and u as its cell.
- **Its image is a point of P.** Downstairs, α is invertible, so α ≃ σ₂*(f) in Map(D², B). Since σ₂ ∘ quotient = I ⊗ σ₁ (§3, j = 1), the image square is equivalent to (I ⊗ σ₁)*(f). So the square gives a point of Map(I, P).
- **It does not lift.** A lift through c would make the square factor through I ⊗ σ₁, which would make u invertible.

So c fails at W = I, as claimed. The core-pullback datum misses this case because B^{≃1} is discrete.

## 6. Fixes and follow-ups (for the owner, "Derive groupoid marks from the core")

- **F1.** State the tensor order and the two-sided result (§4).
- **F2.** Cite Campion's Lemma 3.13 for the *form* of the decomposition only. The bound {σ_j, σ_{j+1}} is the response's own sharpening; it is correct, as checked in §3.
- **Follow-up: kernel transfer.** The datum as a spec §9.3 entry for based sorts and operations.
  - At t_Δ (X := B, p := 1), c is the comparison into a pullback along an identity. So the base part is s♭ := π₂, with ε♭ from BREP-η.
  - The syntactic use rule "u inv when u ▹ p inv" must be *derived* from (s, ε). That needs §2's suspension pushout inside the kernel: Lemma 3.8 as BREP colimits, and closure of the lifting property under those pushouts.

  This is what replaces the primitive relative read (ledger S78(a3″)), and it is not yet written.
