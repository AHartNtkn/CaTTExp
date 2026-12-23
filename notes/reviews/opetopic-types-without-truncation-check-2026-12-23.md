# Reading of `opetopic-types-without-truncation.md` (S125-H3), §3a as on main after PR 3993

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request. I read Lemma 6.1, the induction in Theorem 7 and Lemma 8 first, as asked, and I read the claim of Whitehead's theorem with suspicion. I then read Theorem 9, §§1 to 3 and §4, and checked §4 against Mondal–Reinecke ([arXiv:2210.14146](https://arxiv.org/abs/2210.14146)) and Anel–Barton ([arXiv:2403.19772](https://arxiv.org/abs/2403.19772)). The two notes it uses are read and hold (`free-operads-and-slices-check-2026-12-23.md`, `opetopic-tower-of-a-category-check-2026-12-23.md`).*

## Verdict

**The Whitehead claim, Theorem 7, holds, and with it Theorem 9: (H) is derived, with no truncation and no new rule.** I tried to break Theorem 7 and could not. I also looked for a model of the rules in which it fails, and found none.

The other results hold too: Lemma 1, Proposition 4, Theorem 2, Corollary 3 and the claims of §4. Four points need a sentence or a citation, and all are written into the note in the same PR:
- W-1 cites the sphere-moving argument;
- W-2 states the facts about realisation that are used;
- L-1 is in Lemma 8, on parts of ∂o;
- N-1 identifies the presheaf form with the tower form.

## Theorem 7 (Whitehead for coded simplicial sets): why it is not too strong

The claim is: if Y is coded, meaning that its simplices are numbers with decidable membership and computed faces, and |Y| is k-connected for every k, then |Y| ≃ ⊤.

- *Where Whitehead usually fails.* For a general groupoid, ∞-connectedness gives a mere null-homotopy at each level, with no way to choose them coherently. For a CW complex the classical proof chooses them cell by cell, which uses countable or dependent choice. Here fillings are numbers and "this is a filling of that sphere" is decidable, so the least filling is a *function*. That is the whole difference, and it is legitimate: from ‖Σ n. P n‖ with P decidable, the least witness is a proposition and can be extracted.
- *Decidability inside the kernel.* A filling of a sphere ∂Δʲ → Z is a finite list of simplices of Z with given faces. Checking it means finitely many membership tests and face computations, which are functions ℕ → 2 and ℕ → ℕ. This holds for Y, for the Kan complex Z made by attaching horn fillers (each attached simplex codes its stage and its horn), for ΩZ, and for B. So it is decidable in the kernel, not only externally.
- *The induction.* P(k) says: for every coded Kan complex Z with |Z| k-connected, every ∂Δʲ → Z with j ≤ k + 1 merely extends. P(k) is a proposition, quantified over all Z, so induction over ℕ applies.
  - k = −1: vertices cover |Z|.
  - k = 0: Lemma 6.4 and effective quotients of sets.
  - k → k + 1: |ΩZ| = Ω|Z| at each vertex, by Lemma 6.3, and it is k-connected. A sphere of dimension j ≤ k + 2 in Z is homotopic, by Kan fillers, to one with all faces but one at the base point, and that is a sphere of dimension j − 1 in ΩZ. **W-1:** this is the classical lemma (May, *Simplicial objects*, §§3–4; Goerss–Jardine I.7). It is combinatorial, so it holds with the filling function. It is now cited.
- *No Whitehead is used along the way.* The conclusion comes from Lemma 6.2: Z → Δ⁰ is a trivial fibration, the filling function gives a section and a homotopy simplex by simplex, and their realisation is a contraction. That is a construction, not an appeal to ∞-connectedness.
- *Lemma 6.1, the base of it all.*
  - |E| = colim over the simplices s of Y of |E_s|, because the slice of the simplices of E over s is the simplices of E_s.
  - E_s → Δⁿ deformation-retracts onto a fibre, by covering the contraction of Δⁿ with horn fillers.
  - So the transitions are invertible, and descent gives the fibres. Pullbacks along p follow, since vertices cover |Y′|.
  - **W-2:** this uses two facts about realisation: |X × Δ¹| ≃ |X| × |Δ¹|, since Δᵒᵖ is sifted and colimits over it keep finite products; and simplicial homotopies realise to homotopies. Both hold in the kernel, and the note now states them.
- *A search for a model where it fails.* In 𝒱_𝔛 a coded Y in context Γ is a map Γ → ∏_ℕ 2.
  - For the non-hypercomplete toposes I know, such as sheaves on the Hilbert cube, which is locally connected, these maps are locally constant. So |Y| is locally a constant CW complex, and there classical Whitehead applies.
  - The groupoid on which (W) fails in parametrised spectra is not of this form. That is consistent with the note's remark.
  - I found no countermodel. More importantly, the proof is constructive and I found no gap in it.

## Lemma 8 and Theorem 9

- *(a) and (b).* (a) are the generating anodyne maps of the Reedy structure on presheaves on 𝕆 (𝕆 is direct), so B is Reedy fibrant. (b) makes B(o) → B(S(o)) a trivial fibration.
  - Maps to a category-like X extend uniquely along both: along (a) because |Λ| ≃ |Δᵏ|, and along (b) because X(o) ≃ X(S(o)).
- **L-1.** "And so to every part of ∂o" is the standard consequence of Reedy fibrancy: for every mono A ⊂ A′ of finite presheaves, Map(A′, B) → Map(A, B) is a Kan fibration, by pushout-products. With it, gluing S(o) one face at a time and Lemma 6.1 give |B(S(o))| ≃ lim |B(o′)|. Written in.
- *Points.* (b) adds cells only at o and τo, because ∂τo ⊂ S(o), and these have dimension ≥ 1. (a) at a point is a pushout along anodyne maps. So the points stay {0, …, m}. The map to ℓ\*Δ[m] exists because that is discrete and category-like.
- *Theorem 9.*
  - The points of R_m form a set, so R_m(o) is a sum of finite products of arrows over point-tuples. The fibrewise k-truncation P is therefore category-like and is the reflection onto k-truncated arrows, since k-connected and k-truncated maps are orthogonal over the set of points.
  - By the truncated (H), which is the two notes read above with k a variable, P = ℓ\*Δ[m] at level k. Then Theorem 7 applies to the coded arrows of B.
  - Correct. This also settles the existence of R_m without a first signature with inverse entries: R_m := |B|.

## §§1, 2 and 4

- **Lemma 1.** S(o) is a tree of (n−1)-opetopes. Its internal edges are fixed by the nodes, and its leaves are the sources of τo. So X(o) ≃ X(S(o)) ≃ X(S(τo)) ≃ X(τo), and the composite is restriction. Correct.
- **Proposition 4.** Correct. Its "only if" uses that Δ[m] is the free Segal family on the spine.
- **Proposition 5.** It is now superseded by Theorem 9. As written it treats only the arrows. The points need the same truncation argument, which Lemma 8 makes unnecessary.
- **Theorem 2.**
  - Step 1: (H) on the spaces of objects, in 𝒮 and in 𝔜 = Fun([1], 𝒮), where Postnikov towers converge pointwise. The fibres of Core Fun([1], 𝒞) → Core 𝒞 × Core 𝒞 are the mapping spaces, so ℓ\* is fully faithful. Correct.
  - **N-1:** Lemmas 5 and 6 of `opetopic-structures-are-algebras.md` are about the tower form Fib(M). They apply to presheaves on 𝕆 because 𝕆 is direct, so a presheaf is a tower of families over boundaries. Written in.
  - Step 2: category-like objects of Fun(𝕆ᵒᵖ, 𝔛) are 𝒟 ⊗ 𝔛 = Fun^lim(𝔛ᵒᵖ, 𝒟) (HA 4.8.1.17). Correct.
  - With Theorem 9, Theorem 2 also follows by soundness, as the note says.
- **§4, against the papers.**
  - Mondal–Reinecke, Example 3.17 (after Morel–Voevodsky, Example 1.30): the hypercompletion of sheaves on finite G-sets, G = ∏ ℤ/2, with F the hypersheaf of ∏ K(ℤ/2, i). There τ≤0 F is trivial and π₀ lim τ≤n F is not, so F is not the limit of its tower. The note describes this correctly.
  - Anel–Barton, Theorem 1.1: if CC_d holds for some d < ∞, then hypercompletion and Postnikov completion coincide. The note's reading, that with countable choice (W) and (PC) agree in 𝒱_𝔛, follows from it.
  - (W) in 𝒱_𝔛 means hypercompleteness, and (PC) is convergence of towers. Both statements are right.
