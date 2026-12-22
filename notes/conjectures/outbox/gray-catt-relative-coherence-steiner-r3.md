# Relative coherence for Gray CaTT when only the strict quotient is Steiner

*A self-contained problem. Everything under "What is known" is proved and is not re-asked. Two earlier reports are cited by permanent link:*
- *[R1]: <https://github.com/AHartNtkn/CaTTExp/blob/3d6f058426f4140e46d572e1dde7d04640f585a9/notes/conjectures/answered/gray-catt-relative-coherence-steiner-2026-12-14.md>*
- *[R2]: <https://github.com/AHartNtkn/CaTTExp/blob/3d6f058426f4140e46d572e1dde7d04640f585a9/notes/conjectures/answered/gray-catt-relative-coherence-steiner-r2-2026-12-14.md>*
- *[M5]: <https://github.com/AHartNtkn/CaTTExp/blob/3d6f058426f4140e46d572e1dde7d04640f585a9/notes/conjectures/answered/gray-catt-invertible-mixed-cells-r5-2026-12-15.md> (§3 and its appendices).*

**What we are asking for.** In the Gray variant L of CaTT, relative coherence against the free strict Gray-enriched category is known whenever every Gray hom of the context is strong Steiner. Plain CaTT has relative coherence under a weaker hypothesis: the free strict ω-category of the context is strong Steiner. We ask whether that weaker hypothesis suffices for L too, in every dimension, or for a counterexample.

## 1. Setting

**CaTT** (Finster–Mimram, LICS 2017, arXiv 1706.02866).
- Contexts are finite lists of typed variables; types are ⋆ or t →_A u.
- Terms are variables or coh_{P, B}[σ], with P a pasting context, B an arrow type over P and σ a substitution into P.
- A context Δ is a finite computad, and every term t has a strict image π(t) in the free strict ω-category F(Δ).

**The Gray variant L.** It has the same syntax as CaTT.
- Every pasting context is a wedge of suspensions P = ΣΘ₁ ∨ … ∨ ΣΘₙ with objects a₀, …, aₙ.
- Let λ be Steiner's chain-complex functor, ⊗ the tensor of augmented directed complexes and ν Steiner's ω-category functor (Steiner, HHA 6 (2004)).
- 𝔉(P) is the free strict Gray-enriched category on P (enriched in strict ω-categories with the Ara–Maltsiniotis Gray tensor), with homs 𝔉(P)(aᵢ, aⱼ) = ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ).
- coh_{P, t → u} is allowed in two cases:
  - *coherence case:* ⟦t⟧ = ⟦u⟧ in 𝔉(P), and t, u use every variable;
  - *operation case:* ⟦t⟧, ⟦u⟧ are the source and target of the total cell of 𝔉(P).
- On ΣD¹ ∨ ΣD¹, with α : f ⇒ f′ and β : g ⇒ g′ in consecutive homs, the operation case gives the directed interchanger (f ◁ β) ; (α ▷ g′) → (α ▷ g) ; (f′ ◁ β), and not its reverse. On a single hom, L is CaTT.

**Free models.** For a finite context Δ, 𝔉(Δ) is the free strict Gray-enriched category on the computad Δ. Every L-term t over Δ has an image ⟦t⟧ ∈ 𝔉(Δ). The strict quotient of 𝔉(Δ) (Gray tensor replaced by the cartesian one) is F(Δ).

**The properties.**
- **ELid(Δ):** parallel L-terms t, u over Δ with ⟦t⟧ = ⟦u⟧ are joined by an L-term t → u whose image is an identity.
- **FULL(Δ):** every cell c : ⟦t⟧ → ⟦u⟧ of 𝔉(Δ) is ⟦w⟧ for some L-term w : t → u.
- **Strict-quotient strong Steiner:** F(Δ) ≅ ν(K) for a strong Steiner complex K (unital, strongly loop-free basis) whose basis is the set of variables, each variable sent to its atom.
- **Homwise strong Steiner:** every hom 𝔉(Δ)(x, y) is ν(K_{xy}) for a finite strong Steiner complex K_{xy}, and every word generator (below) is sent to an atom.

## 2. What is known

1. **CaTT** (Benjamin–Markakis–Sarti arXiv 2405.00398; Benjamin–Markakis arXiv 2406.12127 and the cited strictification results). Relative coherence against strict images holds in every dimension in every finite context whose free strict ω-category is strong Steiner with the variables as basis (SSC).
2. **Word basis ([R2] Part I).** For every context, each hom 𝔉(Δ)(a, b) is freely polygraphic. Its generators are the composable words (x₁, …, x_r) of positive-dimensional variables from a to b, of degree Σ(dim xᵢ − 1). If F(Δ) is strong Steiner, the endpoint graph (one edge per positive-dimensional variable) is acyclic, so every hom basis is finite.
3. **Characterization ([R2] Parts II–III).** Fix the set O of objects. Let W_O be the maps of L-algebras fixing O whose hom maps are ω-weak equivalences in the sense of Fujii–Hoshino–Maehara (arXiv 2406.13240, 2511.09849). There is a strictification adjunction S ⊣ R between L-algebras and strict Gray-enriched categories with objects O; on the free L-algebra A_Δ its unit is the term interpretation η_Δ : A_Δ → R𝔉(Δ). For every finite Δ:

   ELid(Δ) in every dimension ⟺ FULL(Δ) in every dimension ⟺ η_Δ ∈ W_O.

   Every free Gray hom of a finite context has only identity coinductive equivalences.
4. **Low dimensions ([R2] Part IV).** ELid₀, ELid₁, ELid₂ and FULL₁, FULL₂, FULL₃ hold in every finite context (global dimensions).
5. **An unrestricted obstruction ([R2] Part VI).** In (x, y : ⋆; f : x → y; A : 1_f → 1_f) with dim A = 3, ELid₄ and FULL₅ fail. That context satisfies neither Steiner hypothesis.
6. **Decidability ([R2] Part V).** Homwise strong Steinerness is decidable from Δ: reject endpoint-graph cycles; for every hom, compute the linearization λH of its word basis, test unitality and strong loop-freeness, and compare the complete actual face table of every word generator with its prospective Steiner atom table.
7. **Full unary theory and lifted multitensor ([R2] Parts X, XIII; [M5] §3).**
   - Let Q be the full unary theory of raw L (every raw head acting in a two-vertex crossing hom). Q-algebras carry a left semimodel structure Quillen equivalent to CaTT algebras (given SSC), and Q-SSC holds: a finite Q-computad with a strong Steiner basis and atomic actual boundaries has weak strictification unit.
   - Let E′ be the Batanin–Cisinski–Weber lift to Q-algebras of the multitensor E_r(X₁, …, X_r) = L(ΣX₁ ∨ … ∨ ΣX_r)(0, r). For an acyclic endpoint graph, each raw hom A_Δ(a, b) is a free Q-computad: the declared a → b variables, together with E′ applied to shorter homs along chains of intermediate vertices.
   - E′_r sends cofibrations between cofibrant inputs to cofibrations ([R2] Part XIII). It preserves weak equivalences and homotopy colimits separately in every input, for every r ≥ 1 ([M5] (3.1)). It does not preserve ordinary pushouts ([R2] Part XII).
8. **Homwise strong Steiner suffices** (from items 3 and 7). Induct on the endpoint order. The crossing part of A_Δ(a, b) is a homotopy colimit over chains a < v₁ < … < v_k < b of E′_{k+1} on shorter homs, so (3.1) compares it with the same diagram on the strict homs. On strict strong Steiner homs, E′ computes the strict Gray tensor up to weak equivalence: E′_r(νK₁, …, νK_r) → ν(K₁ ⊗ … ⊗ K_r) is weak for finite strong Steiner K_i. Proof: replace each νK_i by a finite Q-computad C_i on its strong Steiner basis (weak by Q-SSC; (3.1) holds for arbitrary inputs, [M5] App. D6 §0). Reduce to arity 2 by [M5] App. D6 (the iterated binary E′₂ → E′_r is weak on all inputs). For a globe in the second slot this is [M5] App. D4. For a general second slot M, induct on its cells: adding x : ∂Dᵐ → M′ gives a homotopy pushout on the E′ side by (3.1), and on the strict side ν(L ⊗ M′) ⊔ ν(L ⊗ Dᵐ) over ν(L ⊗ ∂Dᵐ) is a homotopy pushout of Q-algebras, because it is the strict image, by objectwise weak equivalences, of a pushout of Q-SSC basis computads along a cofibration (as in [M5] App. D3 §2); the cube lemma closes the induction. The declared generators are then attached along their actual raw terms by cofibrant gluing ([R2] Part XV). Q-SSC applies to the result exactly when each declared generator's complete actual face table equals its Steiner atom table, which is item 6's test. So η_Δ ∈ W_O for every finite homwise strong Steiner Δ.
9. **Cones and cocones.** For Γ a pasting context, the lax cocone context (apex X, legs q_v : v → X, cells q_h : q_s ⇒ h ; q_t) and its relative Gray cylinders are homwise strong Steiner ([R1] Parts III, V, VI), so they have ELid and FULL. For every strong Steiner computad Γ, these cocone cylinders have strong Steiner strict quotients (the quotient (Γ ⋆ D⁰) ⊗ Dⁿ → K sends atoms to atoms), but they are not known to be homwise strong Steiner. Their odd duals, the cone cylinders Dⁿ ⊗ (c ⋆ Γ) relative to {c} ⊔ Γ, are in the same position.
10. **The separating example ([R1] Part II).** Objects x, y, z; 1-cells f, g : x → z, u, u′ : x → y, v, v′ : y → z; 2-cells ξ : f ⇒ uv, α : u ⇒ u′, β : v ⇒ v′, ζ : u′v′ ⇒ g, δ : f ⇒ g. Put S₀ = ξ ; ((u ◁ β) ; (α ▷ v′)) ; ζ and S₁ = ξ ; ((α ▷ v) ; (u′ ◁ β)) ; ζ, and let J : S₀ ⇛ S₁ be the whiskered directed interchanger. Add 3-cells a, b : S₁ ⇛ δ and a 4-cell c : J ; a ⇛ J ; b. Then F(Δ) is strong Steiner with the variables as basis, but the Gray hom 𝔉(Δ)(x, z) is not Steiner: c keeps its common-whisker boundary J, which the Steiner atom of c omits. Nevertheless ELid and FULL hold for this context in every dimension, by item 11.

11. **Source–sink attachment.** Let Δ = Δ⁻ + c, where c's 0-source a has no incoming and its 0-target b no outgoing positive-dimensional variable.
    - By the word-basis parse of raw homs, A_Δ(a, b) is A_{Δ⁻}(a, b) with c attached as one cell along its actual raw terms. Every subterm's endpoints lie inside its term's interval, so no new crossing root appears. Every other hom is unchanged, and the same holds strictly.
    - So if η_{Δ⁻} ∈ W_O, then η_Δ ∈ W_O if and only if the strict hom pushout 𝔉(Δ⁻)(a, b) ⊔ c is a homotopy pushout of Q-algebras. Via the unary Quillen equivalence, this asks whether a single plain CaTT context is homotopical.
    - The same lemma holds in plain CaTT, using the analogous Quillen equivalence for CaTT's full unary theory W(ΣX)(−, +). The proof is the same, with CaTT's SSC on ΣΓ in place of L's one-cut theorem.
    - Applied three times, it settles item 10:
      1. first at (x, z), using item 8 for Δ − {c};
      2. then at (f, g) inside the hom, using SSC;
      3. then at (S₀, Δ) inside the graph S₀ →J S₁ ⇉(a, b) Δ, where c attaches as an arrow J ; a → J ; b.
    - Any counterexample to Q1 must therefore resist this peeling.

## 3. Questions

**Q1 (main).** Let Δ be any finite L-context whose strict quotient F(Δ) is strong Steiner with the variables as basis. Is the strictification unit η_Δ in W_O; equivalently, do ELid(Δ) and FULL(Δ) hold in every dimension? Prove it, or give a context and the least dimension where it fails. Item 10 is not a counterexample (item 11). A natural general route: every finite CaTT polygraph whose linearization is strong Steiner, with the generators as basis, is homotopical, together with the matching crossing-part comparison.

**Q2 (main, if Q1 fails).** Give a hypothesis that a type checker can decide, implied by homwise strong Steinerness, under which η_Δ ∈ W_O, and that covers the cocone cylinders and the cone cylinders of item 9 for **every** strong Steiner computad Γ and every n. A candidate: every hom's word complex λH is strong Steiner, and the failure of atomic face tables is confined to whiskers by cells of the same hom (the form seen in item 10). Alternatively, an exact decidable criterion for η_Δ ∈ W_O among strict-quotient strong Steiner contexts.

**Q3 (fallback, only if Q1 and Q2 resist).** Are the cocone cylinders of item 9 homwise strong Steiner for every strong Steiner computad Γ (not only for pasting Γ) and every n? If not, do they still have ELid and FULL in every dimension?

## 4. What counts as a solution

A proof or disproof of Q1 in every dimension. For Q2, a decidable hypothesis with a proof. For Q3, a proof for the whole family. Constructive connecting terms are welcome but not required.

## 5. Literature (searched 2026-12-22)

- Finster–Mimram, arXiv 1706.02866; Benjamin–Markakis–Sarti, arXiv 2405.00398; Benjamin–Markakis, arXiv 2406.12127.
- Steiner, HHA 6 (2004); Ara–Maltsiniotis, arXiv 1607.00668.
- Fujii–Hoshino–Maehara, arXiv 2406.13240, 2511.09849; Batanin–Cisinski–Weber, arXiv 1106.1979.
- [R1], [R2], [M5] above.

No published result was found on relative coherence for a Gray (lax-interchange) CaTT beyond pasting, globular, one-cut and homwise strong Steiner contexts.
