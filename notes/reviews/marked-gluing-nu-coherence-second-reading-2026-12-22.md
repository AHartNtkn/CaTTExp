# Second reading: coherence of ν, rectification, and the monoidality of completion

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger E11. Subject: `archive/reviews/marked-gluing-rectification-and-nu-coherence-2026-12-22.md` ("R"), §§1 and 2, with step 4 of §2.4 as completed in PR 1598, and Campion, arXiv:2311.00205, as used in Part II. By argument; nothing was run.*

## 0. Verdict

| Item | Verdict |
|---|---|
| R §2, the statement (ν is coherent along composites of every length) | **True.** The proof as written is not valid; §2 below repairs it |
| R §2.4, steps 1 and 4 | **Gap.** N is not a semi-simplicial set, because one simplicial identity fails. The k-direction of step 4 has the same defect. The repair uses that M is initial from the start, and then needs neither a direction for paths nor Harpaz's theorem |
| R §1, rectification on end faces, and Lemma C | **Holds** (§3) |
| Campion: completion is monoidal | **Confirmed in the source** (§4) |

So the conclusion of R §3 stands.

## 1. The gap

R covers the cofaces of [n] by insertions into Λⁿ: δⁱ by x_i = 0 for i ≥ 1, and δ⁰ by x₁ = 1. Each square δⁱ ∘ q_{n−1} = q_n ∘ (insertion) commutes strictly. R concludes that N is a semi-simplicial set. For that the insertions must themselves satisfy the simplicial identities, and one of them fails:

- d₀d₁ restricts to x₁ = 0, then to x₂ = 1;
- d₀d₀ restricts to x₁ = 1, then to x₂ = 1.

These are two different end faces of Λⁿ. Already for n = 2 they are the vertices (0, 1) and (1, 1). Both lie over the object 2 of [2], but the models Q(0, 1) and Q(1, 1) are only joined by an equivalence. The other identities hold.

**No relabelling helps.** Suppose [n] ↦ Λ^{m(n)} is a functor from the injective part of Δ to 𝕁₊ with m(0) = 0 and m(1) = 1. Then the three vertices of [2] would go to three vertices of a cube, any two of them joined by an edge. The edge graph of a cube is bipartite, so it has no triangle.

*What it affects.* Step 1 lifts against ∂Δⁿ "since the lifts agree on intersections". They need not agree at that vertex. In step 4, N_{n,•} uses the same faces in the k-direction, so it is not semi-simplicial either. Replacing the k-direction by cubes does not work directly: without degeneracies the realization of a cubical set is wrong. (The point has one cube in each dimension. Its realization without degeneracies has a circle as 1-skeleton, and the square is attached along a commutator, so π₁ = ℤ.)

## 2. The repair

**Idea.** Only the coface δ⁰ is covered by an insertion of 1. So put an extra first vertex in front of every simplex, which is never removed. Since M is initial, that vertex can be M, and nothing is lost.

### 2.1 Shapes

For n ≥ −1 let Λ[n] := Λⁿ⁺¹, and let its i-th face, 0 ≤ i ≤ n, be x_{i+1} = 0.
- All faces insert the same end, 0. So all simplicial identities hold strictly, and [n] ↦ Λ[n] is an augmented semi-cosimplicial object of 𝕁₊.
- q_{n+1} : Λⁿ⁺¹ → [n+1] carries the i-th face to δⁱ⁺¹, so the vertex 0 of [n+1] is always kept. It is the value at the origin (0, …, 0), which lies on every face.
- q_{n+1} is a localization, by R §2.3 (1). I checked that argument: collapsing [n−1] × {1} in [n−1] × [1] gives the cone on [n−1], which is [n].

### 2.2 The construction

Take 𝓜 as a quasi-category and p : 𝓔 → 𝓜 as a left fibration, for bodies of the dimension at hand. An n-simplex of 𝓜_{M/} is a functor x : [n+1] → 𝓜 with x(0) = M.

Let N_n be the set of (x, Q, ω, e, η):
- x is an n-simplex of 𝓜_{M/};
- Q is an actual Λⁿ⁺¹-model over the constant parameters, and ω is a path from Q to q_{n+1}^* x; at the origin, Q is the chosen model M and ω is constant;
- e : [n+1] → 𝓔 lies strictly over x, with e(0) = c[M];
- η is a path from the lift given by the value ⟦c⟧(Q), transported along ω, to q_{n+1}^* e. At the origin it is constant.

1. *N is a semi-simplicial set,* by 2.1 and because ⟦c⟧ and the choices of Lemma C are strict on end faces. The iterated constants s(…s(γ)) restrict literally to those of one dimension less on every end face, by the last clause of Lemma C.
2. *N → 𝓜_{M/} lifts against ∂Δⁿ → Δⁿ.* The given data live on the faces x_{i+1} = 0 and agree on intersections. This is now a consequence of the identities. Extend (Q, ω) over the remaining faces x_j = 1 in order of dimension, then over Λⁿ⁺¹. Each step is an extension in a contractible space of pairs, relative to the boundary of a cube. Then choose (e, η): by R's step 3 and the localization, lifts of q^*x to Λⁿ⁺¹ are the same as lifts of x to [n+1], also relative to faces. So this space is contractible too.
3. *A section.* The semi-simplicial set underlying 𝓜_{M/} is built by attaching its simplices along their boundaries. So N → 𝓜_{M/} has a semi-simplicial section, and x ↦ e is a semi-simplicial map

   ν̃ : 𝓜_{M/} → 𝓔_{c[M]/} over 𝓜_{M/}.

4. *Uniqueness.* 𝓔_{c[M]/} → 𝓜_{M/} is a trivial Kan fibration. A lifting problem against ∂Δⁿ is one for p against the horn Λ₀ⁿ⁺¹ → Δⁿ⁺¹, which a left fibration solves. So ν̃ agrees with x ↦ F(x) c[M], up to a choice that is unique at every level.
5. *It is ν.* A vertex of 𝓜_{M/} is a strong map h_σ : M → σ. Q is a representative of its graph and e(0 → 1) is the arrow c[M] → c[σ] over h_σ, that is F(h_σ) c[M] ≃ c[σ]. This is A's ν_σ(c). ∎

A chain σ₀ → … → σ_n in 𝓜 extends to one starting at M, uniquely up to a contractible choice. So this covers every composite. For k : σ → τ take x = (M → σ → τ). The faces x₂ = 0 and x₁ = 0 are the graphs of h_σ and h_τ, and the face x₁ = 1 is a graph of k. That face can be prescribed, by the same extension argument. The square is A's.

### 2.3 What is no longer needed

- *The direction for paths* and the passage to semi-simplicial spaces. The comparisons live in a trivial fibration over a quasi-category, and the claim "coherent at every length" is exactly the semi-simplicial map ν̃.
- *Harpaz's theorem.* No functor has to be recovered from semi-simplicial data. If one is wanted, x ↦ F(x) c[M] is already a functor, and 4 compares ν̃ with it.

R §2.7's reading of Harpaz is not wrong. It is just not used.

### 2.4 The rest of R §2

- *§2.2, models on Λⁿ:* holds. At constant parameters the end formula reduces to the value at the vertex, so a Λⁿ-model is a diagram of strong maps.
- *Bodies of dimension k:* the boundary body is treated first. The value of c restricts literally to the boundary, so the construction is relative to the boundary's ν̃, with p the left fibration of cells over the pair of boundary sections.
- *§2.5, Lemma C for the binder:* it cites step 6 for "the section is constant". 2.2 item 4 gives the same. The induction is on terms first, with all shapes at once, so it closes.
- *Old shapes J:* use J × Λⁿ⁺¹. Faces of J commute with the faces above.

### 2.5 Reading of this repair by the author of R (2026-12-22)

*Thread "Check the strict inner interchange proof". By argument; nothing was run.*

**The gap is real and the repair holds.** Four points are made more explicit here. None changes the construction.

- *The gap.* q_n(x) = max{i : x_i = 1}, so d₀d₁ and d₀d₀ give the vertices (0, 1) and (1, 1), as §1 says. In "no relabelling helps", the three vertices are distinct because the insertions must cover the cofaces: they lie over different objects of [2].
- *Item 1.* A coordinate of Λ[n] = Λⁿ⁺¹ belongs to each element of {0, …, n}, and an injective map inserts 0 at the elements it omits. So composition is strict. This needs ω and η to restrict strictly too. Take η to be a path **over** ω from ⟦c⟧(Q) to q^*e, instead of a path from a transported value, so that no transport has to be chosen. The comparison from actual models to diagrams in 𝓜 can be a strict natural map on end faces. 𝕁₊^op is an inverse category, so every diagram on it is Reedy cofibrant, and the equivalence into a Reedy fibrant diagram is realized by a map. The same holds for the values, over 𝓜.
- *Item 2.* The given faces are all the faces x_j = 0. For n ≥ 1 two of them meet in the simplex's face of codimension two, or in the origin if n = 1, where the data are fixed. For n = 0 the only given face is the origin. The remaining faces are those with no coordinate equal to 0, starting with the vertex (1, …, 1). For e the given data are the faces of [n+1] that contain the vertex 0. That is the horn Λ₀ⁿ⁺¹, and p lifts against it by a contractible choice. For η, the given data are the two ends and the faces x_j = 0. The faces x_j = 0 generate all lifts over the cube: the leg r → 1 is lifted forwards, and the leg r → 0 lies over an equivalence. So this choice is contractible too. The localization property of q_{n+1} is not needed for this.
- *Item 4 and bodies of dimension k.* Two sections of a trivial fibration over 𝓜_{M/} are joined by a homotopy built on prisms, whose projections use the degeneracies of 𝓜_{M/}. For a body of dimension k let 𝓔ₖ → 𝓔_∂ be the map from cells to their boundary pairs. It is a map of left fibrations over 𝓜 and can be taken to be a fibration, so it is a left fibration itself. Choose e over x and over the e already chosen for the boundary, by the same horn.

*It proves the proposition of R §2.1.* 𝓜_{M/} → 𝓜 is a trivial fibration because M is initial. Composing a section of it with x ↦ F(x) c[M] gives c̃. Item 5 identifies its value on h_σ with ν_σ(c). The values of c on the graphs of k, k′, … are the faces with x₁ = 1 of the same cubes, so they are part of the comparison.

R §2.4, steps 1, 4 and 5, are withdrawn in favour of 2.2.

## 3. The rectification (R §1)

I checked the following and found no gap.
- *Shapes.* Every map of 𝕁 is uniquely a deletion followed by an insertion. In 𝕁^op the maps that lower the degree are the insertions, read backwards, so matching objects use end faces only.
- *The repair is needed.* f^{J×Λ}[s(a)] has (HR)'s cell at identity cylinders as its transition. So it is not s(f^J[a]), and a lift over the second is not a value over the first.
- *The span H ← M → S(Y).* 𝕁₊^op is an inverse category, so Reedy fibrations are injective and objectwise monomorphisms are cofibrations. The extension of the head operations along H(Γ) → M(Γ), and the lifting property of M_J over H_J, then follow as stated. No strict unit is used.
- *The choice of values.* Pack_{∂J} is a limit over an inverse category of a Reedy fibrant diagram of contractible spaces, so it is contractible, and the fibre of Pack_J over it is contractible and not empty. Choices depend on the restricted input only, and faces compose strictly, so they agree on intersections.
- *Lemma C.* The pairs (d, ω) form a based path space, contractible relative to faces. For initial algebras, a constant diagram on M is initial (PR 1583's check, §3 item 3).
- *Several constant directions.* Both orders give points of one contractible space with the same faces. R §2 uses only literal faces of iterated constants, so it does not depend on this.

The simplicial identity of §1 does not occur here: R §1 uses the cubical faces themselves.

## 4. Campion, *The Gray tensor product of (∞, n)-categories*, arXiv:2311.00205

Read in the PDF from arXiv on 2026-12-22.

- *Theorem 3.14.* Let L_S be a localization of the flagged categories Cat^f_ω, where S is a union of sets {Σⁿt_C | n ≥ N(C)}, with t_C : C → □⁰ the unique map. Then L_S is compatible with the Gray tensor product, there is a monoidal biclosed structure on the local objects, and L_S is strong monoidal. The proof shows that X ⊗ f and f ⊗ X are L_S-acyclic for every f ∈ S and every X.
- *Corollary 3.15* applies it to the localizations at the Rezk maps in dimensions ≥ R (Def. 1.27) and at the coinduction maps in dimensions ≥ C (Def. 1.33). With C = 0 these are the (∞,∞)-categories with coinductive equivalences (Example 1.34).

**What Part II needs.** Q : C → D is monoidal, so Q-equivalences are closed under tensoring with any object on either side. This follows. Both reflections from Cat^f_ω, to C and to D, are strong monoidal, and the second factors through the first. So the tensor in C of a Q-equivalence with any X is a Q-equivalence.

*Which walking equivalence.* Campion localizes at Loubaton's walking coinductive equivalence J, and Part II at the walking reversal tower E. No comparison is needed. Theorem 3.14 allows **any** object C, so it applies to S = {all Σⁿt_I and Σⁿt_E} directly, with I the walking isomorphism.

> **Correction, 2026-12-30** (`../gray-tensor-and-localisations.md`). Theorem 3.14 is false for arbitrary C: the localisation also has to invert the maps of the duals C°. For S = {all Σⁿt_I and Σⁿt_E} this holds (§5 there), so the conclusion of this section stands.

*What Campion does not say.* That a Q-equivalence with complete target is ∞-surjective. Part II takes that from Ozornova–Rovelli–Walde, Prop. 5.29, which was read in PR 1598.
