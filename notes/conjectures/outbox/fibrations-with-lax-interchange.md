# Formal theory of cocartesian fibrations when interchange is only lax

## Setting

**The semantic setting.** Let Cat_ω be Loubaton's (∞,1)-category of (∞,ω)-categories (complete Segal Θ-spaces, inductive sense; Loubaton, *Categorical theory of (∞,ω)-categories*, arXiv:2406.05425), with its lax Gray tensor product ⊗, closed on both sides. Read Cat_ω as an **oriented** (∞,ω)-category 𝒦 in the sense of Gepner–Heine (*Fibrations in oriented category theory*, arXiv:2607.18418): objects are (∞,ω)-categories, and the k-cells between functors W → C are the **lax** transfors, maps W ⊗ Dᵏ → C, where Dᵏ is the walking k-globe. Horizontal composition of 2-cells α : f ⇒ f′ : A → B and β : g ⇒ g′ : B → C has two composites, joined by a directed interchange 3-cell, invertible when α or β is invertible.

**The formal setting.** A **lax homotopy 3-category** is a category 𝒢 enriched over (2-Cat, ⊗_lax), the lax Gray tensor product of strict 2-categories (Gray, *Formal category theory: adjointness for 2-categories*, LNM 391): whiskering and vertical composition strictly associative and unital, middle-four interchange of 2-cells witnessed by a chosen, generally non-invertible, 3-cell satisfying the Gray axioms. Orientation: for α : f ⇒ f′ : A → B and β : g ⇒ g′ : B → C the interchange 3-cell runs from (f β) · (α g′) to (α g) · (f′ β) (composition in diagrammatic order). Examples: the 2-Cat-enriched category 2-Cat_lax of strict 2-categories, strict 2-functors, lax natural transformations and modifications; truncations of 𝒦.

Assume 𝒢 has, as 2-Cat-enriched weighted limits: a terminal object ⊤; pullbacks; the **lax cotensor** [D¹, C], whose 1-cells W → [D¹, C] are 2-cells between 1-cells W → C and whose 2-cells are lax squares (a 2-cell from ζ₁ to ζ₂ is (u, ū) with a 3-cell ū ζ₁ ⇛ ζ₂ u); the **marked cotensor** [D¹, C]^♮ ⊆ [D¹, C], with the same 1-cells W → (–) and with 2-cells the **pseudo** squares (invertible 3-cell); hence the comma p ↓ q := [D¹, C] ×_{C × C} (A × B) and the marked comma (p ↓ q)^♮. In 2-Cat_lax, a ↓ C for a : ⊤ → C is the lax slice: 1-cells (g, θ : g f ⇒ f′).

**Two candidate definitions.** Let p : E → X and r : [D¹, E] → p ↓ X the comparison (source, and image in X).
- **(CF-lax)** r has a left adjoint ℓ in 𝒢 whose unit is invertible.
- **(CF-L)** (CF-lax), and ℓ restricts to ℓ^♮ : (p ↓ X)^♮ → [D¹, E]^♮ (up to an invertible 2-cell), left adjoint to the restriction r^♮ with the same unit and with a counit ε^♮ whose components are pseudo squares and whose naturality 3-cells are invertible.

A 2-cell into E is **cocartesian** if it lies in the essential image of ℓ (for CF-L, of ℓ^♮). A map h : F → E over X between fibrations is cocartesian if it preserves cocartesian 2-cells. For a : ⊤ → C write π_a : a ↓ C → C, φ : a ! ⇒ π_a for the universal comma 2-cell, φ̃ : ι ! ⇒ 1 for its lift to a ↓ C, and ι = (a, 1_a) : ⊤ → a ↓ C. A 2-cell τ : x ⇒ y into a ↓ C has a **filler** Θ_τ : π τ · φ x ⇛ φ y (a 3-cell of C).

**What is known.**
1. When all interchange 3-cells are invertible (a homotopy 2-category; Riehl–Verity, *Fibrations and Yoneda's lemma in an ∞-cosmos*, arXiv:1506.05500, §4–§6, Lemmas 6.2.9 and 6.2.12, dualised), with CF-lax: π_a is a cocartesian fibration and every 2-cell into a ↓ C is cocartesian; for cocartesian q : E → C and e over a there is a cocartesian h : a ↓ C → E over C with h ι ≅ e; and every ρ : h ι ⇒ h′ ι over a extends uniquely to h ⇒ h′ over C, at every level.
2. In 2-Cat_lax these statements fail as written (elementary, checked in finite locally posetal examples):
   - (CF-lax) does not determine ℓ: for E the full sub-2-category on [0] and [1] of categories with a chosen initial object and functors preserving it, and p : E → ⊤, both ℓ(x) = 1_x and ℓ([1]) = ([1] → [0]), ℓ([0]) = 1, are left adjoints of r = source with identity unit. The second lifts an identity to a non-invertible arrow and violates the Yoneda statement over C = ⊤. It fails (CF-L); the first satisfies it.
   - In the lax slice of the walking 2-cell α : f ⇒ g : 0 → 1, the 1-cell (1, α) : (1, f) → (1, g) lies over an identity and is not invertible, so it is not cocartesian: not every 2-cell into a ↓ C is cocartesian.
   - For the collage E → D¹ of ⊤ → BM, M = ({e, x}, max) with e ≤ x, and h = h′ : 0 ↓ D¹ ≅ D¹ → E sending the arrow to the cocartesian arrow e, the identity at ι has two non-isomorphic extensions to lax transformations h ⇒ h over D¹ (component e or x at the second object). Exactly one has an invertible naturality cell at the cocartesian arrow.
3. With CF-L, in 2-Cat_lax, π_a satisfies CF-L (ℓ(x, σ) = (σ, 1), with strictly natural counit), and its cocartesian 2-cells are exactly those with invertible filler.
4. Semantically, (∞,ω)-categorical straightening is known: cocartesian fibrations over X correspond to functors X → Cat_ω (Loubaton, Thm 4.1.4.2), and Gepner–Heine identify the oriented category of classified families, with cocartesian morphisms, inside an antioriented functor object (op. cit., Thms 1.8.1–1.8.2, Cor. 1.8.4). We did not find the statements below in the literature.

**The candidate theorem (DJ_L).** For a : ⊤ → C in 𝒢:
- *(DJ-cocart_L)* π_a satisfies CF-L, and a 2-cell τ into a ↓ C is cocartesian iff Θ_τ is invertible;
- *(DJ-sec_L)* for q : E → C satisfying CF-L and e : ⊤ → E over a, there is a cocartesian h : a ↓ C → E over C with h ι ≅ e;
- *(DJ-uni_L)* for cocartesian h, h′ : a ↓ C → E over C, every ρ : h ι ⇒ h′ ι over a extends to κ : h ⇒ h′ over C such that the square (ρ !, κ) from h φ̃ to h′ φ̃ is pseudo, uniquely up to invertible 3-cell among such κ, and κ is invertible iff ρ is; and the analogous statement for cells of every dimension, with the marked cotensors [Dᵏ, –]^♮.

A proof sketch of DJ_L: take h to be the target of the cocartesian lift χ of φ (as Riehl–Verity); h ι ≅ e because, by CF-L, identities have the classical universal property; h preserves cocartesian cells because the universal cocartesian 2-cell of a ↓ C has identity filler, so ℓ^♮ sends its image in q ↓ C to a pseudo square h T · χ X ≅ χ Y, and cocartesian cells left-cancel. Every interchange used has an invertible factor.

## Questions

**1 (main).** Prove or refute: in every lax homotopy 3-category 𝒢 with the limits above, the formal theory of cocartesian fibrations holds with definition CF-L, namely DJ_L at every level (all dimensions of cells, uniqueness up to invertible higher cells), with interchange used only where one factor is invertible. If it fails, give a 𝒢 where it fails and the exact additional hypothesis (on 𝒢, or a strengthening of CF-L) under which it holds. In the same generality, is ℓ unique up to invertible 2-cell under CF-L, and are cocartesian 2-cells determined by p alone?

**2.** In 𝒦: does a map of (∞,ω)-categories satisfy CF-L (read with lax and cartesian cotensors) if and only if it is a cocartesian fibration in Loubaton's sense (equivalently, classifies a functor X → Cat_ω under Gepner–Heine's straightening)? If not, which class does CF-L define, and which extra condition gives Loubaton's class? Does DJ_L hold in 𝒦 at every level, with "2-cell" read as lax transfor, and how does DJ-uni_L's class of cells (pseudo squares against φ̃) correspond to Gepner–Heine's cocartesian morphisms of classified families (Cor. 1.8.4)?

**3.** Grothendieck construction for lax colimits, in the same generality as Question 1: for every finite polygraph G and every γ : ⟦G⟧ → 𝒢 (⟦G⟧ the free object on G), is the lax colimit of γ the total object of a CF-L fibration over ⟦G⟧ with fibres γ(x) and transport γ(f), naturally in γ, in every lax homotopy 3-category with descent for CF-L fibrations along lax colimits? If the edge case (the collage of a single 1-cell) needs more than the limits listed above and DJ_L, say exactly what.
