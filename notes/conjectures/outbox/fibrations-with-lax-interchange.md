# Formal theory of cocartesian fibrations when interchange is only lax

## Setting

**The semantic setting.** Let Cat_ω be Loubaton's (∞,1)-category of (∞,ω)-categories (complete Segal Θ-spaces, inductive sense; Loubaton, *Categorical theory of (∞,ω)-categories*, arXiv:2406.05425), with its lax Gray tensor product ⊗, closed on both sides. Read Cat_ω as an **oriented** (∞,ω)-category 𝒦 in the sense of Gepner–Heine (*Fibrations in oriented category theory*, arXiv:2607.18418): objects are (∞,ω)-categories, and the k-cells between functors W → C are the **lax** transfors, maps W ⊗ Dᵏ → C, where Dᵏ is the walking k-globe. In 𝒦, horizontal composition of two 2-cells α : f ⇒ f′ : A → B and β : g ⇒ g′ : B → C has two composites, (f β) · (α g′) and (α g) · (f′ β), joined by a directed interchange 3-cell that is not invertible in general. It is invertible when α or β is invertible.

**The formal setting.** Abstracting from 𝒦, call a **lax homotopy 3-category** a category 𝒢 enriched over (2-Cat, ⊗_lax), the lax Gray tensor product of strict 2-categories (Gray, *Formal category theory: adjointness for 2-categories*, LNM 391). Equivalently: objects, 1-cells, 2-cells and 3-cells, with whiskering and vertical composition strictly associative and unital, and with middle-four interchange of 2-cells witnessed by a chosen, generally non-invertible, 3-cell satisfying the Gray axioms. Every truncation of 𝒦 above (objects, maps, lax transfors, lax modifications up to invertible 4-cells, made strict) is the motivating example.

Assume 𝒢 has, as 2-Cat-enriched weighted limits:
- a terminal object ⊤;
- pullbacks (with the strict, all-invertible cone weight);
- the **lax cotensor** [D¹, C] by the walking arrow, whose 1-cells W → [D¹, C] correspond to 2-cells between 1-cells W → C, and whose higher cells correspond to cells of the lax Gray cylinder (W ⊗ D¹ → C, with W ⊗ D¹ the lax Gray tensor in the 2-Cat-enriched sense);
- hence **comma objects** p ↓ q := [D¹, C] ×_{C × C} (A × B) for p : A → C, q : B → C.

A 1-cell p : E → X is a **cocartesian fibration** if the comparison r : [D¹, E] → p ↓ X (an arrow of E goes to its source and its image in X) has a left adjoint ℓ in 𝒢 whose unit is invertible. A 1-cell h : F → E over X between cocartesian fibrations is **cocartesian** if it sends cocartesian 2-cells to cocartesian 2-cells (a 2-cell into E is cocartesian if it is in the essential image of ℓ). For a : ⊤ → C write π_a : a ↓ C → C for the codomain projection and ι = (a, 1_a) : ⊤ → a ↓ C.

**What is known.** When the interchange 3-cells are all invertible (a homotopy 2-category in the sense of Riehl–Verity), the following holds (Riehl–Verity, *Fibrations and Yoneda's lemma in an ∞-cosmos*, arXiv:1506.05500, §4–§6; their Lemmas 6.2.9 and 6.2.12, dualised to cocartesian fibrations):

- **(DJ-cocart)** π_a is a cocartesian fibration, and every 2-cell into a ↓ C is π_a-cocartesian.
- **(DJ-sec)** for a cocartesian fibration q : E → C and e : ⊤ → E over a, there is a cocartesian h : a ↓ C → E over C with h ι ≅ e.
- **(DJ-uni)** any 2-cell ρ : h ι ⇒ h′ ι over a between such maps extends uniquely to a 2-cell h ⇒ h′ over C, invertible when ρ is; and so on at every level by fibrewise cotensors.

The Riehl–Verity proof of (DJ-sec) takes h to be the target of a cocartesian lift χ of the universal comma 2-cell φ : a ∘ ! ⇒ π_a, and shows h is cocartesian by the middle-four interchange equation h τ · χ = χ · e ! τ for an arbitrary 2-cell τ into a ↓ C, followed by left cancellation of cocartesian cells. With lax interchange that equation is replaced by a directed 3-cell, χ is not invertible, and τ is arbitrary, so the step does not go through as written.

Semantically, (∞,ω)-categorical straightening is known: cocartesian fibrations over X correspond to functors X → Cat_ω (Loubaton, Thm 4.1.4.2), and Gepner–Heine identify the oriented category of classified families, with cocartesian morphisms, inside an antioriented functor object (op. cit., Thms 1.8.1–1.8.2, Cor. 1.8.4). We did not find the statements below for lax transfors in the literature.

The related **Grothendieck construction for lax colimits**: for a finite graph (more generally, a finite polygraph) G and a diagram γ : ⟦G⟧ → 𝒦, the lax colimit of γ is the total object of a cocartesian fibration over the free (∞,ω)-category ⟦G⟧ on G, with fibres γ(x) and transport γ(f). In the invertible-interchange setting it follows from descent along colimits plus the edge case (the collage of a single functor), and the edge case uses (DJ-sec) and (DJ-uni) to compute the homs of the collage.

## Questions

**1 (main).** Determine exactly which part of the formal theory of cocartesian fibrations survives in every lax homotopy 3-category 𝒢 with the limits above, and prove it. In particular:
- (a) Do (DJ-cocart), (DJ-sec) and (DJ-uni), with every level of (DJ-uni), hold in every such 𝒢? If yes, give a proof that uses interchange only in its directed form, or only where one factor is invertible.
- (b) If not, give a 𝒢 in which one of them fails, and give the strongest correct replacement statement. Candidates: (DJ-sec) with a lax (not cocartesian) map h; (DJ-uni) for lax 2-cells only in one orientation; or the original statements under an extra hypothesis, such as invertibility of interchange 3-cells in which one factor is a cocartesian 2-cell. State which hypothesis is exactly needed.
- (c) Whatever the answer to (a)–(b), does the oriented (∞,ω)-category 𝒦 of (∞,ω)-categories and lax transfors satisfy (DJ-cocart), (DJ-sec) and (DJ-uni) at every level, with "2-cell" read as lax transfor? A proof from (∞,ω)-categorical straightening is fine.

**2.** In the same generality, does the Grothendieck construction for lax colimits hold: for every finite polygraph G and every γ : ⟦G⟧ → 𝒦, is the lax colimit of γ the total object of a cocartesian fibration over ⟦G⟧ with fibres γ(x) and transport γ(f), naturally in γ, in every lax homotopy 3-category with descent for cocartesian fibrations along lax colimits? If the edge case needs more than the limits listed above, say exactly what.

