# Initial models for lax transformations between projections

## Setting and definitions

Work in the (∞,2)-category Cat_(∞,2) of (∞,2)-categories. Lax transformations are defined with the lax Gray tensor ⊗ (Gagna–Harpaz–Lanari, *Gray tensor products and lax functors of (∞,2)-categories*, Adv. Math. 391 (2021); Campion–Kapulkin–Maehara, *A cubical model for (∞,n)-categories*, for the strict comparison). For functors F, G : A → B, a **lax transformation** α : F ⇒ G is a functor [1] ⊗ A → B restricting to F and G on the two ends. Concretely, it has components α_a : F a → G a and, for each 1-cell u : a → a′, a non-invertible 2-cell α_u : G u ∘ α_a ⇒ α_{a′} ∘ F u. These are coherent with composition and identities and natural in 2-cells. (The opposite orientation gives oplax transformations. Answers for either orientation are welcome; say which one you use.)

**Projection signatures.** A *projection signature* Σ consists of:
- a finite number m ≥ 0 of point symbols g_1, …, g_m;
- a finite list of transformation symbols α_1, …, α_r, where α_j has an arity k_j ≥ 1 and a pair of indices (s_j, t_j) ∈ {1, …, k_j}².

A **Σ-model** is an (∞,2)-category B together with objects g_1, …, g_m of B and, for each j, a lax transformation α_j : π_{s_j} ⇒ π_{t_j} between the projections B^{k_j} → B. A **strong morphism** of Σ-models (B, g, α) → (B′, g′, α′) is a functor h : B → B′ with equivalences h(g_i) ≃ g′_i and invertible modifications h ∘ α_j ≅ α′_j ∘ h^{k_j}, where h^{k_j} is the product functor and the whiskerings are the evident ones. Σ-models and strong morphisms form an (∞,1)-category Mod(Σ). (If a different but equivalent packaging of strong morphisms is more convenient, use it and state it.)

Mod(Σ) is presentable and the forgetful functor to Cat_(∞,2) is accessible and preserves limits, so Mod(Σ) has an initial object μΣ. The questions ask what μΣ is.

**The pseudo reading, for comparison.** If every α_j is required to be a pseudo-natural transformation (all α_u invertible), consider the one-point signature with one symbol α : π₁ ⇒ π₂ of arity 2. Its initial model is the walking idempotent Idem: the 1-category with one object ∗ and End(∗) = {1, e}, e∘e = e, with g = ∗ and α_{∗,∗} = e. The proof goes in four steps.
1. Reduce to (∞,1)-categories.
2. Reduce to one object, B = BE for an E₁-monoid E in spaces.
3. Identify a model structure with a coherent two-sided zero of E. The space of these is a homotopy-fixed-point space (Map_{LMod_E}(∗, E))^{hE}, and it is empty or contractible.
4. Compute the mapping space out of Idem by splitting idempotents (Lurie, *Higher Topos Theory*, §4.4.5).

So in the pseudo reading μΣ is a 1-category.

**The lax reading differs.** For the same signature with α lax, Idem is not initial. Let B be the one-object bicategory whose hom is the monoidal category (Set_∗, ∨) of pointed sets under wedge. Put g = ∗ and α_{∗,∗} = s := S⁰. For 1-cells (f, u) of B × B, let α_{(f,u)} : u ∨ s → s ∨ f collapse u to the base point and include s. This is a lax transformation π₁ ⇒ π₂. A strong morphism Idem → B would need F(e) ≅ s and F(e) ∨ F(e) ≅ F(e), but S⁰ ∨ S⁰ has three points and S⁰ has two. The obstruction is that the lax cell α_{(1,s)} : s ∨ s → s is not invertible.

## Questions

**Question 1 (main).** For an arbitrary projection signature Σ, describe the initial model μΣ in Cat_(∞,2) explicitly. The intended form is a presentation of μΣ: its objects, and its hom (∞,1)-categories as free (or freely generated up to stated relations) monoidal or multi-object structures, with the lax cells α_u as generators subject to the naturality and composition laws. In particular:
(a) decide, as a function of the combinatorics of Σ (the arities k_j and the index pairs (s_j, t_j), including s_j = t_j), when μΣ is an (∞,1)-category, when it is a 1-category, and when its homs are posets or sets;
(b) give the truncation level of each hom of μΣ, or show that it can be unbounded;
(c) state whether μΣ is obtained from the pseudo-reading initial model by a universal construction (for instance as a lax version of a localisation, or by freely adjoining non-invertible 2-cells), and if so, prove it.

**Question 2 (fallback).** If Question 1 resists, settle the case m = 1, r = 1, k = 2, (s, t) = (1, 2): one point g and one lax transformation α : π₁ ⇒ π₂ : B × B → B. A natural guess is the following. μΣ has the single object g, and End(g) is the free monoidal (∞,1)-category on an object s = α_{g,g} with morphisms λ_{f,u} : u ⊗ s → s ⊗ f, natural in f and u, subject to the lax-transformation laws (λ_{1,1} = id, λ_{f′f, u′u} the pasting of λ_{f′,u′} and λ_{f,u}). Prove or refute this guess, and give the truncation level of End(g). In particular, is End(g) a 1-category? Note that by the composition law every λ_{f,u} is a pasting of the two cells λ_{s,1} : s → s ⊗ s and λ_{1,s} : s ⊗ s → s, and naturality in 2-cells imposes relations among them.

## What is known to me

- In the pseudo reading, the answer for the signature of Question 2 is Idem (above), a 1-category.
- In the lax reading Idem is not initial (above). The pointed-set model shows that the cells λ_{1,s} and λ_{s,1} of the initial model cannot be invertible, since they map to non-invertible cells.
- Lax transformations between functors out of products are lax in each variable separately, plus an interchange condition. For lax transformations of (∞,2)-categories the Gray-tensor formalism of Gagna–Harpaz–Lanari makes this precise. I know of no computation of free (∞,2)-categories carrying lax transformations between projections. Lax-idempotent 2-monads (Kock–Zöberlein) concern a different structure: an adjunction between unit and multiplication, not a lax transformation between projections.

## What would count as a solution

A presentation of μΣ for every projection signature Σ, with a proof of initiality and the truncation levels of its homs. Alternatively, a proof that no uniform description exists, together with a decision procedure in the combinatorics of Σ for when μΣ is an (∞,1)-category. Failing that, the complete answer to Question 2.

## Literature search (2026-12-14)

Searched for free 2-categories or (∞,2)-categories generated by lax natural transformations between projection functors, lax idempotents, and absorbing objects in free monoidal categories. Found only lax-idempotent 2-monads (nLab; Kock; Zöberlein) and general lax 2-category theory (arXiv:2504.04467). Neither computes these initial models.
