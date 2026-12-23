# Adjunctions, limits, induction and localisations, written out

*2026-12-23, ledger S106. "Verify the repaired inner interchange proof", at the coordinator's request. By hand, argument level. **§§1–4 are read and hold** (`reviews/standard-results-adjunctions-check-2026-12-23.md`; its points A-1 to A-5 are written in). **§§5–8 are read and hold** (`reviews/standard-results-5-8-check-2026-12-23.md`), with its corrections made. These are the rows of `wanted-results.md` §3 that so far had one line in place of a proof. The order is by how much ordinary mathematics uses them. Rules: `../spec/kernel-summary.md` as of this day.*

*Notation.* f ; g is f first, and α · β is α first. f ◃ α and α ▹ g put a map before or after a cell. I = ⟦D¹⟧. For L : C → D, the comma L ↓ D has the points (c, d, g : L c → d), and C ↓ U the points (c, d, f : c → U d).

## 0. Outcome

| Row | Where | What the proof uses |
|---|---|---|
| An adjunction is an equivalence L ↓ D ≃ C ↓ U | §1, Theorem 1 | last structures, (eqv), lift→ for commas as fibrations |
| Adjoints are unique; adjunctions compose | §2 | the same |
| Adjunctions act on Fun(J, –) | §2, Lemma 4 | (prod), to read a pseudo cell on C as a map C × I → C |
| Fully faithful iff the counit is invertible | §3 | the same |
| Mates | §4 | last structures only |
| Limits and colimits in an object | §5 | the theorem on adjoints from universal arrows |
| Limits of functors are computed at each object; limits commute | §5, Corollary 8 | §§1, 2. *Not in the list before* |
| Induction on ℕ and on every first structure | §6 | first structures |
| Homs of a localisation | §7 | (effective) at ≡ and →, through the rules for maps |
| Every functor into groupoids is a colimit of representables | §8 | localisation of a family, Yoneda. *Its old proof used removed rules* |

**The rules in the list stay as they are.** What the rows on adjunctions say follows from η, ε and the triangle laws by coherence and (eqv): Theorem 1 in the first direction, the remark in §2, and the formulas of §§3, 4. The proofs by commas here are shorter, and they use lift→, since they use that commas are fibrations. The converse half of Theorem 1, that every equivalence of commas is an adjunction, needs it.

## 1. An adjunction is an equivalence of commas

A cell α : f → g of maps X → Y has a naturality square at every arrow of X, and in general the square is filled by a directed cell. α is **pseudo** if all these fillers are invertible. This is Inv of one interchange cell, at the universal arrow of X. Composites of pseudo cells, and pseudo cells with maps before or after them, are pseudo.

> **Definition.** An adjunction is L : C → D, U : D → C, pseudo cells η : 1 → L ; U and ε : U ; L → 1, and cells of type ≡
>
>     (T1)   (η ▹ L) · (L ◃ ε) ≡ 1_L          (T2)   (U ◃ η) · (ε ▹ U) ≡ 1_U.

*Which commas are fibrations.* L ↓ D → D is the free cocartesian fibration on L, and C ↓ U → C the free cartesian one on U. L ↓ D → C is the base change along L of dom : [I, D] → D, and C ↓ U → D the base change along U of cod : [I, C] → C. So each comma is a cocartesian fibration over D and a cartesian one over C (`fibrations-from-cells.md` §3). The lift at (c, d, g) of v : d → d′ is the arrow (1_c, v) with a unit as 2-cell. So is the lift (u, 1_d) over C. **All these lifts have invertible 2-cells.**

> **Lemma 0 (Yoneda for commas).** Let L : C → D and let E be an object over C × D whose map to D is a cocartesian fibration with lifts over identities of C. Then maps L ↓ D → E over C × D that preserve the lifts over D are the same as maps e : C → E over (1, L), by restriction to the points (c, L c, 1). For E = L′ ↓ D, such a map is a cell a : L′ → L, and the map is g ↦ a · g. For E = C ↓ U it is a cell η : 1 → L ; U, and the map is g ↦ η_c · U g.

*Proof.* The first sentence is the Yoneda lemma with parameters (`yoneda-kan-and-quotients.md` §2; `fibrations-from-cells.md` §5) over the base D, for X = C with the map L. That the map lies over C is kept, since the lifts lie over identities of C. A section of L′ ↓ D over (1, L) is a cell L′ → L by the rule for limits, and the same for C ↓ U. The formula is the transport of the chosen point along g. ∎

> **Theorem 1.** Let L : C → D and U : D → C. A cell η : 1 → L ; U is the unit of an adjunction iff the map Φ : L ↓ D → C ↓ U, Φ(g) = η_c · U g, is an equivalence. Every equivalence L ↓ D ≃ C ↓ U over C × D is of this form. Given η, the pair (ε, T1) is then unique, and the inverse is Ψ(f) = L f · ε_d.

*It is not an equivalence of data.* (T2) can be changed by an automorphism of 1_U. The coherent notion is the equivalence itself (`monads-and-fractions.md` §6).

*Proof, from the adjunction.* Φ and Ψ are maps into last structures, given by the formulas at the universal point.
- Ψ Φ(g) = L η_c · L U g · ε_d. The square of ε at g is ε_{L c} · g ≡ L U g · ε_d, since ε is pseudo. So this is L η_c · ε_{L c} · g, and that is g by (T1).
- Φ Ψ(f) = η_c · U L f · U ε_d. The square of η at f gives f · η_{U d} · U ε_d, and that is f by (T2).

These are cells of type ≡ between the last entries, over identities of c and d. So Ψ Φ ≡ 1 and Φ Ψ ≡ 1, by uniqueness into a last structure.

*Proof, from the equivalence.* Φ and Ψ are inverse maps over C × D, so they preserve lifts over D and over C, because a lift is defined by a property.
1. *The formulas.* Let η be the image of the points (c, L c, 1) under Φ. By Lemma 0, Φ(g) ≡ η_c · U g. Let ε be the image of the points (U d, d, 1) under Ψ. By the dual of Lemma 0, over the base C, Ψ(f) ≡ L f · ε_d.
2. *The laws.* Ψ Φ ≡ 1 at the points (c, L c, 1) is L η_c · ε_{L c} ≡ 1. Φ Ψ ≡ 1 at (U d, d, 1) is η_{U d} · U ε_d ≡ 1. As cells of type ≡ over C, and over D, these are (T1) and (T2).
3. *η is pseudo.* Let u : c → c′ be the universal arrow of C. In L ↓ D the arrow (u, L u) from (c, L c, 1) to (c′, L c′, 1) is the cocartesian lift (1_c, L u) over D, to (c, L c′, L u), and then the cartesian lift (u, 1) over C, to (c′, L c′, 1). Its 2-cell is a composite of units, so by (unit) at an arrow this is the arrow that the section c ↦ (c, L c, 1) has at u. Φ sends both lifts to lifts, and these have invertible 2-cells. So the 2-cell of the image is invertible, and it is the filler of the square of η at u. The proof for ε is the dual one. ∎

*So "pseudo" is no extra demand.* An equivalence of commas gives it, and without it the formulas do not give one.

## 2. Uniqueness and composition

> **Proposition 2.** Let L ⊣ U and L′ ⊣ U with units η, η′. There is exactly one cell a : L′ → L with η′ · (a ▹ U) ≡ η, and it is invertible. The same holds for right adjoints.

*Proof.* Φ′ : L′ ↓ D ≃ C ↓ U sends the point (c, L c, a_c) to η′_c · U a_c. So a is the section Φ′⁻¹(η), and it is unique. Θ := Φ ; Φ′⁻¹ is an equivalence L ↓ D ≃ L′ ↓ D over C × D, and it is g ↦ a · g, by Lemma 0. Its inverse is g′ ↦ b · g′ for a cell b : L → L′. At identities, the two composites give a · b ≡ 1 and b · a ≡ 1. So a is invertible. ∎

*Remark.* One can also write the two cells down: a_c = L′ η_c · ε′_{L c} and b_c = L η′_c · ε_{L′ c}, with a · b ≡ 1 by the square of ε′ at b, the square of η at η′ and two triangle laws. This uses the coherence rule and Inv only, and no lift→.

> **Proposition 3.** Let L ⊣ U between C and D, and M ⊣ V between D and E. Then L ; M ⊣ V ; U, with unit η_c · U(η̂_{L c}), where η̂ is the unit of M ⊣ V.

*Proof.* Pull M ↓ E ≃ D ↓ V back along L. This is (L ; M) ↓ E ≃ L ↓ V over C × E. Pull L ↓ D ≃ C ↓ U back along V. This is L ↓ V ≃ C ↓ (V ; U) over C × E. The composite is an equivalence over C × E, so Theorem 1 applies. The unit is the image of 1 : M L c → M L c. The first equivalence sends it to η̂_{L c}, and the second one to η_c · U(η̂_{L c}). ∎

> **Lemma 4.** If L ⊣ U, then composition with L and with U gives Fun(J, C) ⇄ Fun(J, D) with L_J ⊣ U_J.

*Proof.* A pseudo cell of maps C → C is a map C × I → C (Theorem 1 of `product-comparison.md` at I). Composition with it is a map Fun(J, C) × I → Fun(J, C), so again a pseudo cell. The two laws are cells of type ≡, and composition keeps them. ∎

## 3. When an adjoint is fully faithful

> **Proposition 5.** Let L ⊣ U. U is fully faithful iff ε is invertible, and L is iff η is.

*Proof.* U is fully faithful iff D ↓ D → U ↓ U, v ↦ U v, is an equivalence over D × D. Here U ↓ U is the pullback of C ↓ U along U in the first place. By Theorem 1 it is equivalent to (U ; L) ↓ D, by Ψ. *Without lift→:* if ε is invertible, v ↦ U v has the inverse f ↦ ε_d⁻¹ · L f · ε_{d′}. If U is fully faithful, let b : d → L U d be the arrow with U b ≡ η_{U d}. Then U(b · ε_d) ≡ 1, so b · ε_d ≡ 1, and ε_d · b ≡ L U b · ε_{L U d} ≡ L η_{U d} · ε_{L U d} ≡ 1.

*By commas.* The composite sends v : d → d′ to L U v · ε_{d′} ≡ ε_d · v. So it is the map D ↓ D → (U ; L) ↓ D that belongs to the cell ε : U ; L → 1 in Lemma 0. If ε is invertible, composition with ε⁻¹ is an inverse. If the map is an equivalence, its inverse is g ↦ b · g for a cell b, and at identities b and ε are inverse to each other, as in Proposition 2. The second claim is the dual. ∎

*Example.* Sets in groupoids, groups in monoids, sheaves in presheaves: the counit L U d → d is an isomorphism.

## 4. Mates

Let L ⊣ U between C and D, L′ ⊣ U′ between C′ and D′, f : C → C′ and g : D → D′.

> **Proposition 6.** Pseudo cells σ : f ; L′ → L ; g and pseudo cells τ : U ; f → g ; U′ correspond, by
>
>     τ = (η′ at f U d) · U′ σ_{U d} · U′ g ε_d,       σ = L′ f η_c · L′ τ_{L c} · ε′_{g L c}.
>
> The correspondence respects pasting of such squares in both directions.

*Proof.* Both correspond to pseudo cells ρ : f → L ; g ; U′.
- *σ and ρ.* ρ_c = η′_{f c} · U′ σ_c and σ_c = L′ ρ_c · ε′_{g L c}. This is Theorem 1 for L′ ⊣ U′ at the points (f c, g L c). It uses that η′ and ε′ are pseudo, and nothing about σ.
- *τ and ρ.* ρ_c = f η_c · τ_{L c} and τ_d = ρ_{U d} · U′ g ε_d. From ρ: f η_c · ρ_{U L c} · U′ g ε_{L c} ≡ ρ_c · U′ g(L η_c · ε_{L c}) ≡ ρ_c, by the square of ρ at η_c and (T1). From τ: f η_{U d} · τ_{L U d} · U′ g ε_d ≡ f(η_{U d} · U ε_d) · τ_d ≡ τ_d, by the square of τ at ε_d and (T2). **Here ρ and τ have to be pseudo.**

Composites of pseudo cells are pseudo, so each of σ, ρ, τ is if one of the others is.

*Pasting along the adjunctions' direction.* Let M ⊣ V between D and E, M′ ⊣ V′ between D′ and E′, h : E → E′ and σ̂ : g ; M′ → M ; h, with ρ̂ and τ̂. The pasted cell is M′ σ_c · σ̂_{L c}. Its ρ is η′ · U′ η̂′ · U′ V′ M′ σ · U′ V′ σ̂_L ≡ η′ · U′ σ · U′ η̂′_{g L} · U′ V′ σ̂_L = ρ · U′ ρ̂_L, by the square of η̂′ at σ. From the side of τ, the pasted cell is τ_{V e} · U′ τ̂_e, and its ρ is f η · f U η̂_L · τ_{V M L} · U′ τ̂_{M L} ≡ f η · τ_L · U′(g η̂_L · τ̂_{M L}) = ρ · U′ ρ̂_L, by the square of τ at η̂. They agree.

*Pasting in the other direction.* Let σ₂ : f₂ ; L″ → L′ ; g₂ be a second square, after f and g. The pasted cell is (σ₂ at f c) · g₂ σ_c. Its mate is η″ · U″ σ₂ · U″ g₂ σ · U″ g₂ g ε. The composite of the mates is f₂ τ_d · τ₂ at g d, which is f₂ τ_d · η″ · U″ σ₂ · U″ g₂ ε′_g. Move f₂ τ_d past η″ and σ₂ by their squares. This gives η″ · U″ σ₂ · U″ g₂ (L′ τ_d · ε′_{g d}), and L′ τ_d · ε′_{g d} ≡ σ_{U d} · g ε_d by the first two formulas and the square of ε′ at g ε_d. So it is the mate of the pasted cell. ∎

**The mate of an invertible cell need not be invertible.** Take L′ = U′ = 1 on D, f = L, g = 1 and σ = 1. Then τ = ε. That the mate is invertible is the Beck–Chevalley condition, and it has to be assumed or proved in each case.

*For lax σ* the first half still holds, and the second is false. *Example* (from the review): D = ⊤, C = I and U the end 1, so L ⊣ U says that 1 is terminal in I; L′ = U′ = 1, and g picks an object x of C′. Then τ is one arrow f(1) → x, and a lax ρ is two arrows f(0) → x, f(1) → x with a directed 2-cell between the first one and the composite f(0) → f(1) → x. Going from ρ to τ and back replaces the first arrow by the composite.

## 5. Limits and colimits in an object

Let J be an object and Δ : C → Fun(J, C) the constant diagrams, the transpose of the projection J × C → C. Write E := Fun(J, C), with ι : Core(E) → E.

> **Proposition 7.** Suppose given l : Core(E) → C and an arrow λ : l ; Δ → ι that is a limit cone at each diagram, that is, composition with λ is an equivalence C ↓ l ≃ Δ ↓ ι over C × Core(E). Then there is lim : E → C, right adjoint to Δ, with ι ; lim ≡ l and with counit λ over Core(E). For colimits, with arrows ι → l ; Δ, there is colim ⊣ Δ in the same way.

*Proof.* For colimits this is the theorem of `wanted-rows-derivations.md` §3 at U := Δ, word for word. It gives an equivalence of commas, so an adjunction by Theorem 1. For limits it is the image of that theorem under the duality D, which reverses the cells of every dimension. D sends derivations to derivations (sheet §7), it exchanges the two sides of a comma, and it sends Fun(J, C) and Δ to those of the duals. ∎

*What a user has to do.* One construction, for a diagram X that varies over a groupoid of parameters: an object l(X) and a cone λ_X : Δ l(X) → X, with the usual property. The action of lim on arrows of diagrams, and all its coherence, come from the theorem. *Example.* In sets, J = 2: l(X, Y) := X × Y with its two projections. The proposition gives the functor × : Set × Set → Set.

*Lax limits.* The theorem holds for any functor U. With Δ : C → J\C, where the arrows of J\C are the lax transformations, it is the statement for lax limits. Neither the statement nor the proof changes.

> **Corollary 8.** (a) If C has limits of shape J, so does Fun(A, C), and they are computed at each object of A. (b) If C has limits of shape J and of shape K, they commute: lim_J lim_K ≃ lim_K lim_J. The same for colimits.

*Proof.* (a) By Lemma 4, Δ_A ⊣ lim_A between Fun(A, C) and Fun(A, Fun(J, C)). The last object is Fun(J, Fun(A, C)), since both have the maps J × (A × W) → C as W-points, and this turns Δ_A into the constant diagrams for Fun(A, C). Composition with a map a : V → A commutes with composition with lim, so the value at a is the limit of the values at a. (b) Both sides are right adjoint to the constant diagrams C → Fun(J × K, C), by Proposition 3. So they agree, by Proposition 2. ∎

## 6. Induction

> **Theorem 9.** Let Δ be a first signature with first structure (U, η), and let p : E → U be a map. Let σ be a structure of Δ on E such that p is a morphism from σ to η. Then there is s : U → E with s ; p ≡ 1. It is a morphism η → σ over 1, so it has the prescribed values on the constructors. Any two such sections are joined, by a cell over the identity of U.

(I write one sort, unbased. With more sorts, or over a base t, read families of maps over t.)

*Proof.* Let s := [σ], the morphism η → σ of (lift). The composite s ; p is a morphism η → η. A morphism out of η is unique: (nat) at the term [–] gives [η] ; h ≡ [τ] for h : η → τ, and [η] ≡ 1 by (unit). So s ; p ≡ 1, and this is a cell of morphisms. That is, on each constructor it agrees with the cells that make s and p morphisms.

Let s′ be a second one, with q′ : s′ ; p ≡ 1 a cell of morphisms, and q the one for s. Let E₂ be the object of cells s n ≡ s′ n over the identity of n: the last structure with n : W → U, k : n ; s ≡ n ; s′ and t : (k ▹ p) · (n ◃ q′) ≡ n ◃ q. The targets of Δ are `lim`, so s, s′, q and q′ make E₂ a structure of Δ over η. By the first part E₂ → U has a section, and this is a cell s ≡ s′ over the identity. ∎

**The form that is used.** For ℕ, with (0, suc): let p : E → ℕ be any family, e₀ a point of E over 0, and step : E → E a map with step ; p ≡ p ; suc. Then there is s : ℕ → E with s ; p ≡ 1, s(0) ≡ e₀ and s(suc n) ≡ step(s n). A map step over suc is the same as a map of families from E(n) to E(suc n), by the universal property of the pullback. So this is the usual rule: from E(0) and E(n) → E(n + 1), a section.

*With parameters.* Let A be an object and p : E → A × ℕ, with e₀ : A → E over (a, 0) and step over (a, n) ↦ (a, suc n). Let E′ be the last structure with the points n and a map A × W → E over (a, n). It has a map to ℕ, and e₀ and step give 0 and step on E′. A section of E′ is a section of E.

*A property.* If p : E → ℕ is monic, the section makes it an equivalence. So a property that holds at 0 and passes from n to n + 1 holds at every n, where "property" means a monic family.

*Example.* 0 + n ≡ n, with n + 0 := n and n + suc m := suc(n + m). Let E have the points n with a cell r : 0 + n ≡ n. e₀ is the computation cell at 0. The step sends r to 0 + suc n ≡ suc(0 + n) ≡ suc n, by suc r. The section is a cell between the two maps n ↦ 0 + n and n ↦ n.

*Other first structures.* For lists, step takes A × E → E. For a pushout or a localisation, a structure on E over η is a map on each piece and a cell over each cell constructor. If the signature has the datum of ‖–‖ₙ, E has to have it too. That is the case when p has the datum relative to U, for U a groupoid when the family has n-truncated fibres.

## 7. Homs of a localisation

Let w : G ⊗ I → C be a family of arrows, with ends w₀, w₁ : G → C, and G any object. S := C[W⁻¹] is the pseudo pushout of G ← G ⊗ I → C, by the projection pr and w. So a map S → Z is a map C → Z that makes the cell w invertible. Let γ : C → S. For a fibration F over C, write h_F : w₀*F → w₁*F for its transport along w. I say that F **inverts W** if h_F is invertible.

*Example.* C = BN, the free category on one loop, and w the loop. S is the circle.

> **Lemma 10.** Pullback along γ is an equivalence from fibrations over S to fibrations over C that invert W, with their maps, in every context.

*Proof.*
1. *Maps over the cylinder.* For fibrations M, N over G, the maps pr*M → pr*N over G ⊗ I are the pairs m₀, m₁ : M → N with a cell m₁ ≡ m₀, by the rule for maps at →, since the transports are identities. So pullback along pr is an equivalence on maps.
2. *Maps.* By the rule for maps at ≡, Map_S(M, N) is the pullback of Map_C(γ*M, γ*N) and Map_G(M|G, N|G) over the maps on G ⊗ I. One leg is an equivalence by 1. So Map_S(M, N) ≃ Map_C(γ*M, γ*N).
3. *Objects.* γ*M inverts W, since w ; γ is invertible. Conversely let F invert W. Over G ⊗ I take w*F → pr*w₁*F, given by h_F at 0 and by the identity at 1. The square commutes. Since h_F is an equivalence over G it preserves lifts, so this is a map of fibrations. It is an equivalence, with inverse (h_F⁻¹, 1). By (DESC) at ≡, F and w₁*F are glued to a fibration F̄ over S with γ*F̄ ≃ F. ∎

> **Theorem 11.** Let x : X → C. The family T := γ*(γ x ↓ S), with its section 1_{γ x} over x, is the free fibration on x among those that invert W: for every F over C that inverts W, restriction to the section is an equivalence from maps T → F to sections of F over x. So if H, with a section u over x, inverts W and has this property, then for every y : V → C
>
>     H_y ≃ Hom_S(γ x, γ y),       u ↦ 1.

*Proof.* T inverts W by Lemma 10. For F with F ≃ γ*F̄, Map_C(T, F) ≃ Map_S(γ x ↓ S, F̄) by Lemma 10. By the Yoneda lemma over S these are the sections of F̄ over γ x, that is, of F over x. Two families with the same universal property are equivalent, by an equivalence that takes u to 1. Take the fibre at y. ∎

*In words:* the elements of H_y are made from u by moving along arrows of C and backwards along arrows of W. These are the zigzags.

*Example.* C = BN. A family over C is an object with an endomorphism, and it inverts W if that is invertible. H = ℤ with n ↦ n + 1 and u = 0: a map from it to (F, f) with f invertible is a point of F. So the loops of the circle are ℤ.

**H as a first structure.** T exists already, so the theorem needs no construction of H. A user can also write H as a first signature over C: a sort X over C with the data of a fibration, a point u over x, and an inverse of h : w₀*X → w₁*X on each side,

    s, s′ : w₁*X → X over w₀,      h(s(g, e)) ≡ e,      s′(g, h(e)) ≡ e.

The source w₁*X = G ×_C X is a limit in which X occurs in a target only, so it is a covariant expression, and the targets are X. That is all the sheet asks of a first signature. **G → C need not be a fibration:** "linear" is a condition on *last* signatures only.

*Corrected 2026-12-23.* The first version of this paragraph said that the source had to be linear, called the obvious signature illegal, and replaced it by a longer one. That was wrong, and the remark against `reviews/wanted-results-last-rows-check-2026-12-23.md` §5 is withdrawn.

## 8. Every functor into groupoids is a colimit of representables

A functor from C to small groupoids is, without a universe, a cocartesian fibration p : E → C whose fibres are groupoids. The functor represented by an object e ↦ p e is the free fibration p e ↓ C.

> **Theorem 12.** Let E → C be a cocartesian fibration, and T E = E ↓ C the free fibration on the map p, the family of all representables p e ↓ C for e in E. Let v : e → e′ run through the arrows of E that are lifts. They are given by e and p v, so together with f they form an object, of points (e, p v, f). Then α : T E → E is the localisation of T E, as a family over C, at the arrows
>
>     (v, 1) : (e, p v · f) → (e′, f),       f : p e′ → c.
>
> ("At the arrows" means that the whole cell over this object is inverted, with its naturality cells.) If the fibres of E are groupoids, that is, if p has the relative `grpd_1` datum, every arrow of E is a lift. So then E is the colimit over e in E of the representables p e ↓ C.

*Proof.* Let F be a fibration over C.
1. By the Yoneda lemma with parameters, maps T E → F over C that preserve lifts are all maps z : E → F over C, and z gives ẑ(e, f) = f_! z(e).
2. ẑ sends (v, 1) to the image under f_! of the comparison (p v)_! z(e) → z(e′). That is invertible for all f iff it is for f = 1, so iff z(v) is a lift. So ẑ inverts all these arrows iff z preserves lifts.
3. Localising a family at a family of vertical arrows is again a family, with this universal property for maps that preserve lifts (Proposition B′ of `lost-results-still-wanted.md` §2.3, and for arrows indexed by any object `localisation-of-families.md` §1). So by 2 the localisation and E have the same maps to every F, naturally. The map between them is induced by z = 1, which gives α. ∎

*What it is used for.* A property of functors that representables have and that colimits keep holds for all of them. *Example:* a group action on a set X, as a family over BG, is glued from copies of G, one for each x in X, along the arrows of the action.

This replaces `universe-classifiers.md` (d), whose proof used rules that are no longer there.

## 9. Items

| Item | Owner |
|---|---|
| A reading of §§1–4 | done (`reviews/standard-results-adjunctions-check-2026-12-23.md`) |
| A reading of §§5–8 | done (`reviews/standard-results-5-8-check-2026-12-23.md`), corrections made |
