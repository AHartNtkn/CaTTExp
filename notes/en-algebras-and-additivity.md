# E_n-algebras by nested Segal conditions, additivity, and deloopings

*2026-12-23, ledger S125 item H, rows E14 and E15. Thread "Check the strict inner interchange proof". Argument level, by hand, **read** (`reviews/en-algebras-and-additivity-check-2026-12-23.md`: holds, with E-1 to E-3 written in). No new rule. It uses Theorem C of [`segal-families-by-modules.md`](segal-families-by-modules.md) and Theorem 3 of [`objects-from-their-squares.md`](objects-from-their-squares.md).*

## 0. Outcome

1. E_n-algebras in any (∞,1)-category C with finite products have a finite definition with all coherence: n nested Segal conditions (§1).
2. **Additivity:** E_m-algebras in the category of E_n-algebras in C are the E_{m+n}-algebras in C (§2). For this definition that is currying. The theorem of Dunn and Lurie, for the operads of cubes, is not derived (item 4).
3. **In groupoids, E_n-algebras are the same as pointed (∞,n)-categories with one k-cell for each k < n** (§3). This was the definition by deloopings in `filtered-colimits-finality-lax-adjoints.md` §4. So recognition holds for the E_n-algebras of §1 too: the grouplike ones are the n-fold loop groupoids.
4. *Not derived:* that these are the algebras of the little n-cubes operad (§4).

## 1. The definition

Δ is an object without a list of relations (`directed-classifier.md` §0). An **E_n-algebra in C** is a functor A : (Δᵒᵖ)ⁿ → C such that in each variable, with the others fixed,
- A is ⊤ at [0],
- the Segal map at [p] to the p-fold product of the values at [1] is invertible.

Its underlying object is A([1], …, [1]). These are Inv conditions, so **Alg_n(C)** is a full sub-object of Fun((Δᵒᵖ)ⁿ, C). n is a numeral.

For n = 1 this is a monoid with all coherence: the value at [2] → [1] is the product, and the higher simplices are the associativities. For n = 2 it has two such products, and each is a map of monoids for the other. That is the sense in which the operations are nested.

*Equality of the products.* For n ≥ 2 the two products are joined by a cell, and are commutative up to a cell, by the argument of Eckmann and Hilton: (a ∘ 1) · (1 ∘ b) ≡ (a · 1) ∘ (1 · b).

## 2. Additivity

> **Theorem 1.** Alg_n(C) has finite products, formed at each place, and Alg_m(Alg_n(C)) ≃ Alg_{m+n}(C).

*Proof.* Products commute with products, so the conditions of §1 are closed under finite products in Fun((Δᵒᵖ)ⁿ, C). A functor (Δᵒᵖ)ᵐ → Fun((Δᵒᵖ)ⁿ, C) is a functor (Δᵒᵖ)^{m+n} → C. Being ⊤, and being invertible, are tested at each place, so the conditions correspond. ∎

If E_m ⊗ E_n stands for the structure whose algebras in C are the E_m-algebras in Alg_n(C), as in the theorem in the literature (Lurie, *Higher Algebra*, 5.1.2.2), then E_m ⊗ E_n ≃ E_{m+n} by Theorem 1. All the content of that theorem is then in the comparison with cubes, §4.

## 3. Deloopings

In this section C is groupoids: an E_n-algebra is a family of groupoids over (Δᵒᵖ)ⁿ with the conditions of §1. An **E_n-monoid** is a pointed (∞,n)-category Z with one k-cell for k < n, as in `filtered-colimits-finality-lax-adjoints.md` §4.

**The nerve.** For a pointed object Z let N(Z)_p be the object of the chains [p] → Z with all vertices at the point (`segal-families-by-modules.md` §4). If Z is an E_n-monoid, then N(Z)₁ is its hom at the point, an E_{n−1}-monoid with the identity as its point, and N(Z)_p ≃ N(Z)₁^p. Taking the nerve n times gives an E_n-algebra Nⁿ(Z), whose underlying groupoid is ΩⁿZ.

> **Theorem 2.** Every E_n-algebra in groupoids is Nⁿ(Z) for an E_n-monoid Z, and pointed maps Z → Z′ are the same as maps Nⁿ(Z) → Nⁿ(Z′). The same holds with a groupoid of parameters.

*Proof.* Induction on n. For n = 0 both are groupoids. *(E₀ is taken here without a point. For n = 1 the point of the hom is the unit, which comes from the degeneracy.)* Let the statement hold for n − 1, and let A be an E_n-algebra.
1. *Realise the last n − 1 variables.* For each p, A(p, –) is an E_{n−1}-algebra, so it is N^{n−1}(Z_p), with Z_p ≃ Z₁^p. The Z_p have to be one family over Δ. Let B′ be the (∞,1)-category of the fibres of the family p ↦ Z₁^p over ℕ, with maps that preserve the point. A pointed map carries a cell, so B′ is made from the arrows out of ⊤ in the classifier, as L is in §3 step 2 of `segal-families-by-modules.md`, and not as a sub-object on a class of arrows (E-1 of the reading). Let B″ be the one of the fibres of the family p ↦ A(1, –)^p, as families over Δ^{n−1}, with the maps of such families: the slice over Δ^{n−1}, and then Theorem A of `objects-from-homs.md` for "preserves cartesian arrows". Both are taken in the form that classifies cartesian families, since Theorem C asks for one (E-2). N^{n−1} is a functor B′ → B″. It is fully faithful by the hypothesis and hits every object. So it is an equivalence. A is a functor Δᵒᵖ → B″ in its first variable. Its lift to B′ is the family of the Z_p.
2. *Realise the first variable.* p ↦ Z_p is a Segal family of ω-categories with Z₀ = ⊤. By Theorem C there is an object Z := L with one object, merely, and with the hom Z₁. By Theorem D its nerve is the family of the Z_p. As Z₁ is an E_{n−1}-monoid, Z is an E_n-monoid, and Nⁿ(Z) ≃ A.
3. *Maps.* A map A → A′ is a natural map of functors Δᵒᵖ → B″, where B″ is now made from both families together. By the equivalence of 1 it is a map of the families of the Z_p and Z′_p over Δ. By Theorem 3 of `objects-from-their-squares.md`, with V = V′ = ⊤, it is a pointed map Z → Z′. ∎

*A shorter form* (reading, §2). Step 1 is a case of Theorem F of `segal-families-by-modules.md` §4b (read): Theorems C to E in families over an (∞,1)-category. Its hypothesis, that transports preserve cartesian arrows of the other variable, holds at each stage, because all families here are cartesian over a product of copies of Δ. With it one realises the last variable over Δ^{n−1}, then the next one, n times in all, and maps are carried along.

> **Corollary 3 (recognition, for the definition of §1).** The grouplike E_n-algebras in groupoids are the A = Nⁿ(Y) for the pointed (n−1)-connected groupoids Y. Their underlying groupoid is ΩⁿY.

*Proof.* Theorem 2 and Theorem 10 of `filtered-colimits-finality-lax-adjoints.md`. ∎

## 4. The little cubes

E_n-algebras in the literature are usually the algebras of the operad of little n-cubes. That they are the algebras of §1 is known for topological reasons: for n = 1 the configurations of intervals are ordered sets, and for all n this is the additivity theorem itself. To derive it here one needs the spaces of configurations as groupoids with their composition.

*A form without topology.* The free E_n-monoid on k generators is a first structure: a point with k free n-cells, each with its boundary at the point. The part of its Ωⁿ that uses each generator once is the space of operations with k inputs. So the operad is given by first structures, with no list of coherences. What is open is that this part is the configuration space of k points in ℝⁿ, for instance that for k = 2 it is the sphere S^{n−1}.

*Status:* open, low priority. One use: rotation by π in two directions, step 1 of Proposition H₁ in `iterated-spans-and-morita.md` §5.2 (adjoints in the higher Morita categories), is a case of it. Owner: "Check the strict inner interchange proof", ledger S125.

## 5. To be read

Theorem 2, step 1 (the lift through B′ ≃ B″), then step 3.
