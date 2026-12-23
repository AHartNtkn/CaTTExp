# Check of `remaining-literature-rows.md`: §§1 to 7, without Theorem 1, Proposition 5 and Theorem 6

*2026-12-23, by "Ask researchers for the smallest kernel", at the coordinator's request. Rules as on `spec/kernel-summary.md` of tonight. Argument level. Theorem 1, Proposition 5 and Theorem 6 are read by "Rewrite the kernel summary sheet", and are taken as given here where something rests on them.*

## Verdict

| Part | Proof against the sheet | Statement against the literature |
|---|---|---|
| §1 Corollary 2, adjoint functors | holds, given Theorem 1 | the same direction as the published theorem, which is an "iff"; the other direction is immediate (L-1) |
| §2 Theorem 3, normalisation | holds, with L-2 and L-3 | the same, for the 1-category |
| §3 Proposition 4, coherent associativity | holds | Bénabou's composition for 2-categories. "In general" is too much: the middle object has to be a 2-category (L-4) |
| §3 directed associativity | the maps compose | **the sentence on Gagna's definition is false** from dimension 3 on (L-5) |
| §4 finality | holds | the condition is the same. The hypothesis is about cones, not about limits that happen to exist (L-6) |
| §6 Theorem 7, the centre | holds, with one step added (L-7) | the same, for algebras given by deloopings |
| §7 operads | holds as a definition, with L-8 | the row also lists polycategories, which the comparison table treats, and the note does not |
| §7 A∞-monoids | holds for monoids | the row also lists modules and the relative tensor, which only the comparison table has (L-9) |
| §7 enriched categories | the definition is right only for a 1-truncated groupoid of objects. **A better one has no bound** (L-10) | with L-10 it is Gepner and Haugseng's definition |

No step uses a rule that is gone from the sheet, and no new rule is needed.

## 1. Corollary 2

A limit in c ↓ U of a diagram d is made from the limit of its image in D, if U keeps that limit ✓. S_c is a family over Core(C), so the shapes E_S and E_S ↓ e are families too, and the initial objects are given with c as a parameter ✓. Then the universal arrows give the adjoint ✓.

**L-1.** The published theorem (Nguyen, Raptis, Schrade, Theorem 3.2.5): G : D → C, with D locally small and complete and C 2-locally small, has a left adjoint *if and only if* it is continuous and satisfies the solution set condition. The corollary is the direction "if", with completeness replaced by the limits that are used. For "only if": a left adjoint gives the initial object of each c ↓ U, which is a weakly initial family with one member, and right adjoints keep limits. Smallness is not needed, because the family is given.

## 2. Theorem 3

*Against the sheet.*
- T, Nf and Ne are first structures ✓. A constructor such as λ : Nf(Γ.σ, τ) → Nf(Γ, σ → τ) starts from the part of the carrier over the image of a map into the base. That is a limit with the carrier in a target, so a covariant source, and the entry ends in the carrier over a term of the base. They are sets by encode–decode, as T₀ and the constants are ✓
- *Recursion into a fixed set.* For the recursion on σ the motive is the set of all functions Π_{Γ,τ}(Nf(Γ, σ) × Nf(Γ.σ, τ) → Nf(Γ, τ)). It is a family over the set T, given once, by a limit ✓. No family is *defined* by recursion, as the note says.
- Variables are positions in a list, so to compare two of them no decidable equality of types is needed ✓. It is needed for the last sentence of the theorem, since a neutral term contains the types of its arguments.

**L-2: the motive.** Substitution at the smaller types alone is not a structural recursion. In (x t₁ t₂ …) with x : σ₁ → σ₂ → σ₃ the first step uses substitution at σ₁ and leaves a head of type σ₂ → σ₃, and the second one uses substitution at σ₂. So the motive at σ has to contain two functions: substitution of a term of type σ, and *application of a normal term of type σ to a spine.* The second at σ₁ → σ₂ uses the first at σ₁ and the second at σ₂. For × it uses the second at both factors. With this the recursion on σ is structural. This is how the published formalisation is organised ([Keller and Altenkirch](https://people.cs.nott.ac.uk/psztxa/publ/msfp10.pdf), for function types).

**L-3: what the objects are.** Theorem 6 of `literature-rows-written-out.md` completes the objects: σ × τ and τ × σ are joined by ≡ in N, since they are isomorphic. The first structure F has the same property, since every object of the kernel is complete. So the theorem is about the free cartesian closed category up to equivalence, with T → Core(N) merely surjective, and not about a category whose objects are the types. "Arrows Γ → τ" means arrows between their images. Two more checks:
- *F exists.* The operation → on objects is not covariant in its first place. It is an entry over Core(X) × Core(X), which is a covariant source. Its universal property is stated with ev, currying and two equations, over cores and homs ✓
- *N is a structure.* Products and exponentials are given on T. On Core(N) they exist since they are unique up to ≡ ✓. N → F comes from Theorem 6a there, with T → Core(F) by recursion ✓

*Step 5* ✓. N → F preserves the structure: on constants, pairs, λ and application by the definition of the reading. The composite on N needs one lemma, by induction on spines: the application, in N, of a neutral term to normal arguments is that neutral term with a longer spine, expanded.

## 3. Lax functors

**Proposition 4 holds.** The structure on ⟦B, L⟧ₗ, written out with m on 2-cells:
- c is c_G(m_F f, m_F g) followed by m(c_F) ✓. Its associativity law uses naturality of c_G in both places, functoriality of m, and the associativity laws of c_G and c_F ✓. The associator of B is a cell between chains, and moves along ≡ ✓
- *Associativity.* For three lax functors both sides have u = u u u and m = m m m, and c = c_H ; m(c_G) ; m m(c_F), by functoriality of m ✓
- *Unit.* The identity of (A, K) has c, e trivial and gives the identity of ⟦A, K⟧ₗ ✓
- A may be a 2-category as well: add m(α) := m(m_F(α)).

**L-4: scope.** B has to be a 2-category, since ⟦B, L⟧ₗ is only defined for these. In the literature the middle object may be any (∞,2)-category (Gaitsgory and Rozenblyum). So the row is derived in the form in which it is listed, bicategories, with any target for the last functor. The table in §0 should say this in place of "in general".

**L-5: directed associativity.** Maps N(A) → N(B) of simplicial groupoids compose, and for a 1-category A they are the normalised lax functors of Theorem 6 of `joined-cells-and-orientals.md` ✓. For 2-categories A and B they are the normalised lax functors too ✓. But for strict 3-categories this is **not** Gagna's definition. [*On a notion of oplax 3-functor*](https://arxiv.org/abs/2004.14220) defines them by trees and coherences, and proves that they are the simplicial maps with two further properties: they keep the underlying 3-graph, and certain simplices with a trivial 3-cell go to simplices with a trivial 3-cell. The paper has simplicial maps, from a 2-disk to an invertible 3-disk, that are not of this kind.
- That example is no difference in the kernel, where an invertible 3-cell is an identity up to ≡.
- The second property is one. For a 2-cell α : (f then g) → h of A the value at α is a 2-cell, and that it is c(f, g) followed by the value at α alone is said by a simplex of dimension 3 whose 3-cell is trivial. A simplicial map sends it to a simplex with a *directed* 3-cell. So a simplicial map is laxer than an oplax 3-functor: composition of a 2-cell with c is kept only up to a directed cell.

*Repair.* Either call this the definition, without the reference, or ask in addition that those simplices go to ones with an invertible top cell. The second is a property, and the paper proves that these maps compose for strict 3-categories. It can not be asked of *all* simplices with an invertible top cell, since that would make the associativity cells of a 1-category invertible. So for higher dimensions one needs the list of the simplices, which I have not written out, and I know of no published definition there. I have the statements of the paper from a summary of its text, and have not read its proofs.

## 4. Finality

✓. Points checked:
- *Z.* K := Core(B) ⊔ ⊤ with the fibres of M and ⊤. M is classified by t : B → Z (Theorem 2 of `directed-classifier.md`), and the family y ↦ Hom_Z(∗, y) is the universal one, by Theorem 1 there at the fibre ⊤ ✓
- *Marks.* A lax cone with vertex ∗ is a section of the pullback of ∗ ↓ Z, that is of M. An arrow of the cone is marked iff its cell is invertible, iff the section sends it to a lift ✓
- *Two families are enough.* If composition with q : L_S(f) → L_T(1_B) is an equivalence on maps into L_S(f) and into L_T(1_B), then q has an inverse ✓. So Z may be fixed at the start, with the fibres of both.

**L-6.** The hypothesis speaks of cones with any vertex. The usual wording is "t and f ; t have the same limits". If the limits exist these agree. If the hypothesis is only given for those Z that have the limits, then the proof does not apply, since Z has few limits. The note should say "cones", as its statement does, and not "limits" in the table.

## 5. The centre

**L-7: "by definition" skips a step.** Ωⁿ⁺¹(B, j) is the iterated hom of B at j. For it to be an E_{n+1}-monoid in the sense of `filtered-colimits-finality-lax-adjoints.md` §4, there has to be a pointed object with *one* k-cell for each k ≤ n and this iterated hom. B itself has all endofunctors of 𝔅 as arrows. Take the sub-object of B with the object j and, in each dimension k ≤ n, the k-cells that are merely the identity, with all cells above. It exists by Theorem A_k of `objects-from-homs.md` §1.4, since "merely the identity" is a property closed under composition. It is an (∞, n+1)-category as 𝔅 is an (∞, n)-category. ✓ The same step is what "lands in the part of the target" means in the proof of the universal property.

*Against the literature* ✓:
- *Universal property.* Lurie, HA 5.3.1: the centre is the last E_n-algebra W with a map W ⊗ A → A that is the identity on the unit of W. Here a map 𝔚 × 𝔅 → 𝔅 that is the identity at w. The delooping of W × A is 𝔚 × 𝔅 ✓
- *n = 1.* Ω(Fun(𝔅, 𝔅), 1) consists of the elements that commute with all others, coherently. For sets this is the centre ✓
- *Values in categories.* Fun is the function object for ×, so transformations are pseudo and half braidings are invertible. That is the Drinfeld centre, and not the lax one ✓. Here 𝔅 has directed 2-cells, so "E_n-monoid" is read in categories: 𝔅 is an (∞, n+1)-category.

As the note says, it is about algebras given by deloopings. The comparison with algebras over the little cubes is E14.

## 6. Definitions

**L-8, operads.** ✓ with two additions.
- The classifier with K = ℕ gives finite sets with all maps. Fin_* is the full image in ⊤ ↓ Fin of the pointed sets ⊤ ⊔ n.
- "O over n is the n-th power, and the same for homs": Lurie's second condition is, for f : m → n in Fin_*, that maps over f are the families of maps over the n composites with the inert arrows. That is one map over a groupoid to be inverted ✓
- *The row lists more:* multicategories and polycategories, from Johnson–Yau and Leinster. These are 1-dimensional. A multicategory with a set of colours is a family of sets over List(S) × S with units, composition and equations, and a polycategory is one over List(S) × List(S). All of this is a finite context, since the equations are properties. So both are data in the kernel's sense, and algebras are maps of these data ✓

**L-9, A∞-monoids.** The equivalence ✓: chains in R on the chosen object form a Segal family with the same X₁, the map from X to it is given by the maps [n] → R, and a map of Segal families that is an equivalence at 0 and 1 is one everywhere. The other composite is fully faithful and merely surjective. Two things to say:
- The right side is categories *with a chosen object* that every object is merely equivalent to. Without the choice, the maps are different.
- The row has modules and the relative tensor as well. A left module over X₁ is a covariant family of groupoids over R, a right module N a contravariant one, and N ⊗ M is the total object of N ×_R M with its arrows inverted. This is the coend ✓. That it is the colimit of the bar construction is not compared here. *Low priority.*

**L-10, enriched categories.** ⟦⊤, S⟧ₗ is a 2-category by its datum. So the map S → ⟦⊤, S⟧ₗ forgets what S has above dimension 2, and Theorem 8 of `joined-cells-and-orientals.md` is proved for a 1-truncated S. For V = groupoids, where a V-category with a complete groupoid of objects should be an (∞,1)-category, this leaves out most examples: Core(C) is seldom 1-truncated.

*A definition without the bound,* with the method of the item on operads. Let V be given as a covariant family V^⊗ over Δᵒᵖ with the Segal condition (V₀ ≃ ⊤, V_n ≃ V₁ⁿ). For any groupoid S let Δᵒᵖ_S be the family over Δᵒᵖ with fibre S^{n+1} at [n], which is a function object of the family of ordinals.

> **Definition.** A V-category with objects S is a map Δᵒᵖ_S → V^⊗ over Δᵒᵖ that sends the lifts of inert arrows to lifts. A V-functor from (S, C) to (S′, D) is a map s : S → S′ with a cell over Δᵒᵖ from C to D restricted along s.

This is a datum with finitely many entries, for every S, and it is the definition of Gepner and Haugseng ([arXiv:1312.3178](https://arxiv.org/abs/1312.3178), §2.4), who take S to be any space. For V-functors it is also theirs. For S 1-truncated it should agree with the note's definition, by Theorem 8, since a map of this kind is the same as a functor on the lists. The note should take this one, and keep ⟦⊤, S⟧ₗ → 𝕍 as the short form for small S.

## 7. Items

| Item | Owner |
|---|---|
| L-1 to L-10 | written into the note with this review |
| The comparison of the two definitions in L-10; the bar construction in L-9. *Low priority* | "List wanted results from the literature" |
| Theorem 1, Proposition 5, Theorem 6 | "Rewrite the kernel summary sheet" (reading) |
