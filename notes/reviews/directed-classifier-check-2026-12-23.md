# Check of `directed-classifier.md`

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. By hand, argument level. It reads §§0–3, with the five points of §4 in order. Ledger E28.*

## 0. Verdict

**The construction is correct, with one repair (R1) and two precisions (P1, P2).** Theorems 1 and 2 follow from it. It is not a universe: B is built from the given F → K and classifies only fibrations whose fibres are merely among the F_k (§6).

- **R1.** The law for g must make g's *own* 2-cells invertible at the lifts. It must not add a second cell of type ≡ beside them. Read as a separate entry g_{u·t} ≡ i(u) ∘ g_t, it stands parallel to the cell that g already has at u. The two are then not identified, the homs of X_{n+1} get an extra cell, and step 2 of §1 no longer describes the fibrations over X_{n+1}. This is the same defect as P3 for Img. The repair is to state the law as Inv of g's component at the lifts, as two one-sided inverses.
- **P1** (§4, point 1). Fun(F_k, E) → X is a fibration, by currying. No separate pseudo-naturality check is needed.
- **P2** (§4, point 2). The entry g must be a cell of **type →** between the maps j ∘ pr, i ∘ pr : T_n → X_{n+1}. That is a lax cell, out of T_n ⊗ ⟦D¹⟧. As a map into the cartesian arrow object, a vertical cell θ : t ⇒ t′ of T_n would go to a square with identity sides and an invertible filler. So g_t ≅ g_t′, and Hom_B(j k, j k′) would be Fun(F_k, F_k′) with every transformation inverted. The note's sentence "a vertical cell gives a 2-cell g_t ⇒ g_t′" is the lax reading. It should be said in the signature.

## 1. Point 1: Fun(F_k, E) → X is a fibration when E → X is

Take Fib as an algebra for the lax comma, α : p ↓ X → E with α η ≅ 1 and Inv(α·ρ) (`cocart-as-comma-algebras.md`, as repaired).

- Put Fun_X(F_k, E) := the pullback of Fun(F_k, E) → Fun(F_k, X) along the constant map X → Fun(F_k, X), and let p′ be its projection.
- There is a map F_k × (p′ ↓ X) → p ↓ X, sending (a, (φ, u)) to (φ(a), u). It is a map because its source is a **cartesian** product. A mixed cell (f : a → a′, an arrow (θ, w) of p′ ↓ X) is a square in which θ's naturality square at f is invertible, since θ is an arrow of the function object for ×. So it lands among the cells of p ↓ X.
- Compose with α and curry. This gives α′ : p′ ↓ X → Fun_X(F_k, E). The laws α′η′ ≅ 1 and Inv(α′·ρ′) hold pointwise in F_k, because they hold for α.

So the note's worry, that the lifts of a constant arrow along F_k be pseudo-natural, is met by construction. The product with F_k is cartesian. **Holds.** The same currying gives T_n's transport in the signature, so the "transport data on T_n" entries are determined, not free.

## 2. Point 2: fibrations over the lax pushout with inverted 2-cells

With P2 and R1, X_{n+1} is the colimit of the following.
- The lax pushout K ← T_n ⊗ ⟦D¹⟧ → X_n, which is the gluing of (DESC) at type → (`descent-and-what-it-gives.md` §1, with T_n on the left of ⊗).
- Then the pseudo pushout along L ⊗ ∂-inclusion of 2-cells into L ⊗ ⟦D²⟧_≡. Here L → T_n^{→} is the object of lifts (t, u, t → u·t), and its 2-cells are g's components there.

**Fibrations over X_{n+1}** are then the following.
1. *Over the lax pushout.* These are (P over K, Q over X_n, m : T_n ×_K P → Q over X_n), with m an **arbitrary** map. This is (DESC-lax) by Loubaton Thm 4.1.4.2 (lax transformations are the maps that need not preserve lifts). The direction of the comparison is u_!(m(t, e)) → m(u·t, e). It matches the 2-cell i(u) ∘ g_t ⇒ g_{u·t} exactly when T_n stands on the left of ⊗, the orientation checked in `reviews/descent-from-algebras-second-reading-2026-12-23.md` §3.2.
2. *Inverting the 2-cells.* This is (DESC-po) with parameters L (the rule holds "with a context of parameters"). Over L ⊗ ⟦D²⟧_≡ a fibration with given boundary is one whose transport along the 2-cell is invertible, as in H5 of the homs check, now with parameters. So m must preserve the transport of T_n and Q at lifts, as the note says.

At citation level this is the universal property of localisation, Fun(S[W⁻¹], Cat_ω) ⊂ Fun(S, Cat_ω), together with straightening. **Holds.** The vertical 2-cells g_t ⇒ g_t′ (P2) are not inverted. Over them m acts on the cells of T_n, which is what makes step 4 (m(t, h) = t ∘ h, with whiskering on cells) and the Claim hold at every level.

*Step 5* holds. An equivalence of descent data is an equivalence on the pieces, and compatibility with m is a property, by (DESC) at level 1.

## 3. Point 3: the signature

- Sorts over sorts (X over ℕ, E over X, T over K × X) are fine, and the stages are entries over ℕ with i over suc.
- The targets are as follows. Transport data are limits of sorts (by P1 they are even determined). j and i are maps. g is a cell of type → (P2). The law is Inv entries (R1). ε, ρ, i_E, i_T, t, τ, σ, χ are maps or cells of type ≡ into limits of sorts. [⟦D¹⟧, –] is a right adjoint, so every target preserves limits, and the first structure exists by INIT.
- **R1 in detail.** If the law is a separate entry ℓ_u : g_{u·t} ≡ i(u) ∘ g_t, then X_{n+1} has, at each lift, the lax component c_u and ℓ_u, with nothing relating them. Hom_{X_{n+1}}(j k, i x′) then contains a 2-cell c_u ; ℓ_u that is not an identity. Fibrations over X_{n+1} must give it a transport, so they carry one more natural transformation than (P, Q, m) does, and step 2 fails. The same pattern was found for Img's single two-sided inverse (P3). The repair: the law is Inv(c|_L), two one-sided inverses of g's component at the lifts.

## 4. Point 4: §3, an equivalence that preserves transport

Cl's entries are maps W ×_I E → W ×_B El and back over W, preserving transport, with the two composites ≡ 1. As in P3 and R1, they should be **two one-sided inverses**, so that "is an equivalence" is a property of the forward map. With that, the entry is of shape (F⁺), and the projection c : Cl → I is monic as claimed.
- *Step 1:* the space of arrows over v is Hom_B(y, y′) ≃ Fun(El_y, El_y′), fibred over the transport of v, so it is contractible.
- *Step 2:* a fully faithful functor is monic. Its core map is fully faithful on groupoids, so it is a monomorphism of spaces. A mono with inhabited fibres over Core(I) has a section there.
- *Step 3:* (E′) applies.

**Holds.**

## 5. Point 5: no version with lax transformations

Correct, with one precision of statement. An object B whose 2-cells act on El by lax transformations would compose them with a functor Hom × Hom → Hom out of the cartesian product. Composition of lax transformations is a functor only out of the Gray tensor. For lax α and β, the two whiskered composites are joined by the non-invertible modification of β's lax naturality at α. So there is no object of the kernel whose composition of 2-cells **is** the composition of lax transformations. That is the statement, and it is a fact about (∞,ω)-categories (ωCat with lax transformations is Gray-enriched, not cartesian-enriched), not a missing rule.

## 6. Universes

**Clear.** K and F → K are given data. Every stage is a first structure of a signature built from them, and B is a sequential colimit and a localisation of those stages.
- Theorem 2 is a scheme in I. It classifies only the fibrations whose fibres are *merely among the F_k*, which is the image of a given map, through Cl and (img). No quantifier over all objects or all fibrations appears.
- B cannot be in its own family: F is fixed before B is formed, so no F_k can refer to B. Iterating gives nothing new, since the family El over Core(B) has B_El ≃ B.
- The "diagrams of small things" corollary is relative to a given small family of sets. That is the form presheaf arguments need, and it is not a universe of sets.

## 7. Should it exist? (standard 14)

It is a derivation, not a rule: no new kernel rule is added. It gives results wanted, namely FinSet, Δ without listed relations, the classifier behind presheaves on a small base, and BAut as its groupoid case.

## 8. For the author

| Item | What |
|---|---|
| R1 | state the law for g as Inv of g's components at the lifts (two one-sided inverses), not as a separate ≡ |
| P2 | state g as a cell of type → between maps T_n → X_{n+1}, with T_n on the left of ⊗ |
| P1 | §4 row 1 can cite the currying argument of §1 above |
| Cl | the equivalence entries as two one-sided inverses |
