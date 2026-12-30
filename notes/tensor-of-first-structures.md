# The tensor of two first structures is a first structure

*2026-12-30, thread "Learn from paper's Gray product", ledger S191. Argument level, [read](reviews/gray-localisations-and-tensors-reading-2026-12-30.md): it holds. The rules used are those of `spec/kernel-summary.md`. No rule is added.*

## 0. Result

Sheet §11 (tensor) says that the tensor of free objects on **pasting contexts** is free on the tuples of their cells. Notes and proofs use the same sentence for other first structures, for example for M ⊗ M with M the free 2-category on a monad (`sketched-rows-written-out.md` §14.2). There was no statement or proof for that.

> **Theorem 1.** Let Δ and Δ′ be cellular signatures (§1), where the sources of Δ′ are groupoids. Then there is a cellular signature Δ ⊠ Δ′ with one entry a ⊠ b for each entry a of Δ and b of Δ′, of dimension dim a + dim b, and
> ```
> μ(Δ ⊠ Δ′)  ≃  μΔ ⊗ μΔ′
> ```

**What it lets us do.** A map out of μΔ ⊗ μΔ′, and so a map μΔ′ → μΔ\C or μΔ → C/μΔ′, is given by a finite list of cells of C, also when Δ has loops.

*Example.* Let BN be the first object with a point b and an arrow l : b → b. Then BN ⊗ BN has the entries b ⊠ b, a point; b ⊠ l =: p and l ⊠ b =: q, arrows; and l ⊠ l =: t, a 2-cell p ; q → q ; p. This is the directed torus of `higher-inductive.md`. So a lax transformation from an endomorphism to itself, that is an arrow (x, f) → (x, f) with first component g in the object BN\C of endomorphisms, is one 2-cell between f ; g and g ; f. The object BN ⊗ … ⊗ BN with n factors has one k-cell for each set of k factors.

## 1. Cellular signatures

A **cellular signature** is a signature with one carrier X, and a finite list of entries of two kinds, for a source S over Γ and k ≥ 0:
- a k-cell a : u → v between maps S → X, where u and v are parallel terms over the earlier entries (for k = 0, a map S → X);
- a cell a : u ≡ v, with u and v parallel (k−1)-cells, k ≥ 1.

The dimension of a is k in both cases. Let U_i be the first structure on the first i entries. The next entry is a pushout, by (lift) and (unit):
```
S ⊗ ⟦∂Dᵏ⟧  →  S ⊗ ⟦Dᵏ⟧                  S ⊗ ⟦∂Dᵏ⟧  →  S ⊗ ⟦Dᵏ⁻¹⟧
    ↓             ↓                            ↓             ↓
   U_i    →    U_{i+1}                        U_i    →    U_{i+1}
```
Here ⟦∂Dᵏ⟧ is the free object on two parallel (k−1)-cells, and D⁰ has the boundary ∅. The first square is for a cell of type →, and the second for one of type ≡.

## 2. The proof for cells of type →

**Step 1: pushouts.** U ⊗ – and – ⊗ V preserve pushouts of first structures. A map U ⊗ V → C is a map V → U\C, and a map U → C/V, and a map out of a pushout is a pair of maps with a cell of type ≡.

**Step 2: two disks.** Let P be the pushout of ⟦∂Dᵏ⟧ ⊗ ⟦Dʲ⟧ and ⟦Dᵏ⟧ ⊗ ⟦∂Dʲ⟧ over ⟦∂Dᵏ⟧ ⊗ ⟦∂Dʲ⟧. Then P → ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ is a pushout of ⟦∂Dᵏ⁺ʲ⟧ → ⟦Dᵏ⁺ʲ⟧, along the source and the target of the total cell.

*Proof.* By (tensor), ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ ≃ ⟦Ξ⟧, where Ξ has one entry for each pair of cells. The last entry is the pair of the two top cells, and its type is the source and the target of the total cell. So ⟦Ξ⟧ is ⟦Ξ₀⟧ with this one cell attached, where Ξ₀ is Ξ without its last entry. It remains to see that P ≃ ⟦Ξ₀⟧. Now ⟦∂Dᵏ⟧ is glued from two disks Dᵏ⁻¹ along ⟦∂Dᵏ⁻¹⟧. By Step 1, induction on k + j and (tensor), each of the three parts of P is the first structure on the pairs that it contains, and the maps between them send entries to entries. So their pushout is the first structure on the union of the three lists, which is Ξ₀. ∎

**Step 3: two entries.** Let a be an entry of Δ with source S and dimension k, attached to U_i, and b an entry of Δ′ with source T, a groupoid, and dimension j, attached to V_n. By Step 1,
```
(U_{i+1} ⊗ V_n)  ⊔_{U_i ⊗ V_n}  (U_i ⊗ V_{n+1})   →   U_{i+1} ⊗ V_{n+1}
```
is a pushout of the same map for the two inclusions S ⊗ ⟦∂Dᵏ⟧ → S ⊗ ⟦Dᵏ⟧ and T ⊗ ⟦∂Dʲ⟧ → T ⊗ ⟦Dʲ⟧. Since T is a groupoid, ⟦Dᵏ⟧ ⊗ T ≃ ⟦Dᵏ⟧ × T ≃ T ⊗ ⟦Dᵏ⟧, naturally in the disk and its boundary (sheet §11; `groupoid-on-the-right.md`). So that map is (S ⊗ T) ⊗ (P → ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧). By Step 2 and Step 1 it is a pushout of S ⊗ T ⊗ (⟦∂Dᵏ⁺ʲ⟧ → ⟦Dᵏ⁺ʲ⟧). So U_{i+1} ⊗ V_{n+1} is the union of the earlier parts with one more entry, of dimension k + j and source S ⊗ T.

**Step 4: all entries.** Go through the pairs (a, b) in an order in which (a, b) comes after every pair (a′, b′) with a′ and b′ not later than a and b. At the start, ∅ ⊗ V ≃ ∅ ≃ U ⊗ ∅ by Step 1. Each step adds the entry a ⊠ b. Its type is the source and the target of the total cell of Dᵏ ⊗ Dʲ, evaluated at a and b by the universal multimap, and read in the part already built. ∎

*How to write the type of a ⊠ b.* Take the operation case of the coherence rule over the tree with the two vertices a and b under m : (X, Y ▸ Z). Its source and target are pastings of terms m(a′, b) and m(a, b′), with a′ and b′ in the boundaries. If a′ is a composite of earlier entries, m(a′, b) is a composite of the corresponding entries, by coherences. *Example:* if a : l ; l → l is a 2-cell and b an arrow, then (l ; l) ⊠ b is the pasting of two squares l ⊠ b. So a ⊠ b is a 3-cell between this pasting, followed by a, and a followed by one square. This is one of the compatibilities of a distributive law.

## 3. Cells of type ≡

If a has type ≡ and b has either type, or the other way round, a ⊠ b is an entry of type ≡ and dimension k + j. If j = 0 it is a at the points b.

*Proof.* Steps 1, 3 and 4 are the same. In Step 2 let ⟦Dᵏ⟧ → ⟦Dᵏ⁻¹⟧ be the collapse of the top cell, and let j ≥ 1. A map ⟦Dᵏ⁻¹⟧ ⊗ ⟦Dʲ⟧ → C is an invertible k-cell of C/⟦Dʲ⟧. The restriction to P is its image in C/⟦∂Dʲ⟧, which is invertible too. So the claim is that a k-cell of C/⟦Dʲ⟧ whose image in C/⟦∂Dʲ⟧ is invertible is itself invertible if and only if its last component, a (k + j)-cell of C, is. This is (higher) of sheet §11 for the limit C/⟦Dʲ⟧ over C/⟦∂Dʲ⟧: cells of type ≡ lift to cells of type ≡. (That rule starts from a list of cells of type ≡ and gives one cell. The given k-cell of C/⟦Dʲ⟧ has the same components, so it is that cell, by the uniqueness (unit→) of arrows into a limit, with ⟦Dᵏ⁻¹⟧ as a further input if k ≥ 2.) If b also has type ≡, then ⟦Dʲ⟧ is replaced by ⟦Dʲ⁻¹⟧. A cell of C/⟦Dʲ⁻¹⟧ is one of C/⟦Dʲ⟧ whose components at the top cell are invertible, and the same argument applies. ∎

**Corollary 2.** The tensor of more than two cellular first structures is free on the tuples, by induction, if all sources in every factor but the first are groupoids. If a source T in the second factor is not a groupoid, the proof stops at Step 3: the shape of a would have to pass T.

**Corollary 3 (truncated structures).** Let τ_n be the reflection onto objects whose cells above dimension n are trivial. Then maps τ_nμΔ ⊗ τ_nμΔ′ → C into an n-truncated C are the structures of Δ ⊠ Δ′ in C. *Proof.* C/V and U\C are n-truncated when C is. ∎ For the free 2-category M on a monad, Δ has the entries of a monad (a point, t, μ, η, and three cells of type ≡ in dimension 3). In a 2-category C, the pairs of dimension 3 are equations and the others above dimension 2 say nothing. This gives the list in `sketched-rows-written-out.md` §14.2: two monads, one cell ℓ, and four equations.

## 4. What the checker checks

`checker/vignettes/228-directed-torus.ktt` has, for BN and the directed torus T2:
- the map T2 → BN ⊗ BN with p from the second factor, q from the first, and t the total cell of l and l. The checker refuses the reversed total cell, and it refuses the map with p and q exchanged. So the direction p ; q → q ; p is the one of the kernel's ⊗;
- for any object A with a point b, arrows p, q and a 2-cell p ; q → q ; p, the multimap (I, I ▸ A) that it gives, by (arrow) at j = 0 and j = 1. The reversed 2-cell is refused. At T2 this is the square from which the map BN ⊗ BN → T2 is built.

The map BN ⊗ BN → T2 itself, and that the two are inverse, are Theorem 1 and are not checked by machine.

## 5. Judged by project instruction 14

It is a theorem and not a rule, so nothing is added to the kernel. It widens the derived (tensor) of sheet §11 from pasting contexts to every cellular signature. The strength is in (tensor) for two disks, which comes from (arrow).

*Literature.* For strict ω-categories, the tensor of two polygraphs is a polygraph on the pairs of generators (Ara–Lucas, arXiv:1909.13564; Hadzihasanovic, *The algebra of entanglement and the geometry of composition*). For (∞,ω)-categories, arXiv:2612.47110, Theorem 4.3.40, states the case of cells of type →. That paper was written by AI and not checked by a person, so it is not a source here. The proof above does not use it.
