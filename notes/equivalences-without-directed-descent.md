# Equivalences tested on objects and homs, and what then needs directed descent

*2026-12-23, ledger S115, S109. "Verify the repaired inner interchange proof", at the coordinator's request. By hand, argument level. §1 is a reading of `smallest-type-theory-comparison.md` §3.1. **§§2–4 are read** (`reviews/equivalences-without-directed-descent-check-2026-12-23.md`); its corrections are written in. I = ⟦D¹⟧, D → ℕ is the family of all disks of (cells). D≡ and D→ are descent at ≡ and at →, for cocartesian fibrations, and D⁻ is the cartesian form.*

## 0. Outcome

1. **The new proof holds,** with one input to add: the rule for products (prod), or something in its place (§1). So full faithfulness can be tested on objects without D→, D⁻ or the lax square.
2. **The stronger Theorem 1 follows too** (§2): a map of fibrations is an equivalence if it is one over the core of the base. That was the main use of D→ and D⁻ in the list of wanted results.
3. **(universal) at T = ≡ is not an assumption of its own,** for either variance. It follows from last structures with a source N ×_P X, which the sheet has (§3).
4. **Six rows no longer need D→** (§4), **and none needs D⁻,** which follows from the covariant rules.

## 1. Reading of `smallest-type-theory-comparison.md` §3.1

*Another reading was merged while this was written, `reviews/full-faithfulness-on-objects-check-2026-12-23.md`. It has the same verdict and the same argument for step 2. It also says that Theorem 1 still needs descent at →. §2 below shows that it does not.*

> **Proposition.** f : P → B with [I, P] → P² ×_{B²} [I, B] an equivalence over Core(P)², and s : Core(B) → P with f s ≡ ι. Then f is an equivalence.

*Step 1* ✓. An arrow u of P over a groupoid with f u invertible has an inverse: lift the inverse, and the composites are joined to identities because homs agree. By (eqv) the cells x ≡ y are the invertible arrows, so Core(f) is monic, and it has a section.

*Step 2,* the point to check: **holds, but it uses (prod).** Let W be a groupoid over ℕ and D_W := D ×_ℕ W. The claim is that D pulled back along the successor, and then to W, is D_W ⊗ I with its ends collapsed onto W.
- *Over ℕ.* D is the first structure with a : ⊤ → D over 0, s, t : ℕ → D over the successor, and c between p ; s and p ; t. Since ℕ ≃ ⊤ ⊔ ℕ and coproducts are stable, D over the successor is the pushout of ℕ ⊔ ℕ ← D ⊔ D → D ⊗ I. This is D≡ over groupoids.
- *Pulled back to W.* – ×_ℕ W preserves the pushout, since W → ℕ is a map to a groupoid, so a fibration, and X ×_ℕ W is a source of last structures. What is left is

      (D ×_ℕ W) ⊗ I  ≃  (D ⊗ I) ×_ℕ W.

  It is **not** formal. For W over a point it says (D × W) ⊗ I ≃ (D ⊗ I) × W. By `groupoid-on-the-left.md` and (C1′), K × Y ≃ K ⊗ Y for a groupoid K and every Y, so both sides are W ⊗ D ⊗ I. For W over ℕ, restrict W × D → ℕ × ℕ to the diagonal. ℕ has decidable equality, so ℕ × ℕ is the diagonal and the rest, W × D splits accordingly, and – ⊗ I preserves coproducts.
- *Without (C1′)* the same comparison follows from Theorem 1 of `product-comparison.md` and (C2), but these use D→. So the input is (prod), which stays in the kernel for functions on pairs.

*Steps 3 and 4* ✓. The parameter D_W in step 3 is not a groupoid, but the hypothesis is an equivalence of objects over Core(P)², so it holds at every parameter. The ends are maps out of W, so they factor through the cores.

*The corollary (f fully faithful without the section)* ✓. (FULL-uni) comes from (gen), so from (cells), (img) and D≡.

**Inputs:** (cells), (eqv), D≡ over groupoids, (prod), and (img) for the corollary.

## 2. Theorem 1 without directed descent

> **Theorem 1** (of `wanted-rows-derivations.md` §2). Let M, N be fibrations over P of the same variance, P any object, and m : M → N a map of fibrations. If m is an equivalence over Core(P), it is one.

*New proof.* Apply §1 to m.
1. *Objects.* A map from a groupoid to M lies over Core(P). So Core(m) is an equivalence, and its inverse gives s : Core(N) → M.
2. *Homs.* Let x, y be in Core(M), over p, p′. By Inv(P) of the fibration M (`fibrations-by-lifts.md`), an arrow x → y over u : p → p′ is an arrow u_! x → y over the identity of p′. So

       Hom_M(x, y)  ≃  the family over u in Hom_P(p, p′) of the arrows u_! x → y in M over p′.

   Here u is a generic point of Hom_P(p, p′), with any parameter. But p′ is in Core(P), so the arrows on the right live in M over Core(P). The same holds for N.
3. m commutes with this, since m(u_! x) ≅ u_!(m x). Over Core(P) it is an equivalence, so it is one on the arrows u_! x → y. So it is an equivalence on homs over Core(M)². By §1, m is an equivalence. ∎

*What it no longer uses:* the universal object with inverse data for m, the source W ×_P N, (DESC-maps) at →. The cartesian case is the same with u^* y, and needs no D⁻. It uses that arrows of a limit are read entry by entry, which is lift→ where cells are entries.

So Corollary 2, Theorem 3 (n-categories by their homs) and the theorem on adjoints in `wanted-rows-derivations.md` have proofs from (cells), (img), (eqv), D≡, (prod) and lift→. In the theorem on adjoints, step 3 cites Theorem 1 of `product-comparison.md` for P(W, I) ≃ W × I. That is an instance of (C1′), so there too D→ is not needed.

## 3. (universal) at ≡ follows from last structures

> **Proposition.** Let S be a pseudo pushout B ⊔_A C, or any first structure whose entries have targets S and sources over the context. For a fibration E → S of either variance, E is the pushout of its restrictions: L_≡(t) → E is invertible.

*Proof.* Let Z be any object and Π := ∀( k : W → S,  e : W ×_S E → Z ). This is a last structure of the sheet: its second source is N ×_P X with N := E and P := S. A map E → Z is a map S → Π over S. By the universal property of S it is a pair of maps B → Π and C → Π over S with a cell of type ≡ on A. So it is a pair of maps E_B → Z and E_C → Z with a cell of type ≡ on E_A. This is natural in Z, at every parameter. ∎

- *This is not a proof from nothing.* The sheet's condition that N → P is a fibration makes – ×_P N preserve colimits, and that is universality. So the assumption is made there. Stating (universal) at ≡ as well assumes it twice.
- *At T = → too, (universal) follows,* with (A ⊗ I) ×_A E₀ for the cylinder. An earlier text said that the proposition gives nothing there, since a map A ⊗ I → Π over S is by definition a map out of E. But Π → S is a fibration of the other variance, and its lifts turn such a map into a pair of maps with a vertical arrow (`descent-is-effectivity.md` §2, unread).
- *The wider form* of the proposition, for an entry of type →, keeps the restriction to the cylinder whole.
- *(effective) at ≡ is not touched.* It says that families can be made, and this proposition speaks of a given one.
- *Which of the two should stay* is a question for the design. The source N ×_P X is also used for the classifier (Cl), for algebras of a monad and M-sets, and for the marked cocones of `pointwise-kan-extension.md`. So I would keep it and drop the case ≡ of (universal).

> **Corollary.** Kan extensions of families, and colimits of families computed in the fibres, need no descent. Localisation at a family of arrows indexed by V needs none if V is a groupoid, by (prod). In general it uses (C2)⁻, so D→.

*Proof.* `yoneda-kan-and-quotients.md` §3 (in the form of 2026-12-23) and `lost-results-still-wanted.md` §2.2 use only (U1)⁻, which is the Proposition, and that a property that holds on the pieces of a colimit holds on it. For the last, the points where a cell is invertible form a monic object over it, and the pieces factor through it, so it has a section. ∎

## 4. The rows

"Before" is the entry of `wanted-results.md`. C1′ stands for (prod).

| Row | Before | Now | Why |
|---|---|---|---|
| An adjoint from universal arrows | D≡, D→, D⁻ | **D≡**, C1′ | §2 |
| Lists and trees, coproducts, n ≥ 1 | D≡, D→, D⁻ | **D≡**, C1′ | the homs of A ⊔ B are D≡, and the n-category test is §2 |
| An object is an n-category if its homs are | D≡, D→, D⁻ | **D≡**, C1′ | §2 |
| Limits and colimits in C; pointwise Kan extension, homs of B groupoids | D≡, D→, D⁻ | **D≡**, C1′ | adjoints; its §4 proof uses Theorem 1 and Corollary 2 only |
| Left Kan extension of families | D≡, D→, D⁻ | **none** | §3 |
| Colimits of families in the fibres | D≡, D→, D⁻ | **none** | §3 |
| Localisations of families in the fibres | D≡, D→, D⁻ | C1′ over a groupoid, else **D→** | §3 |
| Pasting diagrams; free categories | D≡, D→, D⁻ | D≡, **D→** | the homs of a suspension are D→ |
| The category of the fibres of a family | D≡, D→, D⁻ | D≡, **D→** | gluing along arrows. D⁻ came from Corollary 2 and from the product comparison |
| BM | D≡, D→, D⁻ | D≡, **D→** | through the classifier |
| The opposite category | D≡, D→, D⁻ | D≡, **D→**, C1′ | the same. Maps C × I → B are read as maps of fibrations. This holds for every row that goes through Fun(C, B) |
| Families over a truncation | D≡, D→, D⁻ | D≡, **D→** | the same |
| Monads and algebras | D≡, D→, D⁻ | D≡, **D→**, C1′, since D⁻ follows | an algebra is a contravariant family over D. The definition of a monad, and monads from adjunctions, need D≡ only |
| The total object as a lax colimit | D≡, D→, D⁻ | D≡, **D→**, C1′ | (C2)⁺, from D→ (`universal-from-descent.md` §5) |
| Families over a colimit; paths in a graph, homs of glued objects; localisations | D≡, D→ | unchanged | gluing along an arrow is the content |

*Outside the table.* Theorem A of `pointwise-kan-extension.md`, for every B, uses D⁻ at → in its step 1. When the homs of C are groupoids the proof for the row above covers it, with §2.

**Counts.** D→: 10 rows, it was 16, and one more for localisation at a general family. D⁻: none, it was 13.

*What this means for the design.*
- D→ is still needed, for homs of glued objects and for the classifier with everything after it.
- **D⁻ can go.** It follows from the covariant rules, for every base and map: `second-variance-from-the-first.md` (read) and, without a classifier, `descent-is-effectivity.md` §5 (unread).
- In the idea (fibres) of `smallest-type-theory-comparison.md` §3.2, the first obstacle was full faithfulness by directed descent. That part is gone.

## 5. Items

| Item | Owner |
|---|---|
| A reading of §§2–4 | done |
| Can D⁻ go? | yes, `descent-is-effectivity.md` |
| (universal) at ≡ on the sheet, given §3 | "Make the kernel uniform in CaTT style" |
