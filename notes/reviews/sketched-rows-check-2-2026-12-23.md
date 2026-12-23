# Check: `sketched-rows-written-out.md`, Theorem 13a and §§10 to 12

*2026-12-23, "Rewrite the kernel summary sheet", at the coordinator's request (PR 3833). By hand, argument level, against the sheet of today.*

**Read here:** Theorem 13a (§6.2, J-1 of [the first reading](sketched-rows-check-2026-12-23.md)); Theorem 18 (A16), Proposition 19 (F14), Proposition 20 (B8), Proposition 21 (B16), §11.3 (B28), Theorems 22 and 23 (B19), Theorem 24 (B18), Proposition 25 (F20). **Not read here:** §§13 to 15, which "Check kernel derivations and decidability" reads.

## Verdict

All statements hold. Two arguments had a gap, S-1 and S-4, and both are closed. In Theorem 18 the meaning of "chosen filler" had to be said.

| Place | Result |
|---|---|
| Theorem 13a, step 1 | right, given that later steps add no cells of low dimension. That is a lemma on pushouts (**S-1**), now Lemma 13b |
| Theorem 18 | **right** for fillers that are maps on the object of squares. That is stronger than a filler for each square, unless all is a groupoid (**S-2**). In the second construction the fillers of r merely exist |
| Theorem 22 | **right**. Step 1 is a short proof. Step 2 needed the maps, not only the objects (**S-3**) |
| Theorem 23 | "Ω is the shift" is **wrong by a sign** (**S-4**). Ω is invertible all the same |
| Theorem 24, the sign in TR2 | **right**. "The other direction" was too short (**S-5**) |
| Propositions 19, 20, 21, 25, and §11.3 | **right** |

## 1. Theorem 13a

- *Cells attached.* I_k is a groupoid, as b and c are points of cores of function objects. The pushout is formed in the fibres, since each term is a covariant family and the maps respect transport. ✓
- **S-1.** "Later steps add no cell of dimension ≤ k" is used twice: to keep fillers, and to see that the boundary of a k-cell of W_k(j) comes from W_{k−1}(j), so that it is among the data. New cells of H × D_k have dimension ≥ k, since a cell (h, d) with d of dimension < k lies in H × ∂D_k. But that a pushout has no others is a statement about composites, for categories without strict laws. **Lemma 13b** proves it, by a factorisation with unique fillers in dimension k. *It is mine and unread.*
- *Step 2.* A map of n-categories with fillers up to dimension n, and injective on parallel n-cells, is invertible, by induction on homs. V(j) has these properties, since cells and boundaries lift from V(j) to W_{n+1}(j), and parallel pairs with the same image lift to W_n(j) and are joined in step n + 1. ✓
- *Step 3.* Hom_K(z, D j) is an n-category, so it does not see the difference between W_{n+1} and V. ✓ The equivalence is one of categories and not of groupoids only, since powers and pullbacks in K represent whole homs. Said now.
- *n = 1* gives products, inserters and equifiers. ✓ The equation c_u ≡ c_{u′} · D(θ)c_t has the right direction for c_u : D(u) c_t ⇒ c_{t′}. ✓

## 2. Theorem 18

- *The signature.* The source is made from T_k, [S_k, X′] and objects over Γ, and the entry ends in X′. ✓ The entries for unique fillers end in X′, or in a limit of X′ and Y, so they are allowed (sheet §6, targets that are limits). ✓
- *Lifting.* E′ := X′ ×_B E has fillers over Y: first in X′, then in E over the result in B. The projection to X′ preserves them. X → E′ is (l, x). So there is a section, and it gives X′ → E under X and over B. ✓ With unique fillers, structures and morphisms are properties, so two lifts give the same section. ✓
- **S-2.** The source of the entry is the whole object of squares, so the filler is a map on it, natural in arrows between squares. For categories, a filler for each square alone is weaker, and l need not lift against maps that have only that. One would want Core of the object of squares as a source, and the grammar of sources has no Core. The theorem is right with the stronger meaning, for r and p alike. The note says this now. For groupoids there is no difference, so F14 is not affected.
- *Second construction.* A square into the colimit factors through some X_n, and the filler in X_{n+1} depends on n. So r merely has fillers. The lift of l against a p with chosen fillers is by recursion over ℕ. ✓ This is Quillen's statement, where also only the existence is claimed.

## 3. §§10.2 to 11.3

- **Proposition 19.** Uses Propositions 5 and 5a of `remaining-literature-rows.md`, both read. ✓ The statement on paths is in Christensen, Opie, Rijke and Scoccola, *Localization in homotopy type theory*, from memory.
- **Proposition 20.** Maps A → C/p are cones over p with A as a parameter. ✓ The first structure needs a groupoid datum of level 2, and "(∞,1)-category" says so.
- **Proposition 21.** *p contravariant:* a map (a₁, x₁, u₁) → R(a, v) is α : a₁ → a with ξ : x₁ → v\*b′ over f α, and ξ is determined by u₁. ✓ π R = 1 ✓. R is a right adjoint, so final for colimits. ✓ *f covariant:* the inclusion A_b → A ↓ b is a right adjoint, so final, and the fibres of f′ are those of f. ✓ These are the two standard cases, for p smooth and f proper in the sense of this row.
- **§11.3.** With f′ ≡ v f u the family is covariant over Cᵒᵖ × C, and ends are limits over this Tw(C), not over its opposite. ✓

## 4. Theorem 22

- *Step 1.* The square with corners ΩA, 0, ΩB, K is a pullback, so A is the fibre of B → ΣK. T(u_f) is invertible, since u_f is a pullback square and T depends on the fibre only. u at 0 → Z is invertible: the connecting map ΩZ → ΩZ is the identity or −1, according to the convention, and this does not matter. So Theorem 6 applies, and Hom(f, 0 → Z) ≃ Hom(ΣK, Z) says that ΣK is the cofibre. ✓ This is a nice proof.
- **S-3.** For a fibre sequence A → B → C one needs that *this* map B → C is the cofibre, not only that the cofibre has the same object. Written in: the comparison c : ΣK → C has fibre 0, and by step 1 a map with fibre 0 is invertible.
- *Steps 3 and 4.* The fibre sequence of mapping groupoids is split, and all three are groups up to homotopy, so the middle one is the product. ✓ The cofibre of (f, −f′) has the maps of the pushout. ✓

*Literature:* *Higher Algebra*, Corollary 1.4.2.27 (3) ⟹ (1), checked. The proof there embeds C in presheaves. The one here does not need that.

## 5. Theorem 23

**S-4.** The limit of the tower has points (X_n) with x_n : X_n ≃ ΩX_{n+1}. Ω acts on it by ΩX_n with structure map Ω(x_n), followed by the exchange of the two loops of ΩΩX_{n+1}, since the outer loop has to be the one of the tower. The inverse of the shift has x_n without the exchange. The exchange is −1. So the two functors agree at each n, but not evidently as functors to the limit.

*Repair.* Ω² differs from the inverse of the double shift by moving one loop of Ω³ past two. That is two exchanges, and each is the inverse of one loop, in any direction (Eckmann and Hilton). So it is the identity, and a natural equivalence into the limit over ℕ is one equivalence for each n with one square each. So Ω² is invertible, and Ω has an inverse on both sides. ✓ *Higher Algebra*, 1.4.2.24, says "by construction" at this place.

*The universal property.* F_n ≃ ΩF_{n+1} ≃ F_{n+1}Ω, and composition with Ω : E → E is invertible. So the pairs (F_{n+1}, the cell) are unique for each F_n. ✓ No sign enters here.

## 6. Theorem 24 and Proposition 25

- *TR2.* The triangle of g : Y → Z is read off from the pasted diagram with one square transposed. The transposition exchanges the two cones of ΣY, which is −1. So (g, h, −Σf) is a triangle. ✓ This is the sign in Verdier's axiom.
- **S-5.** For the converse, compare a given (f, g, h) with the triangle on f. Written in.
- *TR1, TR3, TR4* ✓. TR3 chooses a homotopy, merely, which is enough.
- **Proposition 25.** colim_k ΩᵏX_{n+k} is a spectrum: the terms of E_n from k = 1 on, and those of ΩE_{n+1}, are Ωᵏ⁺¹X_{n+k+1} with the same maps, so no exchange occurs. ✓ The long exact sequence continues to the right by Map_\*(X, E_n) ≃ ΩMap_\*(X, E_{n+1}). ✓ The restriction to finite sums is right.

## 7. Items

| Item | State | Owner |
|---|---|---|
| S-1 to S-5 | written into the note | done |
| A reading of Lemma 13b, and of the repair of Theorem 23, both mine | open, in the note's §16 | "List wanted results from the literature" |
| §§13 to 15 | being read | "Check kernel derivations and decidability" |
