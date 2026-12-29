# Reading: the two interval equations, piece by piece (S162)

*2026-12-29, "Check kernel derivations and decidability". An independent reading of `associativity-from-connection.md` §6, from "The two interval equations: what is left for them, piece by piece" to "The size of what is left", at commit 4c544f30e or later. The checker was not run. Vignette 121 was read for its exact hypothesis.*

## Verdict

- **(★) is the right statement.**
- **The first equation, M / N ≡ const i, follows from (★) as written.**
- **The second equation does not follow as written (I-1).** The last step cancels λ in λ ; D ≡ λ by vignette 121. That vignette needs the two cells over the base to agree, and nothing in the argument controls the cell over the base. Without it, one gets that D = M | N is *invertible*, not that it is 1. Two repairs are below. The first one I checked, and it costs nothing new.
- **Pieces 1, 3 and 4 are right, and together with piece 2 they give φ, and so (★).**
- **Piece 4 is needed, but it splits into an easy half and a known half (I-3).**

## (★) and the first equation

- bg(q) is the 2-cell of q read with constant bottom, by axiom 4 / (arrow). bg is an equivalence of the arrow spaces with fixed ends. Both sides of (★) are arrows const s → const k(1).
- *N.* At the universal data Z := J, k := 1_J (the family of vignette 111), factoring bg(λ) through λ gives N : 1_J → const 1. **For general (Z, k), (★) uses the factor of bg(λ_k) through λ_k, and this is kN.** It follows by (nat) along the morphism (⊤, J, 1_J, ∗) → (⊤, Z, k, ∗) of the data signature (Z₀, Z₁ : ⋆; k : (J, Z₀ ▸ Z₁); e). The source J of the entry k is over Γ, so it is allowed (I-2, a sentence to add).
- *q := M.* M comes from the square with the unit filler (vignette 116), so its 2-cell is the unit on i. bg(M) has the same 2-cell with constant bottom, which is const i. So (★) gives const i ≡ M ; N, which is M / N ≡ const i. ✓

## The second equation (I-1)

The steps up to bg(λ ; D) ≡ bg(λ) hold:
- D ; N ≡ N comes from the grid with rows (M | N) and (N | const 1₁), the first equation and units. The two orders of a grid agree by subdivision, with no filler pasted.
- (★) is used in G, with Z := G, k := i₁ ∘ k and q := λ ; D. Then bg(λ ; D) ≡ (λ ; D) ; N ≡ λ ; N ≡ bg(λ).

Since bg is an equivalence, λ ; D ≡ λ by some cell θ. Vignette 121 cancels λ only if the cell over the base agrees: "If l_t ; w == m == l_t ; w' and w p == k == w' p, **and the two cells m p == l_t p ; k agree**, then w == w'". Here Dp and 1p are identities at the end vertex, whose loops are trivial. So the condition is that p(θ) is the trivial loop of bg(b) in the maps J → V.

θ comes through φ : G → G, which is not a map over V. So its image is p ∘ φ applied to a cell, and nothing controls it. The loops of b in the maps J → V are, through K_V(o, e), automorphisms of 1_J in [J, J]. They contain the invertible 2-cells on i, which are not known to be trivial before (thin). D itself is such an automorphism.

What the argument does give is the trick of vignette 123. D is the factor of λ through itself over *some* cell of the base, and such a factor is invertible: the factor over the inverse cell is an inverse. **So M | N is invertible, with trivial loops at the two sides.** (★) in J with q := M ; D also gives M ; D ≡ M, with no condition over the base. But M is not a lift, so it cannot be cancelled.

**Repairs.**
1. **Use the weak premise of interval test §6.** It needs only that M | N be invertible vertically with its sides fixed, and that M / N be invertible horizontally. Both now hold. Then interval test §1 makes 0↓J a family, and step 3 of Proposition W gives (thin), with Lemma N and W-1 (review Update 23). **Lemma Z does not go through with D merely invertible.** In its step 2 the rows give Mκ / κD / Nκ. D ; N ≡ N gives Dκ / Nκ ≡ Nκ, which is not adjacent to it, and in step 3 the reverse happens. So this repair replaces Lemma Z by the route through 0↓J. That route needs no further piece, but it needs the family 0↓J with all its data.
2. **Control the base.** Either build φ as a map over V whose cell at λ is the unit, or show that the loops of b in the maps J → V are trivial. I do not see how to do either before (thin).

## Pieces 1, 3 and 4, and whether they give φ

- **Piece 1** (V, its maps out, the family over V): holds. V is a first structure with the points 0 and 1 and an arrow b with the parameter J. G is (lift) into ⋆ for it (vignette 111).
- **Piece 3** (c₂ from N on the interval of V): holds. It is the max map I → [I, I] of vignettes 104–106, now as N on the time of b with d as the parameter. Its start is k(α(e, f ; b_d)), which piece 2 turns into the constant k(d), as written.
- **Piece 4** (the value on λ): the reduction holds. λ(d, t) = α(∗, b_d M(t)), and by piece 2 the error arrow is α(∗, b_d (M ; N)(t)), an arrow k → k with the parameter t. **This does not use M ; N ≡ const i**, which would be circular. Lemma N gives constancy for the family E_lift over the free arrow with ends ⊤ and [J, Z] and transport k̂. There M ; N is an arrow of I with the parameter J, so Lemma N applies. Transferring this to G needs E_res := J ×_{[J, V]} [J, G] ≡ E_lift, lifts included, which is W-1 again. That needs E_res to be a family with all its data, because the uniqueness of `structures-over-a-base.md` §7a compares classifying maps.
- **Together:** piece 1 gives the family, pieces 2 and 3 give the arrow c₁ ; c₂ of Π(p, Z) and so φ, and piece 4 gives φ(λ) ≡ q. Then (★) is bg(q) = bg(φ λ) = φ(bg λ) = φ(λ ; kN) = q ; kN. This uses that maps commute with the reading by 4 and that φ is 1 on the end Z. Both hold.

## Is piece 4 needed in full? (I-3)

**Yes, the comparison has to be one of families with all their data.** Lemma N speaks only of the family made by (lift) into ⋆. The family G is uniform in (Z, k), but Lemma N cannot be used on it directly. The morphism from the terminal data would need k constant. The morphism from the universal data (⊤, J, 1_J) only reduces to G₀, the family of vignette 111, where the same question remains.

**But it splits into two parts, one almost free.**
- **(R) [J, G] → [J, V] is a family with all its data.** The lift and the inverse of χ at the parameter W are those of G at J ⊗ W. The parameter W in L and Q is generic ("j speaks about every W", `fibrations-by-lifts.md` §1), so j at W := J ⊗ W′ is an instance, not a new proof. This is resolution §1 in the kernel's terms.
- **(B) The base change along b̂ : I → [J, V] is a family with all its data,** including the inverse of χ. This is the general base change: `fibrations-from-cells.md` Proposition 2 on paper, and `fibration_base_change` in Rocq on the branch `claude/project-thread-nqvw83`, which is not merged, not reviewed, and does not build against current main (S86 (d)).

Nothing special about b̂ makes (B) cheaper. Vignettes 113 and 117–119 are its first half. **So the smallest honest form of piece 4 is (R) plus the general base change of the inverse of χ.** Porting the existing paper or Rocq proof of base change is likely less work than a special case.

If repair 1 of I-1 is taken, Proposition W's step 3 also needs 0↓J as a family with all data, and its comparison with the family of (lift) into ⋆ (W-1). So both routes need families with all their data. (R) and (B) serve both, and base change is the one piece both routes share.

## Items

| | Item | Owner |
|---|---|---|
| I-1 | The cancellation of λ needs the cell over the base. As written, M \| N is only invertible. Repair: the weak premise of interval test §6 with the route through 0↓J, or control of the base cell | "Derive the coherence rule's equations" |
| I-2 | State that the factor of bg(λ_k) through λ_k is kN, by (nat) from the universal data | same |
| I-3 | Piece 4 = (R), an instance of j, plus the general base change of a family with the inverse of χ | same |
