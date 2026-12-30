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

## Update 1: the two repairs of the second reading (2026-12-29, evening)

*A reading of "A gap in the second equation, and the repair" in §6 (the direct repair, I-2, I-3 and "(B) may not be needed"), at origin/main of 18:33 UTC. By hand, as before.*

**Verdict.** The direct repair fails at the shared edge in step 4 (J-1). "(B) may not be needed" holds (J-2), with the conditions below. I withdraw the part of I-3 that said the comparison is needed in both directions.

### The direct repair (J-1)

*Notation.* By (arrow), an arrow q : const s → 1_J of maps J → J is a triple: a side q(0) : s → 0, a side q(1) : s → 1, and a cell θ_q : q(0) ; i → q(1). An equation q ≡ q′ is a pair of ≡ at the sides, α₀ and α₁, with a compatibility of θ_q and θ_q′. An arrow X : 1_J → 1_J has two loops as its sides, and its cell θ_X : X(0) ; i → i ; X(1). Since the loops at 0 and 1 are trivial (vignette 116), X is in effect the automorphism δ_X := θ_X of i in K = Hom_J(0, 1). Then D ≡ 1 says δ_D ≡ 1, and this is the content of the second equation.

- **Steps 1 and 3 hold.** In step 1 the edges of the grid agree: 1₀, i, 1₁ in the columns, and i and 1₁ between the rows. Its two ≡ can be glued along the shared edge i ; 1₁, because M / N ≡ const i has a free side at 0 in K. So its side at 1 can be taken to be the unit. Step 3 is the reading's own argument, and it gives an inverse E of D *in the fibre J*: the factors through λ are arrows of the end fibre.
- **Step 2 is true, but it says nothing about D.** bg can be cancelled. But M / D ≡ M holds for *every* D : 1_J → 1_J with trivial loops and invertible θ_D, without (★). Take α₀ the unit at the loop at 0. The compatibility then *forces* α₁ to be θ_M · (α₀ ; i) · θ_{M/D}⁻¹. θ_{M/D} is θ_M pasted with δ_D, so α₁ is δ_D⁻¹ up to units. Whatever proof is given, **the side of M / D ≡ M at 1 is δ_D⁻¹ and not the unit.** The same holds for D / N ≡ N at its side 0. That is harmless in step 1, where that side is free in K.
- **Step 4 does not compose.** The grid's own edges agree. But replacing the left column by M needs the ≡ of the left column, M / D ≡ M, and the ≡ of the right column, N / 1₁ ≡ N, to agree on the shared edge i ; D(1). The right column's ≡ has the unit there, forced in the same way, since N's side at 0 is i and its θ is a unit. The left column's ≡ has δ_D⁻¹ there. So the two can be glued only if δ_D ≡ 1, which is the claim.
- **A count confirms it.** Literally, D / D = (M / D) | (N / 1₁) by interchange, and its cell is δ_D². Steps 1 and 2 hold for any invertible D, so step 4 would prove δ² ≡ δ, and hence δ ≡ 1, for any invertible D = M | N with M / N ≡ const i. That premise is exactly the weak premise of interval test §6, where the route through 0↓J was needed.

**So I-1 stays open.** What is still available is repair 1 of I-1: the weak premise of interval test §6 with the route through 0↓J and Proposition W step 3. Or control of the base cell p(θ), which is again an automorphism. A proof of δ_D ≡ 1 has to use something that sees the cell of D, such as the cell over the base in vignette 121 or the family 0↓J. Equations between arrows whose sides at 1 lie in K absorb it.

### "(B) may not be needed" (J-2)

**Holds.** Let Φ : E₁ → [J, G] be the map over b̂ : I → [J, V] given by (lift) for E₁'s signature. Here E₁ is the family over the free arrow with ends ⊤ and [J, Z] and the transport k̂. Φ has a component that preserves the lift structure at every arrow of the base. In K₀ this also follows from Proposition W step 5. So Φ(α_{E₁}(x, r)) ≡ α_{[J,G]}(Φx, b̂ r). In particular Φ(λ₁) is the chosen lift of [J, G] over b̂, which is λ transposed, by (R). Lemma N in E₁ says that λ₁ restricted along r is the chosen lift over r up to an invertible arrow. Applying Φ, which preserves restriction, ≡ and invertibility, gives the same statement for λ in [J, G] over b̂ r. Transposing it to G with the parameter J is (residual). This is what piece 4 uses for r := M and r := M ; N. **Only this direction is needed, so the comparison E_res ≡ E₁ of my I-3 is not.**

What has to be supplied for (lift) to give Φ:
1. [J, G] is a family over [J, V] with all its data, including χ⁻¹. This is (R).
2. b̂(0) ≡ const 0 and b̂(1) ≡ const 1, which hold by construction.
3. **The fibres of [J, G] at const 0 and at const 1 are ⊤ and [J, Z].** These are equivalences over the two points: the fibre of [J, G] over const v is [J, G_v], by (residual), since [J, –] preserves the pullback. Then [J, ⊤] ≡ ⊤ by (prod) without factors.
4. **Under these, the transport of [J, G] along b̂ from the point at const 0 is k̂.** It is the end of the chosen lift, which by (R) is G's lift at the parameter d, whose end is k(d).

1 is the work on (R) under way. 3 and 4 are short, but they should be written, since (lift) takes the ends and the transport as data that have to match.

| | Item | Owner |
|---|---|---|
| J-1 | The direct repair fails at step 4: the side at 1 of M / D ≡ M is δ_D⁻¹. I-1 stays open, with repair 1 of I-1 or control of the base cell | "Derive the coherence rule's equations" |
| J-2 | (B) is replaced by Φ from (lift). Write conditions 3 and 4 | same |

## Update 2: "(★) with sides" (2026-12-29, evening)

*A reading of "The sides (J-1)" in §6, at origin/main of 18:44 UTC. By hand.*

**Verdict.** It holds, given one statement that is stronger than vignette 121 (K-1). With it, J-1 is closed and the direct repair stands. My count in Update 1 was about the version without sides, and it agrees with this: the first equation with units as sides says n m ≡ 1, and without sides it says nothing.

**The two places I was asked to check.**
1. *The sides of the factor (holds, given K-1).* r is chosen as the coherence of units, so at d = 0 and d = 1 it restricts to the unit of the base, and the base condition of vignette 121 holds there. Both (n₀, σ₀) and (k(i), unit) factor λ(0) ; k(i) through λ(0) over that unit, and the same at d = 1 with (n₁, σ₁) and (1, unit). The text needs more than n₀ ≡ k(i). It needs "this cell gives the one before": the cell e₀ : n₀ ≡ k(i) must satisfy σ₀ ≡ λ(0) ◃ e₀, up to the unit cell. **Vignette 121 states only w ≡ w′, not this compatibility of cells.** The stronger form says that the pairs (w, cell) are unique, that is, that composing with the lift is an equivalence of the spaces of factors over a fixed base cell. That is what χ and χ⁻¹ give (vignette 115 at a structure made from w, as in the proof of 121). But it should be stated and checked (K-1). Given it, moving N along e₀ and e₁ makes N(0) literally i and N(1) literally 1₁. The sides of λ / kN ≡ bg(λ) become σ_d · (λ(d) ◃ e_d)⁻¹, which are units. Moving N does not change its base, so the cell over the base is still r.
2. *From λ to q (holds).* The equation for q is the composite of bg(E)⁻¹, φ's commutation with bg, φ of the equation for λ, c at kN, and E / kN. At d = 0 the sides of bg(E) and E / kN are E₀ ◃ k(i) and E₀ ◃ kN(0). They are equal because N(0) is literally i after the move. That is why the move has to be done before the passage. c at kN(0) = k(i) and φ's preservation of composites appear in the same form on both sides. φ of a unit is a unit by φ's preservation of identities. So everything cancels, and the side is the unit. At d = 1 it is the same, with kN(1) = 1 and the unit law q(1) ; 1 ≡ q(1). For general k, I-2's (nat) along (⊤, J, 1_J, ∗) → (⊤, Z, k, ∗) takes the universal equation with unit sides to one with sides k(unit) ≡ unit, so the form is kept.

**The steps.** With unit sides, steps 1, 2 and 4 now glue, and in step 2 bg is cancelled for fixed sides as it should be. In Update 1's notation, α₀ and α₁ are both units, so the compatibility says δ_{M/D} ≡ δ_M, and that has content.

**A shorter end (optional).** M is defined with bg(M) ≡ const i and unit sides, so its cell m is the unit (vignette 116). Then the first equation with unit sides gives n ≡ 1, so D, whose cell is m n, is ≡ 1 directly. Steps 2 to 5 are not needed. This uses that the cell of M | N is the pasting of m and n, which is the same reading by (arrow) as for M / N.

| | Item | Owner |
|---|---|---|
| K-1 | State and check uniqueness of factors through a lift as pairs (w, cell), not only w ≡ w′ (strengthen vignette 121), at d = 0 and d = 1 | "Derive the coherence rule's equations" |
| J-1 | closed by "(★) with sides", given K-1 | — |

## Update 3: the associativity cell with an identity in the middle (2026-12-29, night)

*A reading of "A condition that '(★) with sides' leaves out, and how to meet it" and "Where the sides matter" in §6, at origin/main of 22:09 UTC. By hand. Checked against vignettes 116 and 122 (headers and statements).*

**Verdict.** The condition is real, and I missed it in Updates 1 and 2: I passed step 3 without looking at its side at d = 0. The repair α′ meets it, uses no equation of (coh) beyond units, and keeps what vignette 122 gives. The same condition appears in two more places, steps 2 and 5. α′ covers them too, but the text should say so (L-1). The proofs outside this plan do not depend on it.

### 1. Is it needed, and is it the only one?

**Needed.** bg is an equivalence only for a fixed side at 0. bg(q)(0) is q(0) ; k(i), so an equation bg(q) ≡ bg(q′) pulls back only if its side at 0 has the form β ▹ k(i) (Update 1). In step 3 the side at 0 of the chain is the side of (★), then α(λ(0), 1₀, i), then λ(0) ◃ (the side of D / N ≡ N), then the side of (★) again. The sides of (★) and of D / N ≡ N are units. So the chain has the form β ▹ i exactly when α(λ(0), 1₀, i) is the unit-law cell up to such a whisker. Before (thin) its loop L(λ(0), i) is a loop of λ(0) ; i in the arrows ∗ → end of E, and nothing makes it a whisker. Asking only for "the form β ▹ i" is no weaker in practice.

**Not the only place.** Each associativity cell in the steps has an identity in the middle at d = 0:
- step 2 uses α(M(0), D(0), N(0)) = α(1₀, 1₀, i), a loop of i in K, which is not known to be trivial before (thin);
- step 5 (D ≡ D / (D / E) ≡ (D / D) / E ≡ D / E ≡ 1) uses α(1₀, 1₀, E(0)) at d = 0, and α(1₁, 1₁, E(1)) at d = 1.

At d = 1 steps 2 and 3 have the identity in the last place, so 122 already suffices there. α′ handles all these cases at once, since it is the unit-law cell whenever b is an identity. "Where the sides matter" lists the grids and (★) but not these two associativity cells. **They should be added** (L-1).

Also, **the interchange cell of the grids in steps 1 and 4 should be stated to have units as its sides.** Its outer edges are the same composite read twice, for example M(0) ; D(0) on the left, and subdivision gives them exactly. That is what "the two orders of a grid agree by subdivision" means, but the text should say it (L-1).

My optional shortcut in Update 2 (n ≡ 1 from the first equation, then the cell of D is m n) reads the cell of a composite as a pasting. That reading contains associativity cells of the same kind, so it needs α′ as well. It is no way around the condition.

### 2. Does the repair use what is being derived?

**No.** The repair uses α, which is vignettes 114 and 122. There the two sides of the cell are variables of the coherences, and no coherence has three arrows in a string. It also uses the unit laws, and the inverse, composite and transport of cells ≡. These come from contraction, as in `sy`, `td` and `luE` of the checker. Vignette 122's asW already does a correction of exactly this kind, by a cell at the first two arrows, under the same audit.

*Checking item 2 of the repair.* Write L(x, c) := (x ◃ lu(c)) · α(x, 1, c) · (ru(x) ▹ c)⁻¹, a loop at x ; c. By naturality in x along ru(a) : a ; 1 ≡ a, which is contraction, L(a ; 1, c) is L(a, c) conjugated by ru(a) ▹ c. Then α′(a, 1, c) = α(a, 1, c) · L(a ; 1, c)⁻¹ comes out as (a ◃ lu(c))⁻¹ · (ru(a) ▹ c), the unit-law cell. ✓ In step 3 the side at 0 is then ru(λ(0)) ▹ i, which is of the form β ▹ i. So bg cancels, and λ / D ≡ λ has the side ru(λ(0)) at 0.

### 3. Does α′ still do what the rest asks?

**Yes.**
- *At an identity in the last place* it is still the unit-law cell. L(x, 1) is made from α(x, 1, 1), which is the unit-law cell by 122's asU1. So L(x, 1) ≡ 1 and α′(a, b, 1) ≡ α(a, b, 1).
- *Preserved by maps* (122's asWH). L is made from α and the unit laws, and a map preserves both. So a map h takes α′ to α′. In particular p takes α′ of E to α′ of V, which is the comparison over the base that 121 and line 552 need. Evaluation at 0, E/J → E, also takes α′ to α′, as item 3 of the repair says.
- *Natural in cells ≡ between the arrows,* by contraction.
- *121 does not involve α at all.* It speaks of factors through a lift and their cells over the base, so the change does not touch it.
- Nothing downstream uses a property of α beyond existence, preservation by maps, and the unit-law case. No pentagon is used.

### 4. Do the proofs outside this plan depend on this step?

**Not that I found.**
- `bg` occurs only in this plan. The only other cancellation in the note is cancelling the lift, which is I-1 and is handled.
- The checked chain (vignettes 104–109, 114, 116, 120 and 122) is checked by the native checker, which would refuse a side that does not match. Vignette 120 removes each loop as it appears.
- The route through the interval test (§§1 and 6) composes squares by subdivision, with no filler pasted, so no associativity cell of three arrows is formed there. Lemma N is (nat) at multimaps.
- In Lemma Z I agree with "Where the sides matter". U | V and V | U come out ≡ to loops at t and at i, which are invertible. So U has a right inverse and a left inverse, and (eqv) accepts them even if they differ. The sides at 0 and 1 of t ≡ i are loops at the ends of a string, which are trivial by 108 and 116.

| | Item | Owner |
|---|---|---|
| L-1 | In "Where the sides matter", add α′ for the associativity cells in steps 2 and 5, both with an identity in the middle at d = 0, and say that the interchange cell of the grids in steps 1 and 4 has units as sides by subdivision | "Derive the coherence rule's equations" (written in, 2026-12-29) |
| — | The condition of step 3 is met by α′: read, holds | — |
