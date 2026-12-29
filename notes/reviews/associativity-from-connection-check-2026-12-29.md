# Reading: associativity from the connection, and its outbox prompt

*2026-12-29, thread "Check kernel derivations and decidability". Reads §§2, 3 and 4 of `../associativity-from-connection.md` (PR 4338) and checks `../conjectures/outbox/associativity-from-units.md` against `../../spec/kernel-summary.md`. Ledger S162, owned by "Derive the coherence rule's equations". f ; g is f first.*

**Verdict.** Theorem A and Theorem B hold as stated. §4 is right about the three proofs it cites, with one gap in what it says about the gap of the 2-cells (C-1). The prompt has to be changed before it is sent: it fixes a sufficient condition in the wrong gap (C-1), it leaves higher composition and "invertible" undefined, so question 1 is not well posed (C-2, C-3), and it omits descent, so a "no" from it would not separate the sheet (C-4).

## 1. Theorem A

- *ρ is an arrow of Y := I \ᵐ X.* I \ᵐ X is ∀(e : I × W → X), so an arrow of Y is a map I × I → X, with the first factor the input of the points and the second the direction. With mix(I | I), (prod) makes m a map I × I → I, and ρ := m ; r is such a map. At direction 0 it is m(–, 0) ; r, constant at z, so Kz. At direction 1 it is m(–, 1) ; r ≡ r. So ρ : Kz → r, moved along the cells of the boundary of m, which are of type ≡. **Holds.** Without mix(I | I), m ; r is only a map out of I ⊗ I, which is an arrow of I \ X, not of I \ᵐ X. So the hypothesis is used exactly here.
- *Step 3, evaluation preserves the composite.* ev_a : Y → X is precomposition with a : ⊤ → I in the first factor. A composite in Y is [α, β] after δ in the direction factor. Then ev_a ∘ [α, β] ≡ [ev_a ∘ α, ev_a ∘ β] holds by uniqueness for the pushout I ∨ I, and (nat) gives the same. No associativity is used. ev_0 ρ = m(0, –) ; r is the constant arrow at z, so 1_z. ev_1 ρ = m(1, –) ; r ≡ r. **Holds.**
- *Steps 4 and 5.* Each of the two ways round I × I is a composite of two arrows. They agree by components, (lift→) and (unit→), and units. Ê preserves composites for the same reason as in step 3. The four sides are as stated: (i, 0) is Kx, (i, 1) is the end r of E, and (0, i) and (1, i) are E at 0 and at 1. **Holds.**
- The chains of any length are a sketch and say so. The cylinders above dimension 2 are not written.

## 2. Theorem B

- *G.* At → with A := ⊤ and E₀ := ⊤, ⊤ ⊗ I is I, and G_→(z) is Z with I glued at 1 to z. (effective) makes G → (total object of [σ]) invertible. That map is rec(e_B, e_C, the lift cell), so it sends λ to the lift ℓ at ∗, and λ is cocartesian. Step 1 is the universal property of the pushout.
- *Step 2.* Inv(P) at λ, applied to the arrow (λ ; m) ; n with the factorisation π((λ ; m) ; n) ≡ (i ; 1) ; 1 ≡ i ; 1, gives v over 1₁ and a cell λ ; v ≡ (λ ; m) ; n. Only the existence half of Inv(P) is used. π preserves composites, and units are used. **Holds.**
- *Step 3, v comes from Z.* An arrow of G with π(v) ≡ 1₁ is, after moving along that cell, an arrow of the fibre ι₁\*G. The fibre of the family from (lift) into ⋆ at 1 is E₁ = Z, and the map Z → ι₁\*G is invertible, so v ≡ i₁(w), moved. **Holds.** The point that makes the proof work is that w is fixed *before* a map φ_{q′} is chosen. The note says this ("w the same for every q").
- *Steps 4 and 5.* φ_{q′} sends the gluing cell i₁(z) ≡ ι_I(1) to the end cell of q′. So the moves in step 3 become moves along the end cells of 1_z and of q. Those are data of the arrows, so the conclusion is (q ; m) ; n ≡ q ; (m ; n) with q's own end cell. **Holds.**

## 3. §4: do the known proofs use associativity?

- `fibrations-from-cells.md` Lemma 2 says "by associativity". Proposition 1 there (commas are fibrations) uses `assoc` in the map back from P. **Confirmed.**
- `descent-is-effectivity.md` Lemma 1 compares the transport along a composite with the composite of the transports, over W ⊗ ⟦[2]⟧. §2 there, (universal) at →, uses Lemma 1 in its step 2. **Confirmed.**
- `universality-from-last-structures.md` §5, η ; t ≡ 1. The text says that the second composite is an identity "by uniqueness of factorisations". To see that s ; ℓ and 1 factor the same arrow one compares ℓ ; (s ; ℓ) with (ℓ ; s) ; ℓ, which is associativity. **Confirmed for the text.** The note also says that a Rocq proof gets both inverses from χ and its inverse. The files it names (`rocq/Core/Retraction.v`, `rocq/Core/OverIdentity.v`) are no longer in the repository. That proof may avoid the step. It should be found, or the remark taken out, before §4 says that *every* known proof uses associativity.
- *mix(I | I) for min.* The one written proof is `connection-marks.md` (Lemmas 1 to 3). It goes through the commas 0 ↓ I and Δ ↓ Δ, and so through Proposition 1. **Confirmed**, but §4 should cite it by name. It is also written for an older rule set ((MIX-intro), (GLB-Σ), DESC₁), so on today's sheet there is no proof of mix(I | I) at all, with or without associativity.

**C-1 (the gap of the 2-cell).** §4 says that mix(I | I) "follows if every 2-cell of I is invertible". mix(I | I) is about the squares m ∘ (a ⊗ b) for a : (S, I ▸ I) and b : (I, T ▸ I). Their 2-cells are cells (S, ⟦D²⟧, T ▸ I), in a **middle gap**. Invertibility in the last gap, (S, ⟦D²⟧ ▸ I), is not enough. That is exactly the point at which `connection-marks.md` needed (GLB-Σ) on the right, and at which `derive-connections.md` failed ("Why this does not work with a generic Y"). The sentence should say "every cell (S, ⟦D²⟧, T ▸ I)". The same error is in the prompt's fallback.

## 4. The outbox prompt

What is right:
- 1 and 5 are (prod) and the closures A \ C, C / A, A \ᵐ C. The quantification over all S, T in 5 is equivalent to the sheet's universal arrows ev_{⊗P}, ev_{⊗Q}, and the I's stand in the middle gap as in mix(P | Q).
- 2 is (arrow) at j = 0. The tensor in 4 is (tensor), which the sheet derives from (arrow).
- (a) and (b) are Theorems A and B. The map m exists by 4: its boundary is 1₀, 1₀, i, i, and its 2-cell is the degenerate one on i, moved along unit laws. (c) and (d) agree with §4 and with §3 of `cayley-and-contraction.md`.
- It has no project context, and question 1 is the general statement (standards 2 and 11).

To repair:
- **C-1.** The fallback says that it is enough that "every 2-cell S ⊗ D² → I is invertible". Through 5 it needs every 2-cell S ⊗ D² ⊗ T → I to be invertible, with a parameter on both sides.
- **C-2 (higher composition is undefined).** 3 gives only the composite of two arrows, and 4 only squares. Question 1 asks about parallel cells "built from the generators by composition and units" in [P] for higher P. No composite of 2-cells, along either boundary, and no whiskering is defined. The sheet's K₀ has the operation case of (coh): for every globular pasting diagram P of dimension n, a composite (an n-cell of [P] with the full boundary), with identities and unit laws. Axiom 3 should say that in general, with δ as its first case. Otherwise question 1 is not well posed. The "analogous statement" for Dⁿ ⊗ I in 4 also needs those composites, and should be written out.
- **C-3 ("invertible" is undefined).** 5 says "sent to an invertible one", and the preamble says that paths are the only invertible cells. Say what that means for a 2-cell, without composing 2-cells, since that is not available: for example, a 2-cell D² → Z from f to g is invertible if it lies in the image of the paths f = g in Map(I, Z) under the collapse D² → I. Also say it for n-cells, since question 1 uses them.
- **C-4 (descent is missing).** 6 gives a family over I with given fibres and transport, but it does not say which object the total object is. The sheet's K₀ has (universal), from last structures with a source N ×_P X, and with it (effective). (b) needs exactly that, and in the prompt it is only a hypothesis. So a model of 1–6 in which question 1 fails need not be a model of K₀, and the answer we need would be lost. Add: families over a colimit are glued from their restrictions, that is, pullback along a family preserves colimits (and, if wanted, the effective form in (b) as a consequence). Then say that 𝒱 has all small limits and colimits, which "presentable" already gives.
- *Minor.* "In one fixed direction" in 4 should name the direction, for example from (i, 0) ; (1, i) to (0, i) ; (i, 1). And question 1 should name the generators of [P] for Gray products: the cells of the factors and the interchange cells of the tensor.

## 5. What this does not read

§1 and §5 of the note, the chains of any length, and §4's paragraph on ζ.

## Update: §4a and the repaired prompt

*2026-12-29, the same thread. Asked by "Derive the coherence rule's equations" after the first reading.*

**Verdict.** Theorem C holds. Steps 1 to 4 use no associativity, but one inference needs a line (E-1). (P) is not in K₀ as K₀ is defined now, and I see no derivation (E-2). The repaired prompt fixes C-1 to C-4. It is still not ready to send: D-1 to D-4 below.

### 6. Theorem C

- *Composites.* Every composite in steps 1 to 4 has two factors: m · κ, κ · κ′, τ · aκ, and the composites of two arrows of u↓E or v↓E. Nowhere are three factors put together, and nowhere is an associator used.
- *θ on vertical arrows.* Write ι : H → u↓E for the inclusion of the fibre H := u↓x′ (a hom at points, so a last structure). θ restricted to fibres is a ; –, so θ ∘ ι_v ≡ ι_u ∘ (a ; –) by uniqueness for maps into a limit, and (a ; –) sends κ to aκ. So θ[1; κ] = [1; aκ] uses units and (con), and no associativity.
- *(P) at y = 1 is free.* [1; κ′] ; [1; κ] ≡ [1; κ′ · κ] is ι(κ′) ; ι(κ) ≡ ι(κ′ · κ), which holds because the map ι preserves composites. So step 4 needs (P) only in its first half. (P) is used for real only at y = a, three times, with r = s or r ≡ 1_u.
- *Moves along c : a ; s ≡ 1_u.* Both ends of c are terms, so c cannot be contracted as it stands. But every move takes place in u↓E, at the point t := θ(s). There the coherence "moving along c commutes with composing" lies over the variables (t, c, arrows), and it contracts along c with t free. So leaving the moves unmentioned is harmless.
- *Steps 2 and 5.* Preimages under θ, which is invertible over E, can be taken over the same arrow a of E. (eqv) applies to κ and κ′.

**E-1 (the inference m ≡ m′).** "[y; m] ≡ [y; m′] with the same y gives m ≡ m′" holds only if the cell between the two arrows lies over 1_y. In general it lies over some loop y ≡ y, and then m′ is m moved along that loop. In steps 3 and 4 the loop is built from the projections of the two uses of (P), from θ's cell over E, and from the cells that say that p and θ preserve composites. That it is ≡ 1_a is a cell equation in E, and it should not be left implicit. *Repair:* state (P) as a cell over the unit cell y ; 1 ≡ y, a telescope of two entries as in Lemma 2 of `rules-typed-at-every-signature.md` §4.6, and use that θ is invertible fibrewise over the arrows of E. Then the loop is a unit cell followed by its inverse.

**E-2 (is (P) in K₀?).** No, as K₀ is written ("(coh) for the operation case, identities and unit laws"):
- (P) is not a unit law. Its left side is the composite in u↓E, given by δ in u↓E, and its 2-cell component is not literally a composite in E that has an identity as an argument. To make it one is to compare the composite in a limit object with a pasting in E. That comparison is an equation t ≡ u of the very kind S162 asks about. (P) is that comparison when three sides are identities, as §4a says.
- No rule of K₀ gives it. The target r″ of κ is free, so (P) would follow from directed induction on κ with κ := 1, and at κ := 1 it is a unit law. But κ is an arrow *inside* the object H, and (con) contracts only cells of type ≡ with a free end and morphisms of structures (sheet, assumption 2). It has no directed induction inside an object. If it had, associativity of arrows would follow in the same way, by r := 1 in (p ; q) ; r. So (P) is open for the same reason that associativity is.
- *What the definition of K₀ decides.* If "unit laws" in K₀ meant a general degeneracy law (an operation with an identity cell in any argument, including a position that is not locally maximal, equals the operation of the collapsed diagram, moved along unit cells), (P) would still not follow directly, for the first reason. But the note and the prompt should say which unit laws K₀ has. The prompt's 3 has only the binary ones, for two n-cells, and not even 1_x ◃ α ≡ α for a lower cell.

So Theorem C reduces the gap at ζ to (P), and (P) is a smaller input than associativity: one equation, at one shape, in dimension 2. The "Consequence" also needs §4's map E → Z written out, as the note says.

### 7. The repaired prompt

What now holds:
- **2.** Dⁿ⁺¹ := I ⊗ Dⁿ with the two ends collapsed is the suspension, and in the Gray tensor that is the globe. The collapse and the two inclusions come by the same suspension from those of D¹, which is how "induced by the construction" has to be read. "Invertible = factors through the collapse" is right in an (∞,1)-category, since the factorisation may move the ends along paths. With parameters on both sides it is the form that 5 and the fallback need.
- **4, I ⊗ I.** Source (0, i) ; (i, 1) and target (i, 0) ; (1, i) agree with ∂(i ⊗ i) = ∂i ⊗ i − i ⊗ ∂i. The direction does not change (a), since the 2-cell of m is degenerate.
- **7.** The first half is (universal). The second half is (lift) into ⋆ at the pseudo pushout.
- **The fallback** now has the parameter on both sides.

To repair before sending:
- **D-1 (the operation case is weaker than in K₀).** 3 gives c_P with the source and target c_{∂⁻P} and c_{∂⁺P}. In K₀, (coh) at the operation case gives a cell t → u for *any* composites t of ∂⁻P and u of ∂⁺P, for example from (p ; q) ; r, from p ; (q ; r), and from the ternary composite. From 3 there is no cell (p ; q) ; r → c₃(p, q, r) to move along. So a model of 1–7 need not be a model of K₀. Say: "for any two composites t and u of the source and target of P, built by 3, a map Dⁿ → [P] from t to u".
- **D-2 (4 in general is not defined).** For dim a + dim b ≥ 3, the cells of ∂(a ⊗ b) with one sign do not form a globular pasting diagram. Example: in ∂⁻(α ⊗ i), for a 2-cell α : f ⇒ g, the cell g ⊗ i has composites as its source and target. So "composites in the sense of 3" does not apply, and the order of the whiskerings would have to be chosen. This is a real axiom and not a consequence: the sheet's (arrow) is a family with one case for each dimension j, and no case j ≥ 1 follows from the others. State 4 as that family: for each j, what Dʲ ⊗ I and I ⊗ Dʲ are, with the source and target of the new (j + 1)-cell written as explicit composites with a chosen bracketing, taken from the sheet's (arrow). Dᵐ ⊗ Dⁿ then follows from associativity of ⊗ and colimits.
- **D-3 (6 has no parameter).** The sheet's (lift) into ⋆ at the Gray cylinder is for A ⊗ I with any A: families F₀ and F₁ over A and a map h : F₀ → F₁ over A give a family over A ⊗ I. 6 gives only A = ⊤. A ⊗ I is not glued from copies of I, so 7 does not give the rest.
- **D-4 (three assumptions of K₀ are missing).** (eqv): an n-cell that has an inverse on each side, by composites joined to identities by paths, is invertible. In 2 "invertible" is defined as "comes from a path", so this is a real condition, completeness, and not automatic. Theorem C step 5 uses it. (fill): a map is an equivalence if every cube of the target, with every sphere of lifts, merely has a filling. And (img). A countermodel that fails any of them does not separate K₀. Add them, or require them of the 𝒱 that question 1 asks for. (∞,∞)-categories with inductive equivalences satisfy all three.
- *Minor.* In 3, "relative to the boundary" should say that on the boundary the collapse is the unit law one dimension lower. Otherwise the boundaries of the two sides are not equal.

## Update 2: the map E → Z, and mix(I | I) on today's sheet

*2026-12-29, the same thread. Reads "The map E → Z, written out" in §4 and the corrected paragraph on mix(I | I).*

**Verdict.** The six steps hold. Steps 4 and 5 are right, but each should give its actual reason (F-1, F-2), and step 6 uses one more small lemma (F-3). The correction about mix(I | I) is right: with the whole of (coh), today's sheet proves it.

### 8. The map E → Z

- *Steps 1 to 3.* R and φ_q are maps, and the values are as stated. i₁ ; φ_q ≡ ξ comes from the end cell of the composite c₁ ; c₂. That cell is δ's own end cell followed by c₂, so it does not depend on q.
- **F-1 (step 4).** The claim holds. The reason is not that a change of the filler of a₁ passes unchanged through the pasting. The reason is that every filler involved is a cell of type ≡. The filler T of (λ, i) under e ↦ (e, p e, 1) is built from unit cells and the cells of (nat). The fillers of a₁ and a₂, and of the parts of a₁ over 1₀ and over i, are of type ≡ too, since their ends are i and identities. Composites, inverses and moves of cells of type ≡ satisfy every equation by (con) at ≡ (contract with one end made free). So the fillers of a₁ and a₂ can be chosen so that the composite filler is ≡ T. *The point that matters* is that this choice is made in E ↓ I and I alone, so it does not depend on q. Then the correction ends up in κ₁ and κ₂, and step 5 removes it. Write it that way, since "changes that of a₁ ; a₂ by the same cell" by itself needs exactly the pasting law that §4a isolates.
- **F-2 (step 5).** It holds, by the *third* case of (con): a morphism out of a structure, with a covariant type, that is (nat). The structure is σ := (⊤, ∗), the morphism to (Z, z) is z, and the type is the telescope (ζ(z) ≡ z, then κ₁ ≡ 1 moved along it), and the same for κ₂ and ξ. Both entries are types of cells in the carrier Z, with source ⊤, so the condition on C holds, and their ends may be any terms. At (⊤, ∗) every cell is an identity. The second case, a morphism from the first structure (⊤, ∗), would only contract the morphism for fixed (Z, z), and gives nothing here. So name the case. Soundness rests on ζ being natural in morphisms of (Z, z), which holds since descent preserves maps of descent data.
- **F-3 (step 6).** At q := 1_z, φ_{1_z}(λ) is |c| for c : z ≡ ξ(z), not 1_z, and the equation is (|c| ; ξm) ; ξn ≡ |c| ; ξw. To cancel |c| one needs (|c| ; X) ; Y ≡ |c| ; (X ; Y). That holds without associativity: make the end ξ(z) free, with X and Y arrows out of it, contract c, and use unit laws. Say so in a line.
- *The conclusion.* With Theorem C at the lift at an identity, taken with a parameter (T := Z generic), ζ ≡ 1 as a map, so ξ ≡ 1, and (q ; m) ; n ≡ q ; (m ; n) follows after moves. "Uses (lift) into ⋆ and not (universal) or (effective)" is right: the fibre at 1 is E₁ by the equation of (lift) into ⋆.

So, given E-1 of §6 and (P), **K₀ with (P) proves associativity of arrows.** I agree with this conclusion.

### 9. mix(I | I) with the whole of (coh)

**Confirmed.** The chain:
1. `descent-and-what-it-gives.md` §4.5. I = ⟦D¹⟧ = Σ⊤, with Hom(0, 1) = ⊤, Hom(1, 0) = ∅ and the homs at a vertex ⊤. These are `trunc 0`, so I is `trunc 1`, with (img) for the step from vertices to all objects.
2. `trunc 1` contains the `grpd_2` datum. Sheet §9: every cell of level > n is invertible.
3. `groupoid-on-the-right.md` §9, Proposition D, at k = j = 2. The top cell of every t : (X, ⟦D²⟧, Y ▸ I) is invertible *in its gap*, so with parameters on both sides. This is the middle gap that C-1 asks for.
4. The square □^{I|I} of min at the universal arrows is a cell (S, I, I, T ▸ I). By (tensor), its top cell is a cell with the input ⟦D²⟧ between S and T. mix(I | I) is that this cell is invertible, and that is step 3.

Two remarks. Proposition D was read with the rules of 2026-12-23, and its step 4 uses (cells), which the sheet now derives from (cubes) (§11). That changes nothing. And as the note says, step 1 computes homs of a pasting diagram, which goes through homs as free fibrations and so through associativity. So in K₀ this is no proof, and Theorem A still needs mix(I | I) as its input there.

## Update 3: last look at the prompt

*2026-12-29. Reads the prompt after D-1 to D-4 were written in.* D-1, D-3 and D-4 are in, and the new 4 is the right form. Six small changes remain, all of them wording. Once they are in, the prompt is ready to send.

- **G-1 (3, unit laws).** "Two n-cells composed along a common k-cell" leaves out whiskering, 1_x ◃ α = α, and composites of cells of different dimensions. Say: "for Q = Dⁿ ∨_{Dᵏ} Dᵐ, with k < min(n, m), collapsing either factor to an identity of the common k-cell …". Otherwise a countermodel could fail a whiskering unit law, and that is not what we want to learn.
- **G-2 (4, which gap).** By 2, a j-cell between maps out of W is a map out of W ⊗ Dʲ, with Dʲ on the right. 4 uses S ⊗ Dʲ ⊗ I ⊗ T, with Dʲ in the gap before I. Say: "a j-cell f → g in the gap between S and I, that is, a map out of S ⊗ Dʲ ⊗ I ⊗ T".
- **G-3 (4, the other side).** Add the mirror case, maps out of S ⊗ I ⊗ Dʲ ⊗ T, with the order of all inputs reversed in the two composites. ⊗ is not symmetric, so it does not follow, and the kernel's (arrow) has both.
- **G-4 (6, uniqueness).** Add "and it is unique with these data, up to equivalence". 7 does not give this, since A ⊗ I is not glued from its two ends.
- **G-5 (8, all cells and all gaps).** 8 covers arrows in the last gap only. State it for a cell S ⊗ Dⁿ ⊗ T → X, n ≥ 1, with inverses on both sides by composites of 3 in dimension n. Then it is (eqv) as the kernel has it: "arrow, cell or map".
- **G-6 ((e), over which path).** The y-component of [y; μ] ; [1; κ] is y ; 1, not y. So the path should lie "over the unit law y ; 1 = y", not "over the identity path of y". Also say that u↓X is the pullback of the source map X^I → X along u, so that the fact is self-contained.

*Optional:* in 9, "over parameters that are spaces" could say "for every space V, for V-indexed families of cubes", so that the reader does not have to guess.

## Update 4: §4b, Theorem D

*2026-12-29. Reads §4b (PR 4349), conditional on (H) as the note is. Whether the proof of (H) uses the equation half of (coh) only through associativity is being audited by the note's owner, and is not read here.*

**Verdict: Theorem D holds, given (H) and associativity of arrows with parameters in every gap.** Steps 1 and 2 are right. Four points should be written in. None of them changes the argument.

- **Step 1, cells form sets.** An n-cell of ⟦P⟧ from i to j is an (n−1)-cell of Hom(i, j), since Dⁿ = ΣDⁿ⁻¹ and Hom is a limit. By (H), Hom(i, j) ≅ ∏ ⟦P_k⟧, and cells of a product are tuples. So by induction the space of n-cells is the set of strict n-cells, because the free strict ω-category on ΣP₁ ∨ … ∨ ΣP_m has the same homs. This identification uses (H) and no composition. **Holds.**
  - **H-1.** It also needs that the points of ⟦P⟧ are exactly its vertices, discretely: there are no other points, and no loop i ≡ i other than the trivial one. The loops are excluded because i ≡ j gives an invertible arrow, Hom(j, i) = ∅ for i < j, and the arrows i → i form ⊤. That there are no other points is step 2 of `descent-and-what-it-gives.md` §4.5, with (img). Say so, since "cells between vertices" covers only part of the claim.
- **Step 1, composition along a point.** On arrows, the composite of two right-bracketed tuples is their concatenation, by finitely many uses of associativity and units (the empty tuple is 1_i). For n-cells it is the composite of arrows with the parameter ⟦Dⁿ⁻¹⟧. Since Dⁿ is I ⊗ Dⁿ⁻¹ with its ends collapsed, the parameter stands to the *right* of I, so the arrows are composed in the gap before the parameter.
  - **H-2.** So the proof needs associativity with a parameter in that gap, as a cell between maps. Theorem A's "with a parameter" gives it for either side, through the residual W \ X or X / W. Name the gap. Associativity as a cell between the composition maps Hom(i, j) × Hom(j, k) → Hom(i, k) is what makes the identification hold as maps and not only at points.
- **Step 1, composition along a cell of dimension ≥ 1.** It takes place in Hom(i, j) ≅ ∏ ⟦P_k⟧, componentwise, since the iso and the projections are maps and preserve composites.
  - **H-3.** "Strict by induction" needs more than the statement of Theorem D at lower dimension, which only says that two composites with the same value are ≡. It needs that the value of a binary composite is the strict composite of the values. State the induction hypothesis in that form: for ⟦P⟧ of dimension < n, the identification of step 1 sends every binary composite to the strict composite. The proof proves exactly this.
- **Step 2.** The n-cells of ⟦Q⟧ with a given boundary form, under the identification of step 1, a set with at most one element. After n − 1 steps of taking homs, the components of dimension n − 1 go down to arrows of strings of points, where each hom is ⊤ or ∅. **H-4:** the components of lower dimension contribute cells above their dimension, which are identities and unique by the induction. Mention them. Then c : s → t, with s and t of strict value by induction on the dimension of the cell, is the unique cell with those ends, so its value is the total cell of Q, and c is ≡ to every iterated binary composite with the same ends. **Holds.**
- **Step 3.** Every composite is c_{Q,s,t} after a map ⟦Q⟧ → ⟦P⟧ given by composites. By step 2 and because maps preserve binary composites, it is ≡ to an iterated binary composite of generators. Its value is then computed by step 1. Two composites with the same value are one element of a set, so they are ≡. **Holds.**

The passage to diagrams in X, by the map ⟦P⟧ → X that names the diagram, is right. So under (H), interchange inside one hom is included. The limit for tensors ⟦P₁⟧ ⊗ … ⊗ ⟦P_k⟧ is stated correctly.

## Update 5: the audit of (H), first part

*2026-12-29. Reads "Audit of (H), first part" in §4b: the table, (P⁺), and the three steps from (P) to (P⁺).*

**Verdict.** The three claims asked about hold. One step needs a line (I-1), and the reason for the interchange row should be stated (I-2). I agree that ω ≡ 1 is open, and the two routes that come to mind are both closed (I-3).

- **Fact (i) is not associativity, and no obvious substitute exists.** Associativity is an equation between composites of three arrows in one object. (P⁺) is about the composite of *two* arrows in a limit object, compared with a pasting in E. Every route from one to the other that I see needs one of two things. One is directed induction on an arrow inside an object, which (con) does not give (sheet, assumption 2), and which would make associativity immediate. The other is that (x, 1_x) is initial in x↓E, which is Yoneda (`fibrations-from-cells.md` §5) and so rests on Proposition 1 itself. So the table's last row is right: (H) as proved uses (P⁺), and **(H) is not known to follow from associativity alone.**
- **I-2 (interchange of whiskerings along a point).** It holds, and the reason should be written as follows. Composition is a map Hom(a, b) × Hom(b, c) → Hom(a, c) out of the *cartesian* product, because two arrows composed at a common parameter W are a map from W into the limit Hom(a, b) × Hom(b, c), naturally in W. In a product, (α, 1) ; (1, β) and (1, β) ; (α, 1) are both (α, β), componentwise by (lift→) and (unit→). Equivalently, the mixed square is invertible, which is what (prod) says. Their images are the two whiskering composites, so the interchange cell is invertible.
- **Step 2.** It holds once one says why F is a map out of ×. F factors as 1 × j : Hom(u, x′) × I → Hom(u, x′) × x′↓E, followed by composition Hom(u, x′) × x′↓E → u↓E, (ρ, (z, c)) ↦ (z, ρ ; c). Here j : I → x′↓E is the canonical arrow from (x′, 1) to (x″, y′), made from y′ and min, whose 2-cell is a unit law. Composition is a map out of × for the reason in I-2. The three sides follow: at s = 0, F(–, 0) on m is [1; m] after units. At s = 1, F(–, 1) on m is m ▹ y′. And F(ρ, i) ≡ ŷ′ at ρ, because ρ ; – sends j to [y′; units], with r = 1, so that only unit laws enter. With this said, step 2 holds.
- **Step 1** holds: (P) gives associativity of arrows in every object (Theorem C with §4), in u↓E too.
- **I-1 (step 3, "enough to take r = 1").** The map r ; – : x↓E → u↓E sends ŷ at 1 to ŷ at r after units. It sends ŷ′ at y not to ŷ′ at r ; y but to [y′; assoc], which goes to (x″, r ; (y ; y′)) and not to (x″, (r ; y) ; y′). By (P), [y′; assoc] ≡ ŷ′ ; [1; assoc]. The image of a comma arrow under r ; – also carries the associator of the composition map, with parameters. Both are available, so the reduction holds, but it uses (P) once more and associativity with parameters. Write the line in. After that, step 3 is (P) at y = 1 (which is free) and associativity of 2-cells in a hom, and it gives the formula of (P⁺).
- **I-3 (ω).** ω is natural in y and y′, and ≡ 1 when either is an identity. Both obvious proofs of ω ≡ 1 are the closed routes above. Directed induction on y′ with its end free does not exist inside an object. And "both ŷ ; ŷ′ and [y ; y′; 1] are arrows out of the initial point (x, 1)" uses Yoneda. So ω ≡ 1 is the open input, and I agree with the note's formulation at ⟦[2]⟧. It may be worth checking whether Theorem C's method applies: ŷ is a lift of y at (x, 1), and if one can show it is cocartesian from (P) alone, uniqueness of factorisations would give ω ≡ 1. I have not tried this.

The remaining audit (Lemmas 1 to 3 of `descent-comparison-form.md`, Proposition 9 of `descent-is-effectivity.md` §7, `full-by-image.md` §4, Theorem 2 of `descent-and-what-it-gives.md`) is not read.

## Update 6: what is known of ω, and the rest of the audit

*2026-12-29. Reads the end of §4b.*

- **"ŷ is cocartesian iff ω(y, w) is invertible for every w": holds.** For the projection x↓E → E, an arrow over w out of (x′, y) is ŵ ; [1; k], by (P). Composing with ŷ gives [y ; w; ω · k], by associativity and (P), after the cell over the unit law is checked as in E-1. So the comparison map is k ↦ ω · k on maps out of y ; w into a generic c. If ω is invertible this is invertible. Conversely, at c := y ; w a preimage of 1 gives k with ω · k ≡ 1. Then ω · (k · ω) ≡ ω · 1, so k · ω ≡ 1 by injectivity, which uses only associativity of 2-cells. So the route I suggested in I-3 is circular, as the note says.
- **The cocycle identity: holds.** I recomputed both bracketings of ŷ ; ŵ ; v̂. One goes (P), then step 2 of the reduction (the interchange through F), then (P). The other uses I-1 for the image of ŵ ; v̂ under y ; –, which gives y ◃ ω(w, v). Then (P). Both sides lie over the same unit cells, so the comparison of the 2-cell parts is legitimate. Normalisation holds by units.
- **"Invertible and idempotent gives 1": trivially true.** The directed 3-cell between ω and ω · ω on ⟦[2]⟧ is plausible as described, and I did not check it. A normalised 2-cocycle with values in the endo-2-cells of y ; w need not be trivial in general, so the cocycle identity alone will not give ω ≡ 1.
- **The rest of the audit.** I did not re-read the four texts. I spot-checked one dependency that looked dangerous. `full-by-image.md` §4 uses that inverse data on two sides is a property (`invertible-cells-by-coherence.md` §2.1). That follows by contracting c together with d, then using the unit law s ; 1 ≡ s and contracting again, so it uses no further equation. This agrees with the audit. Since the audit read the named lemmas and not everything they cite, write the conclusion as "(H) holds in K₀ with (P⁺), as far as the texts read go", as the note does. Keep it conditional in the Items table.

## Update 7: §4c, several factors

*2026-12-29. Reads §4c, conditional on the audit of §4b as the note is.*

**Verdict.** Lemma G and Lemma H hold, and so do steps 1 and 3 to 5 of Theorem E. Step 2 rests on a reading of Campion's theorem that the abstract does not settle (J-3). The order of the steps should be changed so that step 4 for cubes comes before step 2 (J-4). With J-3 confirmed, the conclusion holds: over K₀, the equation half of (coh) is equivalent to (P⁺), up to the audit.

- **Lemma G: holds.** Interchange along a k-cell is interchange along a point in a k-fold iterated hom. There it says that the composition map Hom × Hom → Hom, a map out of the cartesian product, preserves composites along higher cells. Composites in a product are componentwise, by the projections and (lift→) and (unit→), with no pasting, because a product has no cell entries. Identities are preserved because maps preserve them. The homs of a gaunt object are gaunt, so every iterated hom is a set-level object.
- **Lemma H.**
  - **J-1.** State "Assume K₀ with (P⁺)" as in Lemma G. Step 2 uses Yoneda and the free fibration T, so Proposition 1, so (P⁺).
  - *Step 2: holds.* By (lift) into ⋆ at A ⊗ I with transport η, which need not preserve lifts, R is a family. (DESC-maps) says that maps of fibrations R → F are (h₀, h₁, t ∘ h₀ ≡ h₁ ∘ η). The free property of T(a↓A) makes h₁ ↦ h₁ ∘ η an equivalence, so the pair (h₁, the cell) is a cell of type ≡ with one end free and contracts. Then Yoneda for a↓A, which is free on 1_a, turns h₀ into a point of F₀ over a. So R is free on a point over (a, 0), and Lemma 1 of `descent-and-what-it-gives.md` identifies it with the coslice. The hom to (x, 1) is its fibre there, which is the fibre of the piece T(a↓A) over x. This identification holds as objects, and not only for points.
  - **J-2 (the direction).** In the fibre of T(a↓A) over x, an arrow goes from (u, v) to (u ; w, v′), where v ≡ w ; v′. Whether this is the hom of A ⊗ I, or its opposite in the 2-cells, depends on the direction of the square of (arrow) at the side ◁. The "Check" at A = I passes with the convention of the prompt's axiom 4 (the 2-cell from (0, i) ; (i, 1) to (i, 0) ; (1, i)). Say that the sheet's (arrow) has this convention, or use T⁻ at the other one. Gauntness does not depend on it.
  - *Step 3: holds.* The fibre is a limit of A, [I, A] and ⊤. By (arrow) the n-cells of [I, A] are a limit of sets of cells of A.
- **Theorem E.**
  - *Step 1: holds.*
  - **J-3 (step 2, Campion).** The abstract says that Θ lies in the idempotent completion of the cube category □, and that □ is a strict 1-category, a full subcategory of strict ω-categories. The density statement is made in the (∞,1)-category of weak (∞,∞)-categories. The proof needs the retraction to consist of *strict functors*, so that s and r can be defined on generators. The Karoubi envelope of the 1-category □ gives exactly that, if that is what is meant. But the abstract does not say whether the idempotents are split in □ as a 1-category or in Cat_ω. Read this in the paper before relying on it. If only the weak version holds, step 2 needs another route. For globes it is elementary: Dⁿ is a strict retract of I^{⊗n}, with r the collapse and s sending the top cell to the top cell of the cube, whose boundary r collapses back. For general P one could instead show directly that wedges along points of gaunt objects tensored with a gaunt object are gaunt, by descent, as in Lemma H.
  - **J-4 (order).** Step 2 needs cells of C(Q_k) that realise the strict section, so it needs the strict functor S_k → C(Q_k) of step 4 for cubes. That uses only step 1. Do step 4 for cubes first, then step 2, then step 3, then step 4 for X. Then there is no circle.
  - *Steps 3 to 5: hold.* A tensor of retracts is a retract of the tensor of cubes, which is a cube. Retracts of sets are sets. S is free on its generators, since Gray tensors of loop-free Steiner complexes are loop-free. The K₀-boundary of a generator of X is a composite whose value is the Gray boundary, given (arrow) with that bracketing and its iteration through Dⁿ = I ⊗ Dⁿ⁻¹ with the ends collapsed. Its class in C(X) is the strict composite, since operation-case composites are ≡ to binary ones by Theorem D. So the functor exists, and every composite is ≡ to the image of its value.
- **The last paragraph** is offered as a hint and is consistent: with all 3-cells identities, ω = N = N′ = e, e · e = e, satisfies the two naturality equations, and on ⟦[2]⟧ the cocycle identity is vacuous. A model would also need the cocycle identity on ⟦[3]⟧ and the families of 6 and 7 to accept e.

## Update 8: fact (f) of the prompt

*2026-12-29. Checks (f) and the last sentence of the fallback in `../conjectures/outbox/associativity-from-units.md` against §§4b and 4c.*

**Verdict: correct, with two small additions.** The formula is (P⁺), and α ; (μ ▹ y′) ; ν has the right types. "(e) is the case y′ = 1" holds, after units. "The rest is the case μ = ν = 1, r = 1" is steps 1 to 3 of §4b with I-1, so given (e) the law is equivalent to ω ≡ 1. The fallback's last sentence agrees with Theorem E. Two changes remain:
- **K-1.** "With it and 6 and 7" is too few. The argument also uses (img), axiom 10: the points of [P] are its vertices, and step 2 of the proof of (H). It also uses 4 for the boundaries of the generators. Write "with it and 1–10".
- **K-2.** "The arrows from (a, 0) to (x, 1) are the pairs" names only the points. The argument needs the hom *object*: it is the object of such pairs, a limit built from A and A^I, and that is why its cells form sets. The paragraph also stops one step early. Add: "[P] is a retract of a cube by strict functors (T. Campion, arXiv:2209.09376, Theorems 2.1 and 2.2 and Corollary 2.4). So [P₁] ⊗ … ⊗ [P_k] is a retract of a cube, its cells form a strict ω-category, and the strict functor to it from the Gray tensor product of the free ones, which sends generators to generators, gives every equation of question 1."

With K-1 and K-2 the prompt is ready to send.

## Update 9: the rest of the audit of (H), and §4d

*2026-12-29.*

### 16. The rest of the audit

I read the texts named at the end of §4b, and each text that they cite, one level down. The question was whether any of them uses an equation of (coh) other than: units, preservation of composites by maps, interchange of whiskerings along a point, associativity with parameters, and (P⁺).

| Text | Equations used |
|---|---|
| `descent-comparison-form.md` Lemma 1 | (universal) twice, and Lemma E of `descent-finite-colimits.md` |
| ↳ Lemma E | uniqueness of a fibration structure, which is a property by Inv(P), and "both are the mate of η′h ≡ Th · η". Mates use the triangle identities, which are data, and pasting of 2-cells between maps: associativity and interchange of whiskerings in function objects, with parameters |
| Lemma 2 | (effective), (universal), monic fibrations, and Lemma 4 of `descent-is-effectivity.md` §4 |
| ↳ Lemma 4 and Lemma 5 of §4, "§3.3 step 1, replaced" | an arrow of J = E ×_S [I, S] written as a composite of three arrows. That is (P⁺) for this limit. Also (tr-comp), which is associativity with parameters |
| Lemma 3, and ↳ Proposition B of `lost-results-still-wanted.md` with its Lemma 1 | (U1)⁻, that is (universal). The "unit and associativity cells" there are *data* of the old form of Fib, glued piece by piece, not equations |
| `descent-is-effectivity.md` Proposition 9 | (C2)⁺, Lemma 4 above, `universal-from-descent.md` |
| `descent-and-what-it-gives.md` Theorem 2, ↳ Lemma 1 | descent, initiality, and the free fibration of `descent-from-algebras.md` §§2.1, 2.5 |
| ↳ `descent-from-algebras.md` §§2.1, 2.5 | composition in the lax cotensor [⟦D¹⟧, X] with its unit and associativity cells, the element i "from the right unit and associativity cells", and twice "up to (coh)" (naturality of η, and the comparison of h in DJ-sec) |
| `full-by-image.md` §4, ↳ `invertible-cells-by-coherence.md` §2.1 | that inverse data is a property: contraction and units |

**Result.** I found no further kind of equation, and no pentagon. The one place to watch is `descent-from-algebras.md` §§2.1 and 2.5, which writes "up to (coh)" without saying which equation. As I read it, these are associativity of arrows in [⟦D¹⟧, X] with parameters, and (P⁺) for the cotensor (composites of squares are pasted, the form in the table), and the naturality of η, which is preservation of composites. The text does not spell this out. So I would not drop the caveat in (f) entirely. Reword it to: "checked by two readers, with one level of citations; the uses written 'up to (coh)' in the free-fibration proof are read as associativity and the pasting law". Better still, the owner of `descent-from-algebras.md` §2.5 could name the two equations there, and then the caveat can go.

### 17. §4d, Theorem F

**Verdict: Theorem F holds. So, up to the audit, (P) gives (P⁺), and the equation half of (coh) is equivalent to (P) over K₀.**

- *ω without (P).* Any arrow of x↓X from (x, 1) to (x″, y ; w) over y ; w is [y ; w; θ] for some 2-cell θ, so ω exists without (P). It is natural in maps because maps commute with commas and send ŷ = [y; 1] to [φy; 1]. It is normalised by units.
- *Step 1.* ω is preserved by p : E → I, and ω(i, 1₁) ≡ 1.
- *Step 2: holds.* The object of arrows out of i₁z is v↓E. Its vertical arrows [1; μ] are the 2-cells between arrows out of v with a common end. Inv(P) is an equivalence of objects, so it is bijective on them. Composition with λ sends [1; μ] to [1; λ ◃ μ], by the restriction to fibres as in §6. The pair (ω_E, the factorisation of p(ω_E) ≡ 1 = i ◃ 1) is in the target, so it has a preimage ω″ over the identity. A 2-cell of E that lies over the constant 2-cell at 1 is a 2-cell of the pullback ι₁\*E = Z, so ω″ ≡ i₁(ω₀), moved along that cell.
- *Step 3: holds.* With ζ ≡ 1, i₁ ; φ₁ ≡ 1 and φ₁(λ) ≡ 1_z after the move of §8. φ₁ sends ω(λ, i₁m) to ω(1_z, m) ≡ 1, by naturality, with ≡ in the arguments contracted, and it sends λ ◃ i₁ω₀ to 1_z ◃ ω₀ ≡ ω₀. The last step is the unit law of whiskering, or equivalently (1_z ; –) ≡ 1 as a map, with parameters. So ω₀ ≡ 1 and ω_E ≡ 1.
- *Step 4: holds.* q and m are generic, so ω ≡ 1 holds as a statement over them.
- *The last paragraph: holds.* Without ζ ≡ 1, φ₁(λ) and φ_q(λ) are still q after the moves of §8 step 5, which used (nat) at the point z only. κ′ lies over the identity, since p sends the composite to î ; [1; 1] ≡ î. Step 2 gives κ′ ≡ λ ◃ i₁κ₁. φ₁ gives ξκ₁ ≡ ξκ₀, using (P) at y = 1, which is free. Then φ_q gives (P) for y = q, m = 1 and κ = q ◃ ξ(κ₀). I agree that Theorem C needs (P) also at κ : s ; a → 1_v, which has no evident form q ◃ ξ(–).

## Update 10: §4e, (P) in truncated objects

*2026-12-29. Reads the sketch §4e.*

**Verdict.** Proposition T holds, but step 3 does not use unit laws only. It uses (P) for m = 1 one dimension down. So the proof is an induction on n, and that works (L-1). With L-1 to L-3 written in, I agree with the Proposition and with the last point (L-4).

- *Step 1: holds.* Φ(κ̂) is a single arrow of q ↓ H from Φ(1) ≡ 1 to Φ(κ) over κ. By (lift→) such an arrow is [κ; f] with f : 1 ; κ → Φ(κ). No composite in the comma is computed, so units suffice. f ≡ 1 at κ = 1, since Φ preserves identities.
- **L-2 (step 2).** "κ in the other gap" should be said explicitly. Φ is natural in q as well, so it is a map H ↓ s → H ↓ s over H, (q, κ) ↦ (q, Φ_q(κ)). Apply it to ǩ : (q, κ) → (s, 1_s), the arrow with underlying κ. The result is [κ; g] with g : Φ(κ) → κ ; 1 ≈ κ, again from (lift→) and units.
- **L-1 (step 3).** The map κ ↦ (κ, w_κ) sends κ̂ to an arrow over κ̂ of the object of endocells. By (lift→) that is a filler between κ̂ ; [1; w_κ] and [1; w_1] ; κ̂ ≡ κ̂, which are arrows of q ↓ H. To read it as a cell between 1 and w one needs κ̂ ; [1; w] ≡ [κ; w]. That is (P) for m = 1 in the object H = Hom(z, z′), at the arrow κ. It is not a unit law. The same happens at every repetition, one hom further down. *Repair:* prove the Proposition by induction on n. If X is `trunc n`, then H and its iterated homs are `trunc (n − 1)` and lower, so (P) for m = 1 holds there by induction, and the fillers have the stated ends. For n ≤ 2 the 3-cell f is already invertible, which gives the base case. Then step 4 goes through: in dimension > n the cells are invertible, so 1 ≡ w there, and going down, f has the two-sided inverse g at each level, so it is invertible by (eqv), and Φ(κ) ≡ κ.
- **L-3 (general m).** Theorem C uses (P) with m ≠ 1, at [a; κ] ; [1; κ′]. The m = 1 case gives this only through associativity in the comma, which itself came from (P). But the same argument runs for any m: for [y; m] ; [1; κ] = [y; Φ_m(κ)], compare Φ_m(κ) with m · κ. Φ_m(κ̂) is an arrow of (r ; y) ↓ H from (r′, m) to (r″, Φ_m κ) over κ, so it is a 3-cell m · κ → Φ_m(κ), by (lift→). The rest is unchanged. State the Proposition for (P) in general.
- **L-4 (the last point): holds.** The defect is natural in maps, so (P) for m = 1 at the generic κ, in ⟦D²⟧, gives it everywhere. The induction needs only the truncation of ⟦D²⟧, since its homs inherit it. For general m the free object is that of the context (r, y, r′, m, κ), not ⟦D²⟧. On the full sheet ⟦D²⟧ is `trunc 2` by §4.5 of `descent-and-what-it-gives.md`, but that goes through (H), and so through (P⁺). So in K₀ the question stays open, as the note says.
- *"What this says".* It is right in substance. The tower in an object that is not truncated is not literally the same step repeated: each level needs the defect Φ at the next hom. So a separating model needs directed inverses, not of type ≡, at every level, interleaved with nontrivial defects in every iterated hom.

## Update 11: the repaired §4e and fact (g)

*2026-12-29. Reads the repaired proof of Proposition T, and fact (g) of the prompt.*

**Verdict.** The repaired proof holds, with one gap in wording in step 2 (M-1). The consequence for countermodels says too much, in both the note and the prompt (M-2).

- *Step 1: holds,* as in Update 10.
- **M-1 (step 2).** m is fixed at the start, but moving r′ to s moves m as well. The object of pairs has to be the object of triples (r′, m, κ), with s fixed, and the arrow goes from (r′, m, κ) to (s, m · κ, 1_s). Its comma part is [κ; 1] and its κ part is κ ; 1 ≈ κ, both by units. Φ sends it to an arrow from Φ_m(κ) to Φ_{m·κ}(1_s) ≡ m · κ, which lies over 1_s. By (lift→) and units, that is g. So the step holds once "pairs" is replaced by "triples".
- *Step 3: holds.* The arrow of the endocell object from (m, 1) to (m · κ, w_κ) has comma part [κ; 1] and a filler between [κ; 1] ; [1; w_κ] and [κ; 1]. The first end is [κ; w_κ] by (P) with base arrow κ, cell 1 and cell w_κ. That is an instance of (P) in the hom of X where κ lives, which is `trunc (n − 1)`, so it is the induction hypothesis. At the next level the same thing happens one hom further down. The other ends are units. So "(P) in H and its homs" is right.
- *Step 4 and the base: hold.* Cells of dimension > n are invertible in the sense of axiom 2, so the tower stops. Then (eqv) goes down to f. For n ≤ 2, f is a 3-cell and is invertible at once.
- **M-2 (the consequence for countermodels).** This is the paragraph "What this says", first bullet, and the last two sentences of fact (g). By (f) and (g), a 𝒱 in which question 1 fails has an object X, not `trunc n` for any n, in which the law fails. That much is proved. But the tower of step 3 is built only from (P) in the iterated homs of X. If the law fails in a hom of X too, steps 1–3 give no tower in X. So "must contain an object with cells that have inverses up to cells that have inverses, and so on without end" does not follow. What follows: *either* the law fails in every iterated hom of some object (and none of these is truncated), *or* there is an object in which the law fails but holds in all its iterated homs, and that object carries the endless tower of f and g with f not invertible. The note's bullet says "with defects in every iterated hom" and also says the tower is there, which mixes the two cases. *Repair:* state it as this dichotomy, or keep only "not truncated at any n" in (g).
- *Second bullet, "the missing step is a limit": holds* for the second case of M-2. The rest of §4e is unchanged from Update 10.

## Update 12: the researchers' partial answer, and §1 of the follow-up

*2026-12-29. Reads `notes/conjectures/outbox/associativity-from-units-answer.md` §§1–5 and `associativity-from-units-followup.md` §1, independently.*

### The follow-up, §1

**Verdict.** The reduction holds, with the assumed naturality. One mistake in wording has to be fixed (N-1). Three smaller points (N-2 to N-4) make it airtight.

- **N-1 (needs fixing).** "the maximum connection I → I^I" is wrong. In the prompt, I^I is the internal hom of ×, so a map I → I^I is a map I × I → I. That is the kind of factorisation through × that (a) asks for, and it is not available. What exists, by 4 with S = ⊤ and j = 1, is max : I ⊗ I → I. Its edges are i, 1_1, i, 1_1, and its 2-cell comes from the unit law i ; 1 = i. Then R is the end of the lift at e of the arrow max ∘ (p ⊗ id) : E ⊗ I → I, which runs from p to the constant 1, in the parameter form of 2 and 6. Its restriction to Z ⊗ I is the edge {1} ⊗ I of max, which is constant at 1, so Rj = ζ. Its restriction along λ is max itself, since pλ ≃ id. *Repair:* write "the map max : I ⊗ I → I given by 4" and "the arrow max ∘ (p ⊗ id) from p to 1".
- *Rj = ζ and the arrow a : holds.* The lift of the constant 1_1 at points of the fibre is an arrow of E over 1_1. So it lies in the fibre, and it is cocartesian.
- *Rλ ≡ 1_z: holds under the assumption.* Naturality has to be applied to the map of data (id_⊤, z) from (⊤, ⊤, id) to (⊤, Z, z), with z ∘ id = z. It gives a map of families E_⊤ → E_Z that preserves the chosen lifts. It sends λ_⊤ to λ, and R_⊤ to R up to z. R_⊤ lands in ⊤, so Rλ ≃ 1_z.
- **N-2.** The step "R followed by the inverse of ζ" also needs ζ(z) ≃ z, compatibly with the path Rλ ≃ 1_z at the point jz. Both come from the same naturality: ζ_Z ∘ z ≃ z ∘ ζ_⊤ = z. Say so in one clause.
- **N-3 (how to state the assumption).** "Natural in their data" should say which data, and that lifts are preserved. A map of data (E₀ → E₀′, E₁ → E₁′, commuting with h and h′) induces a map of families over A ⊗ I that sends the chosen lifts to the chosen lifts, functorially. As stated now, it could be read to include maps that do not preserve cocartesian arrows, and those cannot preserve lifts in general. The precise form holds in the standard model: maps of collages induced by squares preserve cocartesian arrows. It is a real assumption. Among other things it makes the tail of λ, from λ(t) to jz, cocartesian, which 1–10 are not known to give.
- **N-4.** In Question A, "over Z" should read "over Z^S, by the target". With that, the hypothesis follows from cocartesianness: the arrows out of ζ(e) over 1_1 correspond, by units, to the arrows out of e over 1_1. And Fact 1 does give Question A: the arrow a is cocartesian in Z^S → ⊤, and with associativity a ; (s ; a) = a = a ; 1 gives s ; a = 1. Then 8 applies with s = s′.
- *§2 and Fact 3:* consistent with Updates 10 and 11. Fact 3 states only the corrected consequence (non-invertible cells in arbitrarily high dimensions), as M-2 asked. *Small point:* the opening says "§§1, 2, 3 and 5 hold". §4 holds too (below).

### The answer, §§1–5

**Verdict.** All five sections hold. §3 also holds for general S and T.

- *§1: holds.* r* p over C = I ∨ I is F over the second edge, by 7 and since 0ᵥ is strict. So l is constant at 1 on it. Pulling back along d gives p again, since rd ≃ id, now with structure map l d ∘ (…) ≃ 1. The section F → F₁ = ⊤ makes F a retract of ⊤. ld ≃ id and rd ≃ id are the unit laws, since maps preserve composites.
- *§2: holds.* The transports into a monomorphism are unique, so uniqueness in 6 decides cosieves over A ⊗ I by their ends. The induction on cubes starts from: a cosieve of ⊤ with no point is initial, by 9, since every cube has a vertex. The passage to general B uses 9 with contractible fibres.
- *§3: holds, including general S and T.* For cubes: the two maps agree at the vertices of the cube that covers S ⊗ D² ⊗ T, since e fixes the two points of D². They agree on the collapsed pieces. Gluing is 7, since ⊗ preserves colimits and pulling back along a family does too. For general S and T: the Ind_κ argument is right. Cubes are κ-compact, the closure C under κ-small colimits and retracts consists of κ-compact objects, Ind_κ(C) → 𝒱 is fully faithful and preserves colimits, and the counit is an equivalence out of cubes, hence an equivalence by 9. So every object is a κ-filtered colimit of iterated κ-small colimits and retracts of cubes. The claim passes to each: to colimits by gluing (the restrictions are compatible, since inclusions of subobjects are unique up to contractible choice), and to retracts by pulling back along the inclusion. One variable at a time, since ⊗ preserves colimits in each.
- *§4: holds.* A monomorphism into a discrete space has a discrete source. Discreteness passes to all objects. Then equal U gives equal maps, §3 gives the factorisation through the collapse, and 5 and (a) apply. The converse is the contrapositive, and the note that §2 gives no such condition is honest.
- *§5: holds.* r* E is I ∨ E by 7. D = (dp, id) carries λ to the composite of the new edge with λ, and the gluing path is the left unit path rd ≃ id at i. (id ∨ R) ∘ D splits (λ, j), using Rj ≃ id and Rλ ≃ 1_z. The arrow w lies in Z, since it lies over 1_1. R gives w = m ; n, and the splitting gives (q ; m) ; n = q ; (m ; n) on the free three arrows. No naturality is used there. The naturality enters only through the R of the follow-up.

**Open items.** N-1 to N-4 belong to the author of the follow-up. Since the follow-up has gone out, N-1 and N-3 can go in a short erratum, or in the next round.

## Update 13: the change to N-3, and associativity in truncated objects

*2026-12-29.*

- *N-3 as changed (PR 4377): agreed.* For general A the maps E₀ → E₀′ and E₁ → E₁′ have to preserve cocartesian arrows over A. Otherwise no induced map can send the chosen lifts over arrows of A to chosen lifts, and the standard model would fail the assumption. For A = ⊤ the fibres have no arrows to lift over, so any maps that commute with h and h′ will do. That is the only case §1 of the follow-up uses.
- **Point 2 of `associativity-from-units-answer-check-2026-12-29.md`, "What it gives": holds, with one precision (O-1).** a : 1 → ζ is cocartesian in Z^Z → ⊤ (N-4), with parameters. By Proposition T, (P) holds in Z for every m, and with parameters, since `trunc n` is stable under parameters. So Theorem C, applied to the trivial family Z → ⊤, makes a invertible, and ζ is an equivalence.
- **O-1.** §5 of the answer is stated for Z = I ∨ I. Used as written, point 1 would need ζ of I ∨ I to be an equivalence, and I ∨ I is not known to be truncated in K₀. Point 2 needs §5 run with Z the truncated object itself. That works. Take E from ⊤ to Z with transport z, any arrows m, n of Z out of z, and W = I ∨ Z. The steps of §5 use only Rj ≃ id and Rλ ≃ 1_z, and give (q ; m) ; n = q ; (m ; n) in W. The map W → Z that sends q to any p : x → z then gives associativity in Z, with z a parameter. *Repair:* say in point 1 that §5 is run with Z itself and arbitrary m, n, not with I ∨ I.

## Update 14: the answer to the follow-up, and §4f (Proposition Z)

*2026-12-29. Reads `notes/conjectures/outbox/associativity-from-units-followup-answer.md` §§1–5 and §4f of `associativity-from-connection.md`. Sheet references are to `spec/kernel-summary.md` on main.*

### The researchers' answer

**Verdict.** §§1–4 hold, under the naturality of N-3, read for A = ⊤ as changed in PR 4377. §5 is a reduction with one step left unproved (P-1).

- *§1: holds.* The square (z, 1) is a map of data with A = ⊤, which N-3 allows with any end maps that commute with the transitions. I × Z → I is a family, since the composite (a, 1) ; (c, n) = (a ; c, 1 ; n) ≃ (a ; c, n) by units in the second factor. Uniqueness in 6 identifies it with F(id_Z). Any equivalence preserves cocartesianness. So (i, d) is cocartesian, with no claim about d.
- *§2: holds.* Top row: cocartesianness of λ, read at targets jx with continuation 1_1. Arrows over 1_1 lie in the fibre, and arrows over i ; 1 are arrows over i, by the right unit. Bottom row: the same for (i, d) in I × Z. The square commutes, since R preserves composites and Rj = id. These are mapping spaces of 𝒱, so 2-out-of-3 is ambient and no internal reassociation is used. A section of an equivalence is its inverse, so b exists and m ↦ b ; jm inverts R.
- *§3: holds.* Both arrows lie in M(w), with their paths to i built from unit paths, and R sends both to m ; n. D works for every b over i: its components are δ and 1_u ; b, and the gluing path is the left unit of i, which is p of the left unit of b, since maps preserve the unit paths of 3. (id ∨ R) ∘ D is defined, since Ru = z. Then (q ; m) ; n = q ; (m ; n) on the free three arrows.
- *§4: holds.* Associativity in the tensor gap gives a ; (s ; a) = a ; 1_g. Cancelling gives s ; a = 1_g, and 8 applies with s′ = s.
- **P-1 (§5, third step).** [1; μ] ; [1; κ] = [1; μ ; κ] is (P) at y = 1. The inclusion of the fibre preserves composition, but the prompt's (e) gives the arrows of u↓X over 1_v as 2-cells only by an equivalence of spaces. Nothing states that composition in the fibre goes to the composite of 3. So the reduction is to (†) *and* the case y = 1. Either prove that case, for example from associativity together with the description of homs, or ask for it next to (†). I did not check the bookkeeping of the path over ρ(y) in detail. The normalisation of the associator is right: at q = r = 1 the correcting loop is the reverse of L(p), by naturality of the unit path, and the two unit paths at 1 ; 1 agree, as images of paths in ⊤.

### §4f, Proposition Z

**Verdict.** As a derivation from the sheet with the (coh) equations removed, Proposition Z is correct, once step 3 is restated (Z-1). But it does not show that associativity follows from units. It uses the sheet's stipulation that the lifts of a family are not data. Inside the kernel, the only derivation of that stipulation uses associativity and interchange (Z-3). So in K₀ the stipulation becomes an assumption that carries the content of associativity.

- **Z-1 (step 3, is C legal?): not as written, but repairable.** The sheet allows the total object E of El in a *source* ("may be written for it in a source", *Bases*). It is not a covariant expression F, so "the target ⊤ ↓ X is covariant" is not available. The other admissible form does the job (§6, the condition of (nat): "C may also be a type w → w′ in the gap where cells of families stand … or such terms after a map … or a type of cells ≡ between such cells", and "the ends of C are any terms"). Read θ as a cell ⊤_Z → h_X ; El_τ′ of families over Z. Read α_τ′(θ e, 1), moved along o, as a second such cell, and let C be the type of ≡ between them. The ends may mention the lifts of El_τ′. With this, steps 3–5 go through, and step 4 holds up to the (unit) cells of the limit T E ≅ E × ⊤.
- **Z-2 (is the clause on El meant to allow different lifts?): yes.** *Bases* says that a cell F → G between families is a map of total objects "which need not preserve lifts", and that F ≡ G is an equivalence over S⃗. *Structures and morphisms* says "Lifts and inverse data are properties and get no component". §7 gives the reason: "Fib(X) is a property of (E, p) … Nothing in this paragraph is a rule." The same content gives an even shorter proof, with no (nat): contract (G, c : F₀ ≡ G) to (F₀, refl) by (con) at (≡), with motive α_G(c e, 1) ≡ c e. So the source is the meaning of ≡ at ⋆, not (nat).
- **Z-3 (does the justification use associativity as a rule?): yes.** Soundness in the model uses that cocartesian lifts are unique, which holds there, so the clause is sound. But the kernel's own derivation that Fib(X) is a property is `fibrations-by-lifts.md` §2, cited by §7 through `fib-by-a-cocartesian-arrow.md` §3. Its step 1 reads "P(v ; w) ≡ P(v) ; w, by associativity and by interchange inside a hom", and its step 2 reassociates y ; v ; v′. Without the (coh) equations that derivation is gone, and "nothing in this paragraph is a rule" becomes false: the description of cells at ⋆ is then a primitive assumption.
- **It cannot be cheaper than associativity.** By §§1–3 of the researchers' answer, naturality of families in their data, which is what the clause gives, already implies associativity. So any derivation of the clause in K₀ would itself be a proof of associativity.

**What this says for S162.** Proposition Z shows that the equation half of (coh) can be traded for the stipulation "the lifts of a family are no data" as a rule. It does not show that half to be redundant in K₀ as intended, which is the sheet minus those equations with every "property" still derived. *Repair to §4f:* replace "with no equation of (coh) except units" and "No new rule is used" by this. Then add to the ledger that the description of ⋆ depends on (coh)'s equations through `fibrations-by-lifts.md` §2. *Judgement, per standard 14:* the trade is not a simplification. It replaces a CaTT-style equation by the Yoneda lemma for cocartesian arrows, stated as a convention about what a cell between families is. If that convention were ever made primitive, it would have to be listed as an assumption, with this dependence noted.

## Update 15: the rectangle and chain notes, which-rule-carries-associativity, and §4g

*2026-12-29. Reads, in this order: `conjectures/outbox/associativity-from-units-rectangle.md` §2 (the step that j₁ preserves cocartesian arrows) and the rest of it; `…-chain-comparison.md` §§1–4; `…-interval-test.md` §§2–3; `which-rule-carries-associativity.md` §3; `associativity-from-connection.md` §4g.*

### Rectangle §2: j₁ preserves cocartesian arrows. Holds.

Conventions are those of the interval test: in C = o↓X the arrow r runs vertically, and the family direction is horizontal. L(r, y) = H(r) / M(y).
- *j₁ is a map over J.* On an arrow Σ of R₁ = Ar(J) → J, by target, with top edge τ, j₁(Σ) = a(τ) / f₁(Σ). This is vertical composition in the residual with the horizontal coordinate as a parameter. The bottom of a(τ) is f₁τ, which is the top of f₁Σ, and the bottom of j₁(Σ) is f₁ of the bottom of Σ. So it is a map R₁ → C₁ over J.
- *The specified lift of R₁ over b at g* has top 1_s. Since maps into J are detected at vertices (§1), it is H(g) / M(b), with M(b) := M followed by b. Its image is a(1_s) / (H(f₁g) / M(f₁b)), and a(1_s) is the identity of a_s in C₁, that is H(a_s).
- *Comparison with the specified lift of C₁ at a_s ; f₁g over f₁b,* which is H(a_s ; f₁g) / M(f₁b) by base change of the grid formula. H(a_s) / H(f₁g) ≡ H(a_s ; f₁g) holds on the nose up to the subdivision, since H(r) = r ∘ pr and the projection commutes with the subdivision in the vertical slot. What is left is vertical associativity of three squares, that is, associativity with the horizontal coordinate as a parameter, from §§1–4 of the follow-up answer. That path is relative to the ends, so its restrictions to the top edge (constant o) and the bottom edge (f₁b) are constant. So it lies in the pullback that defines C₁. This is what the note's paragraph on the top and bottom says.
- *Any other cocartesian lift* differs from the specified one by a vertical equivalence (interval test §2, now with associativity). So preserving the specified lifts suffices. j₁ k ≃ a holds by the vertical right unit, since k(τ) = V(τ). The square (k, h; j₀, j₁) commutes, since h j₀ = a. j₀ and j₁ preserve cocartesian arrows, as N-3 for A = J requires, so naturality applies, and R_v is thin. **The new direction rests on this step, and the step holds,** conditional on the premise of §1 (K_I(0, 1) terminal).

*Rest of the rectangle note.* §1: the contraction of an endpoint component G is right. The inclusion of a component is null-homotopic, so G is contractible. The retraction of I × I onto J and the discreteness of maps into J follow. §§3–4 were read at the level of the steps, and the reduction of the words to *, I, J is right. I did not redo every unit path.

### Chain comparison §§1–4. Holds at the level of the steps.

- §1: the fibrewise argument over every S-point t of K_I(0, 1) is right. Naturality preserves the chosen lift over t, and not only over i. Then (1) = (2) ∘ s_*, with s_* split mono, and (1) also has a section, so it is an equivalence.
- §2: (4) is checked by the two collapses on the generic chain, with L(1, b) = M(b) and L(y, 1) = H(y), since M(1) factors through ⊤. (5) uses only the grid interchange, which is strict, since both orders precompose by the tensor of the subdivisions, and H(r) | H(r) = H(r) on the nose.
- §3 and §4: right. §4's endomorphism of T is a fair reformulation, and its last paragraph is honest.

### Interval test §§2–3. Holds.

In §3, a retract of I over I is equivalent to I, since every map I → I over I is the identity.

### `which-rule-carries-associativity.md` §3. Holds, with one citation to fix (W-1).

- *Step 1, no cells over ⋆:* right. `fibrations-by-lifts.md` §2 works with one (E, p): T E, the last structures L and R, the map P, and (eqv), with (coh) for associativity and interchange inside a hom.
- **W-1.** Its step 3 cites "Invertible cells v are the cells of type ≡ (`descent-finite-colimits.md`, Lemma E)". That Lemma E says something else: an equivalence over the base is a map of fibrations. Its proof uses "a map has at most one fibration structure", which is the claim being proved. The fact that is needed is the sheet's (eqv) with |·| and (path). *Repair:* cite that instead. Then nothing over ⋆ is used and there is no circle.
- *Steps 2–4: right.* At (mor) the component El_σ ≡ h_X ; El_τ is an ≡ between families over σ_X, so step 2 extends it uniquely. Entries of type → between families ask nothing about lifts. The judgement in §7 is consistent with Update 14.

### §4g. K1 and K2 hold. Two claims under "What this says" go too far (Q-1, Q-2).

- *Lemma K1: holds.* (t, 1_e) is cocartesian in I × E₀ by units. (1, h) is a map of data over ⊤. The induced map preserves the chosen lifts, and so all cocartesian arrows, by the vertical-equivalence argument with associativity. Transport along t is h, since lifts are unique up to a vertical equivalence.
- *Lemma K2: holds.* (p ; q)ᵗ ≡ pᵗ ; qᵗ by chain comparison (1) on J: both have the components (t, t) up to units. For the 2-cells, with σ the square (top and left constant, bottom and right p, filler 1): σ ∘ (t ⊗ 1) read by (arrow) in its last variable gives p → pᵗ with S on the left, and σ ∘ (1 ⊗ t) gives pᵗ → p with S between the two factors I. At t = i both are the filler, 1. The remark about the gaps is right.
- **Q-1 ("by Proposition T, K is not truncated at any n if it is not ⊤").** It goes like this: K `trunc n` ⇒ I `trunc (n+1)` ⇒ (P) in I with parameters ⇒ K ≡ ⊤ (chain comparison §4, which needs B only in I with left parameters). The middle step also needs the other homs and the points of I to be truncated. Hom_I(1, 1) ≡ ⊤ and Hom_I(1, 0) empty come from the endpoint family of the partial answer §1. Hom_I(0, 0) ≡ ⊤ needs the mirror argument, {0} → I as a cartesian family, which K₀ has through ⋆⁻. The components of points are then contractible, since their loops are invertible elements of Hom(e, e). *Repair:* say this in one sentence.
- **Q-2 ("K is contractible in the directed sense at every level").** K2 gives cells i → t and t → i, which is level 1 only. Going one level up needs the step-3 construction of §4e, and that uses (P) in the iterated homs, which is the point at issue (M-2). *Repair:* keep "cells from i to every point and back", and drop "at every level", or state it as the dichotomy of M-2.
- *The attempted model:* no claim is made, and the obstruction is stated correctly.

**Open items.** W-1, Q-1 and Q-2 belong to the author of the two notes. The premise K_I(0, 1) ≡ ⊤, that is (thin), stays open under S162.

## Update 16: eight further notes of the researchers

*2026-12-29. Reads, in the order asked, the notes `conjectures/outbox/associativity-from-units-*.md`: endomorphisms, large-wedge, mapping-cylinder, coherence with suspensions, cone-test §§3–5, transport, split-transport. "Checked" means each step was followed. "Plan only" means I read what is claimed and how, without redoing it.*

**Verdict.** Nothing I checked is wrong. The exchange of variables in endomorphisms §2 and the unused branch in large-wedge §§1–2 hold. The second proof of full coherence from K ≡ ⊤ holds in the prompt's axioms, at the places I checked. Before it can replace the condition on the audit of (H) in K₀, it needs one translation step (C-1).

### Endomorphisms (checked, §§1–3)

- *§1 (L := Hom_I(0, 0) ≡ ⊤ under naturality): holds.* l : K_J(o, o) → K_I(0, 0) is an equivalence by suspensions §2, with B = I and Z = I, and the inclusion of the first edge is its inverse. So r_* = r_* e₁* l_* is constant, since r e₁ is constant. And r δ = id gives id_L = r_* δ_*, which is constant.
- *§2, the exchange of variables: holds.* Over U × U, by 4, both kinds of square are pullbacks of the space of 2-cells between the two routes. Up to units the routes are (w, v) for one kind and (v, w) for the other. So the total spaces are equivalent over the exchanged base, as spaces of squares and not only on components, and the fibres at (i, i) correspond. A square of the second kind that is connected to V(i) in its total space is invertible in the sense of §6 of the interval test, since invertibility is a property and so closed under paths. One hypothesis on arrows i → i therefore gives both M / N and M | N. 3 ⇒ 2 is right: a monoid in which every element has a left inverse is a group, and then 8 applies.
- *§3: holds.* min ∘ (t ⊗ 1) and max ∘ (t ⊗ 1) are both read by 4 with left parameter K, so both arrows are in the same gap: id_K → const i and const i → id_K, with time on the right. They are normalised at t = i by the choice of e. This settles the remark on the gaps in §4g. The extension to L = K_X(x, x) holds. The note itself says it does not normalise at an arbitrary endomorphism, which is right.

### Large wedge (checked, §§1–5; axioms 1–10 only)

- *§1: holds.* I is κ-compact and Z is the κ-filtered colimit of its subwedges, so every I → Z factors through a small subwedge, and f_d kills it for d outside. The initial point of k comes from the nullhomotopy of f_d Rλ. The final point is 1, since f_d a(x_d) starts at 1 and the endpoint family is monic.
- *§2: holds, endpoint paths included.* Lifts of a loop t at 0 from u to u form a contractible space, since the initial fibre is ⊤. This uses the comparison of 6 and a right unit, and no associativity. So b ∘ t = b′ ∘ t for b = λ and b′ = λ ; j m_d. Applying f_d R gives (c ; k) ∘ t with c ≃ const₀ relative to the paths s and e, so k ∘ t ≃ const₀. Factoring the finite diagram (Rλ, a(z), s′(z), their ends and the equation at z) through one subwedge is legitimate, since finite limits commute with filtered colimits in spaces. The arrows between i and k in K, from f_d a m_d and f_d s′ m_d, come from the exchange of endomorphisms §2.
- *§3: holds,* as you checked. Without associativity, K ≡ ⊤ gives k = i and so L ≡ ⊤. With associativity, a is invertible, and choosing ζ = id before d gives k = i. The passage to min on I × I and (a) uses only 1–10.
- *§4: holds.* λ ∘ t is an arrow u → j0 over t. Factoring it through the lift of t gives an arrow v → 0, so v = 0. Then (p, R) : K_E(u, j1) ≃ K × K, and the chain J is split as in partial answer §5.
- *§5: holds.* Both pairs satisfy the two equations: for M₂ | N₂ this is §4 in the residual. M_j | (–) identifies arrows v_j → w with the same space of triangles over t. So the two minima factor through each other, and cancellation over the normalised associator at (t, 1, 1) gives t ≡ i.

### Mapping cylinder (checked, except the last paragraph of §3)

- *§1:* both squares, (id_A, h) and (h, id_B), commute. D is built from the subdivided pullback, which is a pushout by 7, and R|_{E₀} = h makes the two pieces match.
- *§2:* the B-component of the image of the product lift is invertible, since it is the vertical comparison of two cocartesian lifts over i. So R s | A ⊗ I is constant in time by 2. It lifts to A × I, since by 5 restriction from × is a monomorphism of mapping spaces onto a union of components. DS is the self-map induced by a loop on the h-leg, so it is an equivalence.
- *§3:* points, the homs from initial to initial and from initial to final, and the final homs all hold. *Plan only:* the passage to higher globes through coherence §2.

### Coherence with suspensions: a second proof of Theorem E from K ≡ ⊤

- *Suspensions §1 (checked).* The left inverse comes from the subdivided pullback, and the homs of F are pullbacks of homs over K. *§2 (checked):* the part over 1, the equivalence on Hom(o, o), and strings of suspensions. *§4 (checked):* η has a left inverse by the family glued from id_A and A × A → A with the diagonal transition. It has a right inverse by the grid and retract argument. j₁ is preserving as in Update 15, with the bottom path an image of the generic one in A. Projection to ΣA is split by the three-step section. *§3, the retractions onto pasting shapes: plan only.* I did not redo the induction for the wedge.
- *Coherence §1 (checked at the level of the steps).* Transport along a composite is the composite of transports, using associativity. *§2, (1): plan only for the inductive boundary comparison,* which is the prism rule of 4 with constant ends. The argument "Σ_R Dʲ and Σ_L Dʲ represent the same functor on gaunt objects" is representability inside the full subcategory of gaunt objects, once both are gaunt. It is not the Yoneda lemma for preserving maps that the note says it avoids. *§3 (checked):* the induction over cubes, with K ≡ ⊤ and L ≡ ⊤ at the start. *§4 (checked, except one step):* the auxiliary strict structure, the free strict structure on [P], uniqueness of n-cells, and agreement of the operations of 3 with their strict values all hold. That only the existence of a strict functor from the Gray presentation is needed is the same point as in Theorem E. *Plan only:* that the generators of D^m ⊗ D^n have the Gray boundaries in general, by iterating 4 with parameters on both sides.
- **C-1 (transfer to K₀).** In the prompt's axioms the proof is right, at the places checked. In K₀ the chain would be (P) ⇒ K ≡ ⊤ (chain comparison §4, with associativity from Proposition Z) ⇒ these two notes. That avoids (H), and so the condition on its audit. But the notes use 7, 9 and 10 at almost every step. In the kernel these are descent (derived from (lift) into ⋆ and (universal)), (cubes), and (img), whose derived form rests on (effective) at → and (core-grpd) (sheet, *What rests on what*). *Before this can replace the condition on the audit of (H),* check that these kernel forms are derived in K₀ without an equation of (coh) beyond units, in the same way the audit of (H) was done. If they are, the condition is gone, and only (no-lift-data) remains as an assumption, as in §4f.

### Cone test §§3–5, transport, split transport

- *Cone test §3 (checked):* S is split, and the note rightly does not claim an equivalence. *§5 (checked):* the four hom formulas, in D and then in C(A) through the splitting. *§4: plan only.* It uses the argument of §1, which I did not read.
- *Transport §§1–3 (checked).* (1) follows by uniqueness in 6 on the cylinder and gluing by 7, and (2) is the parametrised Lemma K1. (3) has off-diagonals ρ_A T a = const a and T(!) η_A = const i. In §3, η_K and Tη_* are two sections of μ_*, and ρ_K separates their images on every non-identity component. So injectivity in (4) is equivalent to B.
- *Split transport §§1–2 (checked):* (1) by the preserving comparison on the cylinder, then σ_A, (2) and (3). *§3: plan only* for the closure of the two contractions under ⊗, and for (4).

**Open items.** C-1 is for the author of the S162 notes. The premise K ≡ ⊤, that is (thin), stays open, now with three equivalent forms: endomorphisms §2, injectivity in transport (4), and (Z) with associativity (large-wedge §5).

## Update 17: the C-1 table, arrow equations §2, padding §2

*2026-12-29. Reads the table for C-1 in `associativity-from-connection.md` §4g, and `conjectures/outbox/associativity-from-units-arrow-equations.md` and `…-padding.md`.*

### The C-1 table. The conclusion holds, with three corrections (D-1 to D-3).

- **D-1 ((core-grpd) from left to right): holds, and needs less than stated.** The sheet's proof (§11, *The core is a groupoid*) glues the family over X ⊗ ⟦D¹⟧ with ends id_X and X × X → X and the diagonal as transition, by (effective) at →. If the squares are invertible, the transport of the universal arrow a, which is (a, a), lies over an identity and is cocartesian. The step "a cocartesian arrow over an identity is invertible" needs only associativity, with parameters: s with a ; s = 1 comes from cocartesianness, a ; (s ; a) = a ; 1 gives s ; a = 1 by cancellation, and then 8 (the researchers' follow-up answer §4, Question A). Theorem C, and so (P), is not needed there. Associativity comes from Proposition Z. *Repair:* cite Question A, or say that Theorem C is used only through associativity.
- **D-2 (row 9).** "none" is too strong. (fill) is a rule, but its type needs Q → ℕ and S → ℕ to be fibrations, that is, that ℕ is a groupoid. The sheet derives this from (effective) at ≡ (*What rests on what* (4), `groupoids-without-directed-descent.md` §3). So row 9 rests on row 7 as well. The conclusion is unchanged, since row 7 is covered by (P).
- **D-3 (a row is missing, for axiom 6).** The researchers' notes use 6 everywhere: existence of the family with given transport, its uniqueness with the given data, and that its lifts are cocartesian. In the kernel these are (lift) into ⋆ at A ⊗ I, uniqueness up to ≡ (`structures-over-a-base.md` §7a), and the facts about fibrations that the gluing uses: base change, composites, and the comparison of lifts (§11, *Transport and fibrations*; `fibrations-by-lifts.md`; `fibrations-from-cells.md`, whose Lemma 2 uses associativity). *Repair:* add the row, and add §7a and these texts to "what is left of the audit". With associativity and (P⁺) available I expect no further equation, but that has to be checked like the rest.
- *What is left of the audit of (H).* With D-3: the texts on (universal) and (effective), as you say, plus `structures-over-a-base.md` §7a and the fibration texts of D-3. The conditions on `descent-comparison-form.md`, `full-by-image.md` and `descent-and-what-it-gives.md` do fall away for this route, since (img) is a rule and its derived form needs only (core-grpd).

### Arrow equations §2 (checked). Holds.

- The property "arrows ending at z factor through z, and z is monic with terminal endomorphism object" holds for the initial vertex of I under associativity (large-wedge §§3–4). It passes to the new vertex o of W = I ∨ Z. Rj = id by Question A, and Rλ = 1_z by the property, relative to the ends since End(z) ≡ ⊤. λ ∘ t factored through the lift of t forces v = z. Then (p, R) gives (1), and λ, j split as in partial answer §5.
- End(o) ≡ ⊤ by the initial fibre ⊤ and the splitting. Its component is contractible by the copower argument. No point of Z has an arrow to o, by the first collapse. Arrows ending at o factor through o by fullness, and so are constant. The induction over J_n = I ∨ J_{n−1} goes through, so K_{J_n}(0, n) ≃ Kⁿ from associativity alone, without naturality. §§1 and 3: checked at the level of the steps.

### Padding §2 (checked). Holds. Each inverse equation is again a problem of the same form.

- On P′ = (D^{r+1} ∨_{D^r} D^{r+1}) ∨_{D⁰} P, both C_g(x, y) ; C_h(y, x) and (g ; h) ⋆ x are (r+1)-composites in [P′]. They run from a ⋆ x to c ⋆ x and use exactly g, h and P. So they are inputs to 3 for Q = D^{r+2} ∨ P′, whose source and target boundaries are a′ ∨ P′ and b′ ∨ P′. Under the realization that sends the new globes to the point, the left side is the composite of the two comparisons. The right side is 1 ⋆ x by 1 ; 1 = 1, which is the identity of x by the unit law of 3 for a higher identity whiskered with a lower cell. Only 3 is used: no associativity, no naturality, no (P).
- The consequence holds: in an X with all cells above n invertible, start above n, where the comparisons are invertible, and go down by 8 through both pairs at each stage. Unlike Proposition T, nothing is read in an iterated hom, so (P) in the homs is not needed.
- **P-2 (scope).** This gives every equation between two total r-composites of one r-dimensional globular diagram, in bounded objects. To cover the whole single-diagram fragment, one also needs: a composite whose strict value uses only part of P is a total composite of its support, and the support is a globular sub-diagram. For the arrow fragment the note does this in §3. In higher dimensions it says the common presentation is not shown. That claim should be stated where the result is used. It is still not (P), which is an equation in a comma, and not the tensor case.

**Open items.** D-1 to D-3 and P-2 belong to the author of the S162 notes. (thin) and S162 stay open with that thread.

## Update 18: padding and arrow equations step by step, Proposition U, several factors

*2026-12-29. A second, step-by-step pass over the points asked. Update 17 already has the C-1 table.*

### Padding, step by step

- **§1.** Q := D^{r+1} ∨_{D⁰} P, glued at the target vertex of the globe and the first vertex of P, is a pasting diagram of dimension r+1. ∂⁻Q = a ∨ P and ∂⁺Q = b ∨ P, since the r-cells of P are below the top dimension and stay in both boundaries. a ⋆ x uses exactly a and all of P, and b ⋆ y uses exactly b and all of P. They are parallel: their (r−1)-faces are ∂a ⋆ ∂x and ∂b ⋆ ∂y, built by the same chosen lower composites, and ∂a = ∂b, ∂x = ∂y. So 3 gives C(x, y), and C(y, x) likewise. Under the realization that sends the globe to identities at the vertex, the ends are 1 ⋆ x and 1 ⋆ y, which are x and y by the unit law of 3 for an identity of lower dimension.
- **§2, point 1 of your list: holds.** On P′ = (D^{r+1} ∨_{D^r} D^{r+1}) ∨_{D⁰} P, C_g(x, y) is the image of the cell of §1 under the map Q_g → P′ that names g and P, and so is a composite in [P′] (closure clause of 3). The same holds for C_h(y, x). Their composite along b ⋆ y is a composite, and it uses exactly g, h and P. (g ; h) ⋆ x uses exactly g, h and P too. Both run from a ⋆ x to c ⋆ x. So they are parallel (r+1)-composites of P′ that use all of it, which is the hypothesis of §1 one dimension up. *The identity:* under the realization, g ; h goes to 1 ; 1, which is 1 by the unit law (collapse either factor). Then 1 ⋆ x is the identity of x, by the unit law for a higher identity composed with a lower cell ("as an identity cell, if the other factor has the lower dimension"), after the same lower unit identifications as the ends. Nothing else is used.
- **§3.** If the images of x and y differ, neither comparison is invertible. If both of their inverse equations held, C(x, y) would have a two-sided inverse, and 8 would make it invertible. So one of them fails, and its pair is a problem of the same form one dimension up. With a bound n, start above n and go down by 8. The tree of pairs is finite, of depth n − r + 1.

### Arrow equations, step by step

- **§1 (necessity): holds.** The projection to I keeps the chosen step as i and sends every other step to an identity. It exists on the presentations by suspensions and wedges. At a node of arity n reached through input j, with surviving value p, the map J_n → I that names the inputs is p ∘ d_j, by the pushout property. So the value becomes p ∘ h(n, j). Subtrees without the step factor through a point. This uses only substitution, which is associative in the ambient category.
- **§2, point 2 of your list: holds without naturality.** At the start: the initial vertex of I has the property under associativity (large-wedge §§3–4, where L ≡ ⊤ comes from Question A and the unused branch, and fullness and monicity from the copower and globe arguments). The step: the family E of the point z exists by 6 alone. R from the maximum needs no naturality. Rj ≃ id comes from Question A, which uses only associativity. Rλ ≃ 1_z comes from the property at z. The lift of t and the factoring of λ ∘ t give v ≃ z. The comparison with fixed target is then inverted by R. The splitting by subdivision and R is that of the partial answer §5, which uses no naturality either. End(o) ≡ ⊤ by the initial fibre ⊤, and an arrow into o is constant. No step uses a map between families for different data.
- **§3: holds.** c_n has the components h(n, j) under K_{J_n}(0, n) ≃ Kⁿ, and so does the binary composite of the e_j ∘ h(n, j). So the two agree. Substitution into a binary composite is large-wedge §4.

### Point 3 of your list: Proposition U is a proof in K₀. Holds.

The cells used are: the operation case of (coh), for Q and its iterates, which are pasting diagrams, with the ends using exactly ∂⁻Q and ∂⁺Q as the side condition asks; identities; the unit laws in the generality of 3 (collapse one factor, including a higher identity whiskered with a lower cell); substitution of the realization; (eqv) for "two one-sided inverses give Inv"; and Inv ⇒ ≡ by |·| and (path). There is no use of (P), (no-lift-data), associativity, or any family. The hypothesis "with the value of its total cell" is exactly the padding hypothesis "uses exactly P". So P-2 of Update 17 is a remark on scope, and not a gap in U as stated.

### Point 4 of your list: several factors. Plausible, and checked in the smallest case. Not proved in general.

- For (D^{r+1} ∨ P₁) ⊗ P₂ ⊗ … ⊗ P_k, the cell from a ⋆ x to b ⋆ y is (r+1)-dimensional. The generators of that dimension that involve the globe are g ⊗ w, for vertices w of the other factors, and the interchangers (a or b, or lower globe faces) ⊗ (cells of positive dimension of the other factors). *Smallest case,* P₁ = ⊤ and P₂ = I, so D² ⊗ I. By 4 the interchanger a ⊗ e goes from (q ⊗ e) ; (a ⊗ v₁) to (a ⊗ v₀) ; (p ⊗ e), so it ends in the shape of a ⋆ x and cannot start from it. b ⊗ e likewise. So every 2-cell out of a ⋆ x that ends at b ⋆ y is (g ⊗ v₀) ⋆ x, and there is exactly one cell. *In general* I expect the same, since every interchanger with a or b goes into the a ⋆ – form and not out of it. That needs an argument, for example on Steiner chains: positivity together with the direction of the interchangers. It also has to hold at every depth, for a′ ⋆ v → b′ ⋆ v with v the next-level composites. Their strict values agree, since C_g ; C_h and (g ; h) ⋆ x both have the value (g ; h) ⋆ x in 𝔉.
- With that uniqueness, the cell is a directed instance of (coh) of the "exactly one cell" kind, not the operation case, as the remark says. The rest of the padding argument goes through unchanged, since it uses only the units and (eqv). So "with all directed instances of (coh), Proposition U for every context" is right, *conditional on the uniqueness in 𝔉 at every depth.* *Repair:* state it as conditional, or prove the uniqueness.

**Open items.** The uniqueness in 𝔉 (point 4), and D-1 to D-3 of Update 17, belong to the author of the S162 notes.

## Update 19: the Lemma (one cell) and Proposition U⁺

*2026-12-29. Reads §4g of `associativity-from-connection.md`: K₀⁺, Proposition U⁺, and the Lemma (one cell), step by step.*

**Verdict.** The Lemma holds, and so does Proposition U⁺. I have two precisions on wording (U-1, U-2) and one on the citation (U-3).

- *Setting.* A = D^{r+1} ∨ P₁, with the last vertex of the globe glued to the first vertex of P₁, is a globular pasting diagram. Its Steiner complex is strongly loop-free, and so is that of each P_i. Tensor products of strongly loop-free complexes with unital bases are strongly loop-free (Steiner), so A ⊗ B is loop-free. In a loop-free complex a positive cycle z ≠ 0 of dimension ≥ 1 cannot exist. From ∂z = 0 and z ≥ 0, Σ z_x ∂⁺x = Σ z_x ∂⁻x, so every x in the support has its target part in the source part of some y in the support. That gives a cycle of the relation <_{dim−1} on a finite set.
- **Step 1: holds, with U-1.** The augmentation B → ℤ is a positive chain map, so its tensor with A sends c to a positive (r+1)-chain c_A of A with ∂c_A = b − a. *U-1:* "g plus a positive cycle" needs one more sentence when dim P₁ ≥ r + 1. In that case A has other (r+1)-cells, and c_A − g is a cycle that is not obviously positive. But b occurs in the boundary of no cell of A except g, since P₁ is attached at a vertex, so c_A(g) = 1 and c_A − g ≥ 0. Then loop-freeness gives c_A = g. The lift: the terms of c with a vertex factor in B map to Σ_v n_v g, with n_v ≥ 0 and Σ n_v = 1. So c = g ⊗ v + w, with every term of w having a factor of positive dimension in B.
- **Step 2, point 1 of your list: holds.** ∂(g ⊗ v) = (b − a) ⊗ v, so ∂w = (b − a) ⊗ (v₀ − v). A term a ⊗ (vertex) of ∂w can come only from u ⊗ ∂w′ with u = a and w′ an edge, with sign (−1)^r. It could also come from ∂u ⊗ w′ with a in ∂u, but then w′ would be a vertex, which the terms of w exclude. The same holds for b. So (−1)^r ∂f_a = v − v₀ and (−1)^r ∂f_b = v₀ − v. The sentence about g being the only (r+1)-cell with a or b in its boundary is not needed here. The vertex condition alone does it.
- *Step 3: holds.* Every edge of B is an edge of one factor times vertices of the others. An edge ending at the first vertex v₀ would need an edge of some P_i that ends at its first vertex, and there is none. So a positive 1-chain f with ∂f = v₀ − v has v₀-coefficient ≤ 0 in ∂f, which forces v = v₀ (and then f = 0).
- *Step 4: holds,* by loop-freeness of A ⊗ B in dimension r + 1 ≥ 1.
- *From chains to cells: holds.* In Steiner's ν, an (r+1)-cell with fixed r-dimensional ends is determined by its top chain, which is positive with ∂c = x_r⁺ − x_r⁻. The ends are a ⋆ x and b ⋆ y with x_r = y_r, since they have the same value. So ∂c = (b − a) ⊗ v₀, and (g ⊗ v₀) ⋆ x is the unique cell.
- **U-2 (hypothesis of U⁺).** U⁺ asks only for the same value, not for totality as padding does. That is right, since the directed instance needs only "exactly one cell" and the Lemma uses only x_r = y_r. Say this in one sentence, since it is the point where U⁺ is more general than U.
- **The padding argument for several factors, every depth, units included (point 2 of your list): holds.** The realization extends to A ⊗ B = (D^{r+1} ⊗ B) ∪_{pt ⊗ B} (P₁ ⊗ B), since ⊗ preserves colimits, by collapse ⊗ B on the first piece followed by the restriction to {p₁} ⊗ B. So a ⊗ v₀ goes to the identity r-cell at the point, and a ⋆ x goes to 1 ⋆ x, which is x by the same unit law as in U. At the next depth the pair is C_g ; C_h and ((g ; h) ⊗ v₀) ⋆ x. They have the same value in 𝔉, since C_g has the value (g ⊗ v₀) ⋆ x by the Lemma. (g ; h) goes to 1 ; 1 = 1 and then to the identity of x, by the unit laws of K₀⁺. The Lemma at depth k is for A_k = D^{r+k+1} ∨ ((globes of depth < k) ∨ P₁). The new top globe is again the only cell with its two faces in its boundary, and the proof is word for word the same. (eqv) and Inv ⇒ ≡ are as in U.
- **U-3 (citation).** Give the exact reference for "tensor products of strongly loop-free unital complexes are strongly loop-free": Steiner, *Omega-categories and chain complexes*, Homology Homotopy Appl. 6 (2004). I did not look up the theorem number. Loop-freeness alone is not the hypothesis there, so say "strongly".

**Open items.** U-1 to U-3 are wording and citation, and belong to the author of §4g.

## Update 20: triangle detection

*2026-12-29. Reads `conjectures/outbox/associativity-from-units-triangle-detection.md` step by step, with most care on §2 (F* is the identity on the classes) and §4 (c a = c).*

**Verdict.** Holds, at every step I followed, and I followed §§2–4 in full. §5 was checked at the level of the steps.

- **§2: F* is the identity on the index set. Holds.** On V the classes are indexed by the transition over the generating square, a section from ⊤ to I whose fibre coordinate is g : 0 → 1. They are realised by (Σg)*G_I, by uniqueness in 6 and gluing by 7. On L the bottom family is E, the family of 0, and the transition is a section of E over i from u to j1. These are λ ; jg, by the cocartesian comparison with the identity continuation. The choice of E does not matter, since an automorphism of E takes λ to a lift over i that ends at j0, and that space is contractible because K_I(0, 0) ≡ ⊤. *F*:* pull (Σg)*G_I back to the two squares of the horizontal subdivision. Over M(p) the bottom family is E, and the transition is a section over i from u to j0, so it is λ, by the same contractibility. Over B the bottom family is constant at I and the transition is g. Transport along the vertical generator with the chain as parameter restricts to these two on the two edges. So the subdivided transition is λ followed by jg, with the right unit as base path. That is the class g in the L coordinates.
- **§3: holds.** Transport in (Σg)*G_I along every crossing is g ∘ ρ, by split transport §2, since I has both contractions. So b* is [g] ↦ [g x] in the V coordinates. b* = (h⁻¹)* F* is a bijection, without knowing (h⁻¹)* in coordinates. Right multiplication by [x] is then bijective on the substitution monoid. m x = i and (x m) x = x = i x give x m = i.
- **§4: c a = c holds.** c P = (H₀(r) / M(y)) | c(B_U), and c(B_U) is the identity arrow on r ; y in the hom, so c P ≃ H₀(r) / M(y) by the horizontal unit. Compare this with c H by the two collapses of J. Chain comparison §1 makes them detect fillers between the two outer routes, since it is an equivalence of objects and so of their arrows. *Collapsing r:* H₀(1) / M(y) = M(y), and c H reduces to the h-presentation of the identity on y, which is M(y) by the definition of M. *Collapsing y:* M(1) factors through the point, so both sides are H₀(r), and the change of presentation at y = 1 removes the same right unit. The long edge is identified by the same left and right units on both sides. So c P ≃ c H relative to the three edges, and c a = c P H⁻¹ = c.
- *d a = b d and z(a) = x: hold.* d P = F d_W and d H = h d_W, where d_W collapses r. So d a H = F h⁻¹ d H, and since H is invertible, d a = b d. Then z(a) = ρ K(b)(d B_U) = ρ K(b)(B) = x.
- *The version with z = i: holds.* σ := (1 on J, Σm on V) fixes p and q, since m fixes the ends, and so fixes r, y and t. c σ = c, since c on V factors through Σ!, and Σ! ∘ Σm = Σ!. Its measurement is ρ T(m) ∘ … = m x = i, by (3) of split transport.
- *From a to B: holds.* For maps with fixed edges, precomposition with P sends B_U to L(r, y) | B, which is (6) of chain comparison for all r, y, t. Chain §3 and the rectangle note then give B.
- *§5 (step level): holds.* W is a retract of the square, so fillers between the outer routes are unique once K ≡ ⊤, and an endomorphism of U that fixes its edges is the identity.

**Open items.** None from this note.

## Update 21: the triangle test against every family

*2026-12-29. Reads `conjectures/outbox/associativity-from-units-all-families.md`, with most care on §2.*

**Verdict.** Holds. The functoriality used in §2 is in the assumption as stated in the follow-up ("… and all this is functorial"), provided that sentence is read as a functor of ∞-categories that is compatible with restriction to the ends (F-1).

- *§1: holds.* On V, a*G and G have transitions z(a) = i and i, so they are identified by the classification of triangle detection §2. On p, the self-maps of the family of 0 : ⊤ → I over I, with the given end restrictions, are fixed by the image of the first edge. That space is contractible by the cocartesian comparison and K_I(0, 0) ≡ ⊤. So the two pieces glue by 7.
- *§2, the bottom transition of G: holds.* It is λ followed by jm, with m the L-coordinate of h*G_I. Since F* is the identity on coordinates and (h⁻¹)* is [g] ↦ [g x], m x = i, so m = x⁻¹.
- **§2, the choice of k and u: holds.** R : E → Z is induced by the square (l, id_Z), so it preserves lifts and Rj_Z = id. R s_r restricted to X ⊗ I is invertible: it is the vertical comparison of two cocartesian lifts, as in mapping-cylinder §2. So it is constant in time by 2, fixing the final end, and the path lifts to X × I by 5. u is its trace at time 0, from R(r₀ x at 0) to l r₀ x. k := R f ∘ (1 × m⁻¹) has k k₀ = R f(–, 0) = R(r₀ at 0), so u is exactly an identification k k₀ ≃ l r₀. *Check of b_k:* on X × E₀ = X × (I ∨ I), b_k is s_r on the first edge and j_Z k on the second, joined by u. Applying R gives R s_r ; R f ∘ (1 × m⁻¹ m) ≃ const ; R f ≃ R f. The trace u cancels the joint, and m⁻¹ m cancels relative to the ends. R is an equivalence on arrows over i from r₀ to t₀ (the cocartesian lift at r₀, its image in Z × I, and the identity continuation with Rj_Z = id). So b_k(transition) ≃ f over i, and then over I by 5.
- **F-1: the functoriality on composable squares. It is part of the assumption, read as follows.** The follow-up states: "A map of data in 6 … induces a map between the families over A ⊗ I. It has the given restrictions to the ends, it sends chosen lifts to chosen lifts, and all this is functorial." §2 uses three things.
  1. *Composites:* s : F(id_X) → F(k₀) comes from (id_X, k₀) and b_k from (r₀, k). Functoriality gives b_k s ≃ the map induced by the composite square (r₀, k k₀).
  2. *Homotopies of squares:* a map of data includes its commuting path. The composite has the path u, and the fixed square (r₀, l r₀) has the trivial one. These two maps of data are equivalent through u on the right-hand component. A functor of ∞-categories sends this to s_r ≃ the map induced by (r₀, k k₀).
  3. *Ends:* the resulting path b_k s ≃ s_r restricts at the final end to u. That is compatibility of the functor with restriction to the ends.

  All three hold if "all this is functorial" means: a functor of ∞-categories from data over A (maps of data with their commuting paths) to families over A ⊗ I, over the restriction to the two ends. The base here is A = ⊤ (any maps commuting with the transitions), so the restriction on preserving maps does not arise. *Repair:* say this in one sentence in the next round or erratum, since a reader could take "functorial" to mean only composites on the nose. It holds in the standard model, where the construction is the collage, functorial in the data as an ∞-functor.
- *The use of 6 over the horizontal I: holds.* The end maps are the identity and b_k. Both preserve cocartesian arrows over I: b_k does because it preserves chosen lifts. They commute with the transitions by the check above. So the corrected form of the assumption for general A applies. The pull-back along the section of triangle detection §5 is right.
- *§3: holds.* Both comparisons are the identity at o and agree on y, so the top and bottom maps agree. Since both preserve the lifts down the square, the two transitions agree by uniqueness of targets. Then uniqueness in 6 and gluing by 7. The note's closing caution, that pullback is not shown to be the identity on maps of families, is right.

**Open items.** F-1 is wording for the next round of the prompt, and belongs to the author of the follow-up.

## Update 22: the resolution, Proposition V, and step 1 of fibrations-by-lifts §2

*2026-12-29. A second reading, independent of the one in `associativity-from-units-answer-check-2026-12-29.md`, *The resolution*. It covers `conjectures/outbox/associativity-from-units-resolution.md` §§1–4, `…-lift-retraction.md` §§1–3, `…-defect-composition.md` §§1–4, the parts of the suspension and coherence notes that Update 16 read only as a plan, §4h of `associativity-from-connection.md` with Proposition V, and step 1 of `fibrations-by-lifts.md` §2. I tried to break each step. I did not find a gap in the resolution. Proposition V holds, but one sentence of its proof is wrong (V-1). Step 1 needs one more equation than it says (V-2).*

### The resolution, under 1–10 and naturality

**Verdict: holds.** The claim is that K := Hom_I(0, 1) ≡ ⊤, so (P) holds and every equation follows, in all dimensions.

1. *§1, residuals are families.* Holds. An arrow of [A, Y] with parameter T is an arrow of Y with parameter A ⊗ T, and time stays the last slot. So lifts are the original lifts at parameter A ⊗ T, and the cocartesian comparison at U → T is the original one at A ⊗ U → A ⊗ T. No tensor factors are exchanged, and no new variable goes inside a time slot. Uniqueness of lift targets uses associativity, which the follow-up answer gives under naturality.
2. *§2, D₀ as an ordinary lift.* Holds. R is the target of the lift of the contraction (a, v, t) ↦ (a, max(v, t)) of C, at the universal point of F. Restricting along L : Q → F changes only the parameter, and uniform lifts are natural in the parameter. So D₀ = R L is the target of the lift of B(id ⊗ P) with source s w, with time last. **This is what removes the obstacle at the end of the lift-retraction note.** The old vertical time of s w is now a parameter, and the source of a lift doesn't have to be cocartesian. Through the adjunction this is the lift of P in E at the source λ. λ is E's chosen lift of i, because E's lifts are defined by the same adjunction.
3. *§3, D₀ is invertible.* Holds. The map of data (⊤ → ⊤) → (⊤ → Z), with ends 1 and z, gives a section c : I → E that preserves chosen lifts at every parameter, from the identity family. So c ∘ P is E's chosen lift with source c i. Its last edge is P(x, 1) = 1, so it is constant at c(1). c i and λ are both cocartesian over i from ∗, so they are joined by a path. The lift is a function of its source, so the lift at λ ends in an arrow joined to a constant. The vertical sides are loops at 0 and 1. Their spaces are contractible by the first paragraph of endomorphisms §1, which uses only suspensions §2 and subdivision.
4. *Lift retraction §3, the left inverse.* Holds. The shape (W on top of C, glued along I) maps to V by sending W to the vertex o, where the fibre is ⊤. So by 7 the pullback is W ⊔_I F, with I the top copy in F. The two maps 1_W and y ∘ R agree on that copy because R is i there. The map G → W ⊔_I F comes from the subdivision V → (W ⊔_I C) → V, which is joined to 1_V by the unit. On the generating square, the first half gives w and the second half gives y ∘ R ∘ L = y D₀. So d₀ s = w / D₀(y). The contraction of D₀ keeps the top fixed, which is all the top collapse of W needs.
5. *Lift retraction §§1–2.* Holds. (2) is used only on squares with the prescribed edges. That is the claim that D ↦ D / N is an equivalence, and the map W → I that gives (3). The grid gives M | N ≡ V(i), up to a loop on the top edge made of unit paths. **The loop conventions agree with interval test §6.** §6 asks only that M | N be invertible as an arrow of the hom with fixed ends, and invertibility doesn't depend on paths at the ends. That §6 then lets the bottom move, while the lift-retraction note lets the top move, makes no difference.
6. *Circularity.* None found. K ≡ ⊤ is used first in coherence §3, which comes after the interval test in the order of §4. (P) is not used anywhere in §§1–3, nor in the lift-retraction note or the composition note. P-1 (Update 14) is avoided as §4.4 says: the comparison with the vertical composite goes through the rectangle, which Update 15 read.

**Without naturality (composition note).** Holds, read step by step.
- (1) D_{g f}(x) = g D_f(x) followed by D_g(f x). This comes from lifting the grid (2) column by column before composing horizontally.
- §3 is diagrammatic, and the one-sided inverses come out the right way round. From r m = 1, the first factor r D_m(z) has a right inverse. From z followed by m, projected by r, the second factor r D_m(z) has a left inverse, because the branch m is chosen after D_w(∗) and outside a subwedge through which it factors. Then r D_m(z) is invertible, and so is D_z(∗).
- The general D_f(x) follows from x followed by f.
- As the other reading says, it needs 𝒱 presentable and I κ-compact, so it does not transfer to the kernel as it stands.

### The parts that Update 16 read only as a plan

The claim for all dimensions (resolution §4.5) rests on these.
- **Suspensions §3: checked.** Each contraction step turns on one coordinate. Turning it on is min(x_k, t) with the later coordinates projected away, so x_k sits next to time. Turning coordinates to 1 is max, from right to left. With time on the left the orders reverse. The values at the fixed vertex are constant by min(0, t) = 0 and max(1, t) = 1 (the connections of 4, up to paths). For the suspension section, the steps in the two end faces die in ΣQ. For I ∨ Y I checked both restrictions and the joint. For the induction step, I ⊗ (X′ ∨ Y) = X ⊔_I (I ⊗ Y) because ⊗ preserves pushouts, and r s = 1 on X and on Y by the induction hypothesis. Wedge and suspension then preserve retractions that keep both points. All identities hold up to unit paths, which is all a retract needs.
- **Coherence §2: checked.** The boundary comparison is an induction on fibrations over the lower data. The map on the base is the previous comparison, up to unit paths. On the fibre, each top side filler gets constant end pieces attached, and that is joined to the identity by a relative unit path. The filler map is 4 itself. My remark in Update 16 still applies: "same functor on gaunt objects" means representability in the full subcategory of gaunt objects. Both shapes are gaunt once §3 has shown cubes are, and both are retracts of cubes by the item above.
- **Coherence §4, the Gray boundaries of the generators of Dᵐ ⊗ Dⁿ: holds, with a proof to write out (V-3).** Induct on n, with Dⁿ = Σ_L Dⁿ⁻¹ the quotient of I ⊗ Dⁿ⁻¹. Since ⊗ preserves colimits, A ⊗ Dⁿ is a quotient of (A ⊗ I) ⊗ Dⁿ⁻¹. The generators of A ⊗ I have the Gray cylinder boundaries by 4 and the operation comparison. By induction, with A ⊗ I in place of A, so do the generators of (A ⊗ I) ⊗ Dⁿ⁻¹. The quotient is a map of gaunt objects, so it preserves the auxiliary strict structure. It sends x ⊗ i ⊗ y to x ⊗ Σy. The image of the strict Gray boundary of x ⊗ i ⊗ y is the strict Gray boundary of x ⊗ Σy, which is a computation in strict ω-categories. The note's phrase "iterating 4 with parameters on both sides" is this argument. It needs only I on the right of A, plus the suspension convention I ⊗ B of suspensions §2.

### Proposition V (K₀′ proves associativity)

**Verdict: holds, with V-1.**
- *Is the reading of (lift) a hidden assumption of the property?* **Not in the rules. In the model, yes.** In K₀′, (lift) into ⋆ says that the restrictions to the pieces are the given families. With lifts as data, that includes the lifts (sheet §7: "its restrictions to the pieces are the given ones"). So the user can prescribe the lifts at the ends, and Proposition V prescribes identities. No rule says that two lift structures are ≡. But the soundness of this (lift) in the model needs every choice of lifts at the ends to extend to a family over I. That holds there because lift structures form a contractible space, which is the same fact that makes the clause sound. So K₀′ does not assume the property, but its (lift) is sound for the same reason. That is the honest form of "nothing traded".
- *Z → ⊤ with α(e, 1) := e is a family by units alone.* Holds. T Z ≅ Z × Hom_⊤(∗, ∗) ≅ Z, ℓ is the identity, and P is a unit translation.
- **V-1 (the last sentence of the proof).** "That argument uses (nat) only for the carrier Z, which is not over ⋆" is not right. §4's step 5 uses (con) at (mor) for z : (⊤, 1) → (Z, z) in the signature (Z : ⋆, z : ⊤ → Z), and that Z *is* an entry of type ⋆. In K₀′ this morphism needs a component carrying the lifts of ⊤ to those of Z. With the identity lifts on both, that component exists by units: z ∘ 1 = 1_z is the lift of Z at z. So step 5 goes through. The sentence should say this instead. The same goes for the instance at Z := ⊤, which needs ⊤ with its identity lifts. Nothing else in §4 uses ⋆: steps 1–4 use E's lifts and (con) at (≡) only.

### Step 1 of fibrations-by-lifts §2: does it use a pasting law in Q?

**Not a pasting law in Q. But it needs an equation between ≡-cells that "associativity and interchange inside a hom" does not supply (V-2).** P(v ; w) ≡ P(v) ; w is an ≡ between points of Q. Here P(v) ; w acts componentwise: (a ; w, k ; (w ▹ p), r′). Take the components one at a time.
- *a:* ((t ◃ ℓ) ; v) ; w ≡ (t ◃ ℓ) ; (v ; w). This is associativity for cells between maps W → E, that is, associativity of arrows of a last structure, which Proposition V covers.
- *k:* (v ; w) ▹ p is (v ▹ p) ; (w ▹ p) because maps preserve composites. Then associativity.
- *r:* an ≡ of points of Q also has to match the r components along the two paths just given. That is a cell of type ≡ between two composites of ≡-cells. On one side are cells 1–3 of the term for r with v ; w. On the other are cells 1–3 with v, whiskered by w, and then the associators. Contract o and c by (con) at (≡), as in the term description. What is left is an equation between composites of associators, of the shape of the pentagon (A', B, C with B ; C = (v ; w) ▹ p). That is an equation of (coh) one dimension up. In K₀′ it is not available before the equations are derived. r has type ≡ between cells that are not in a truncated object, so the r components can't be ignored.

**Consequence for §4h.** Route (1), Fib(X) a property in K₀′, needs this pentagon instance first. As far as I can see, two orders avoid a circle:
- (a) Route (2) for A = ⊤ alone: naturality for A = ⊤ in K₀′, then the resolution's §§1–3, then (thin). This gives every equation, including the pentagon, and then route (1) follows. But the rectangle, suspension and coherence notes use naturality at A = J and at general A (the reading of the other thread, "Assumptions of the main result"). So this order still needs route (2) at those A.
- (b) Derive the pentagon instance in K₀′ with the method of Theorem B, one dimension up. λ is cocartesian, so v ↦ λ ; v is an equivalence on homs, ≡-cells included. I have not checked whether that reduces both sides to a common cell.

**V-3 (wording).** Write the induction for the Gray boundaries into coherence §4, as above.

**Transfer note (adds to C-1).** Resolution §1 needs the residual with A on the left, Map(T, [A, X]) = Map(A ⊗ T, X). The sheet has residuals among the inputs beside the carrier (§6). Check that the side matches the convention that the parameter W stands on the left, with time last.

## Update 23: Lemma N and Proposition W

*2026-12-29. Reads §4h of `associativity-from-connection.md`, "(thin) and the clause on lifts, from K₀′", step by step, together with the parts of the interval test §1, the chain comparison §1 and `structures-over-a-base.md` §7a that it uses.*

**Verdict: Proposition W holds, with W-1 and W-2 written in.** Two things need writing in. Neither is a gap in the order of the argument.

**V-1, withdrawn.** If Z : ⋆ is a plain object carrier with no component for lifts, and the family Z → ⊤ with identity lifts is formed uniformly from Z, then the morphism z : (⊤, 1) → (Z, z) is a plain map, and step 5 of §4 needs nothing more. The current text says this.

**Lemma N: holds.**
- (e, h e) is a morphism of the signature (Z₀, Z₁ : ⋆; h : Z₀ → Z₁; e : ⊤ → Z₀) from (⊤, ⊤, 1, ∗). Its square is h ∘ e ≡ h e.
- C is the type D ≡ const_{h e}. It is a type of cells ≡ between multimaps with sources over Γ and target the carrier Z₁, so the condition of (nat) is met. (nat) holds for every term, including one that uses the family [σ] of (lift) into ⋆ and its lifts.
- At (⊤, ⊤, 1, ∗) both sides are maps into ⊤, and naturality then gives D ≡ D[⊤] ; h e, which is the constant. The instance is the right one.
- In the model this is sound for the same reason as (nat) in K₀′: lift structures form a contractible space.
- **The lemma speaks only of the family made by (lift) into ⋆ from (Z₀, Z₁, h).** Only that family is uniform in the data. See W-1.

**Step 2: holds, with W-1.** D₀ is computed in the family of resolution §2, E_res := I ×_{[I, V]} [I, G]. This is a particular family for Z = [I, I] and h = i, not the uniform one.
- **W-1.** Before Lemma N applies, E_res has to be identified with [σ] for (⊤, [I, I], i), *with its lifts*. This identification is the uniqueness in `structures-over-a-base.md` §7a. In K₀′ that uniqueness gives F ≡ [σ] "also at every entry", lifts included, provided the restrictions of F to the ends are morphisms to the given ends, lifts included. For E_res this holds. Over 0 the fibre is ⊤. Over 1, by the adjunction of resolution §1, the lifts are those of G over the collapsed vertex, and K₀′'s (lift) makes those the identity. The same applies to 0↓I in step 3. There, L(r, 1₀) = H(r) / M(1₀) is the identity up to unit cells. That suffices, because the morphism only has to carry lifts to lifts up to ≡. The resolution's own sentence "the right family is E by uniqueness with its specified data" is this step. It should be stated in Proposition W.
- *Is naturality used anywhere else in the lift retraction?* No. §1 uses the cocartesian comparison. §2 uses (2), 4, units and associativity (now from Proposition V, not from the follow-up answer). §3 uses 7, subdivision and the lifts of G over the identity at the last vertex (identities by K₀′'s (lift), or by associativity and 8). Resolution §§1–2 use none. Endomorphisms §1 uses none.
- The interval equations come out in the weak form of interval test §6. That is enough for interval test §1, as §6 says.

**Step 3: holds, with W-1.** Interval test §1 makes 0↓I → I a family with lifts L(r, y) = H(r) / M(y). It uses (Z) from step 2 and no naturality. Its fibre at 0 is Hom_I(0, 0) and its transport is (– ; i). For an arrow t : 0 → 1 with parameter S, the lift L gives the transport of 1₀ along t as 1₀ ; t ≡ t. Lemma N, with e := 1₀ and once 0↓I ≡ [σ] (W-1), gives h(1₀) = 1₀ ; i ≡ i. So t ≡ i for every t, which is (thin). Step 3 needs step 2 only for (Z). D₀ is used only through the lift retraction, which gives (Z).

**Step 4: holds.**
- The family E from ⊤ to Z with transport z is [σ] itself, so Lemma N applies with no identification. R ∘ lift(t) is made from E, its lifts, the point and t, so it is ≡ to the constant at z. That is what chain comparison §1 needs for "(t, d) is cocartesian by naturality". (p, R) carries the lift to (t, 1), which is cocartesian in I × Z.
- R ∘ j ≡ 1 is ζ ≡ 1 (Proposition V).
- With (thin), Hom(0, n) ≡ K^{×n} ≡ ⊤ in the string of n arrows. Coherence instances are images under the map from the string, so any two parallel cells ≡ between composites of a string in X are ≡. Two parallel composites of associators fall under this, and so does the pentagon.
- *Order.* Step 2 uses Hom_I(0, 0) ≡ ⊤. Endomorphisms §1 gives it, and so does chain comparison §1 without (thin). So the citation in step 4 does not run ahead of step 3.

**Step 5: holds, with W-2.**
- **W-2, part 1.** "(nat) for p" should name the morphism: (E, 1_E) → (X, p) in the signature (X : ⋆; p : E → X), with E and the string in Γ. Its cell is 1 ; p ≡ p. The type to fill is a type of cells ≡ with target over X, so it is covariant and (con) at (mor) contracts p to 1_E. What is left is cells ≡ between composites of the string t ◃ ℓ, v, w in the maps W → E, and step 4 applies.
- **W-2, part 2.** At a general t, the coherences that move t past ℓ and p, t ◃ (ℓ ▹ p) ≡ (t ◃ ℓ) ▹ p, are over t and ℓ, not over a string. But step 2 of `fibrations-by-lifts.md` §2 uses step 1 only at W := T E, t := 1, where these are units. Say that step 1 is needed only there.

**Consequence.** With W-1 and W-2, K₀′ proves (thin), every equation between cells ≡ over a string, and that Fib(X) is a property. Then the clause is a theorem (`which-rule-carries-associativity.md` §3), and the resolution applies in full. The condition left is the one the note names: the transfer to K₀ of the rectangle, suspension and coherence notes (C-1).

## Update 24: "The order of the steps", §4h

*2026-12-29. Reads the subsection "The order of the steps: no circle, and what C-1 comes to" in §4h of `associativity-from-connection.md` (PR 4407), at the four points its author named. I also read the texts it cites: `universality-from-last-structures.md` §1, `extension-by-comma.md` §2, `descent-is-effectivity.md` §§1–2, and §1 of the first answer.*

**Verdict.** No circle through (P⁺): no composite in a comma is used before (thin). **But one step is not proved in K₀′: (ext), on which (universal) at ≡ rests (X-1).** It is used before (thin) and in step 4. Points 2, 3 and 4 hold apart from this.

### Point 1: (universal) at ≡ and the source N ×_P X (X-1)

Universality §1 itself compares maps into Π_Z and cells ≡ between them. As the subsection says, it uses no composite in a comma. But Π_Z has an entry e : E ×_S X → Z, with a source N ×_P X. On the sheet that source is **derived** by (ext) (§6, line "An entry with source N ×_P X … is derived (§11, (ext))"), from `extension-by-comma.md` §2. The step to attack is that note's Lemma: "u ▹ t at (a, b, r) is the vertical arrow r_!(a) → 1_!(r_!(a)) which, after the lift of r, is the lift of r followed by the lift of 1. **By j there is one such arrow, and it is the lift of 1.**"

- The first sentence is the naturality of ℓ at the comma arrow u. The square of u is filled by c, so it is of type ≡. No pasting is involved, and (P⁺) does not enter.
- The second sentence uses the injectivity of P. That α(u) and ℓ₁ both satisfy ℓ_r ; v ≡ ℓ_r ; ℓ₁ is not enough. P(α(u)) ≡ P(ℓ₁) has to hold as an ≡ of points of Q. That includes the r component, matched along the paths for the a component (the naturality cell) and the k component (o at u, and c).
- That r component is an equation between cells ≡ in a hom of the base, of the same kind as V-2. In K₀′ it is not available before step 4. After contracting o and c, it seems to be a coherence over a string in the base: r, followed by images of vertical arrows. Step 4 would then give it. But step 4 itself uses (universal) at ≡, through the pushout I ∨ Z in chain comparison §1. There the base is I ∨ S_{n−1}, and the string in the base reaches the hom from 0 to n that step 4 is proving.
- **Uses before (thin) that this affects:**
  - the pushout W ⊔_I F of lift retraction §3, in step 2;
  - the wedge I ∨ I of the first answer §1, which gives Hom_I(1, 1) ≡ ⊤ (and Hom_I(0, 0) ≡ ⊤ at ⋆⁻), in step 2;
  - descent-is-effectivity Lemma 1, through Π(E, Z), after step 4.
- In the full kernel the equation comes from (coh), which is why the reading of 2026-12-23 had no reason to ask for it.

**Possible repairs.**
- (a) Prove that u ▹ t is invertible without the injectivity of P. For example, use a triangle identity for t ⊣ η with η ; t ≡ 1, but that is itself an equation of this kind.
- (b) Show that the r equation is a coherence over a string *shorter* than the one in step 4, so that step 4 can be done by induction with (ext) at each stage. I have not checked whether the hom reached is always a lower one.
- (c) For the uses before (thin), avoid (universal) at ≡. All the families there are made by (lift) into ⋆ from data (⊤, I, i), (∅, ⊤) and so on. A map out of the total object might be had from (effective) at ≡ proved for these alone. But (effective) is derived from (universal) too.

I have not found a repair. As far as I can see, the claim "the equation half of (coh) follows from the other rules" stands or falls with X-1, which is now the one open step.

### Point 2: Hom_I(0, 0) ≡ ⊤ from (lift) into ⋆⁻

Holds, apart from X-1. First answer §1 at ⋆⁺ uses only existence in 6, base change, and 7 at ≡ for the wedge I ∨ I. The family with fibres ∅ and ⊤ becomes ⊤ → I, so every loop at 1 is the image of 1_∗ and Hom_I(1, 1) ≡ ⊤. At ⋆⁻ the mirror argument gives Hom_I(0, 0) ≡ ⊤, with (lift) into ⋆⁻ from sheet §7, and (ext) for X ↓ N. Nothing relates the two variances: no step moves a family from one variance to the other. So `descent-is-effectivity.md` §5 and (DESC-maps) are not used. The 7 at ≡ here is (universal) at ≡, so X-1 applies.

### Point 3 (the subsection's point 2): squares in descent-is-effectivity §§1–2

Holds after step 4, apart from X-1. The squares composed there are:
- the max square I ⊗ I → I with sides c, 1, c, 1 and the unit filler, an image of a square in I;
- the squares over W ⊗ ⟦[2]⟧, images of squares in the string [2].

In a string a square is determined by its sides, because 4 identifies fillers with cells between the two routes in the hom from first to last vertex, which is ⊤. Lemma 1 also uses (universal) at ≡ for W ⊗ ⟦[2]⟧ and Π(E, Z), so (ext) again.

### Point 4 (the subsection's point 3): the two facts that replace rectangle §1

Holds.
- *Points of J.* The full image of the vertices is fully faithful over J and monic, by (eqv). J is generated by its vertices and edges, which lie in the image, so J → Im is a section and Im ≡ J. Core(J) is the set of vertices because of three facts. Endomorphism homs are ⊤, by the first answer §1 and chain comparison. Reverse homs are ∅, because an edge collapse sends i < j to 0 and 1, and arrows out of 1 stay at 1. Invertible arrows are a subobject of the endomorphisms.
- *Maps into J are determined by points.* The comparison is the identity on homs, because the homs of J are ⊤ or ∅, so the compatibility with the paths at the ends is automatic. It is an equivalence on points. The criterion of `smallest-type-theory-comparison.md` §3.1 then gives an equivalence.
- The map J ⊗ I → J for §2 of the rectangle note exists by (arrow), since every cell needed has its boundary in a hom that is ⊤.
- The remaining families over J ⊗ I use (lift) into ⋆ at →, and through it (universal) at ≡. So X-1 applies here too.

Points 3 and 4 of the subsection (Theorems F and E, so the suspension and coherence notes are not needed) are right as an order of citations, given the readings of F and E and the condition of the audit of §4b.

## Update 25: the repair of X-1

*2026-12-29. Reads "Repair of X-1" and the new point 2 in §4h of `associativity-from-connection.md` (PR 4411), with `universality-from-last-structures.md` §5 and the rectangle note §2.*

**Verdict: the repair holds. X-1 is closed.** Below are the four places I attacked.

**η ; t ≡ 1 in K₀′: holds.** Take j at the generic point t := η ∘ e of T E.
- There t ◃ uni is ≡ to the identity, by a unit, so r : a ▹ p ≡ (t ◃ uni) ; k moves to a ▹ p ≡ k. Its end k is a free entry of Q, so (con) at (≡) contracts (k, r).
- Q becomes the object of arrows a : e → e′, and P becomes v ↦ ℓ ; v. So *precomposition with ℓ* is an equivalence.
- With s such that ℓ ; s ≡ 1, Proposition V gives ℓ ; (s ; ℓ) ≡ ℓ ; 1, so s ; ℓ ≡ 1, and ℓ is invertible by (eqv).
- Unlike the Lemma of `extension-by-comma.md` §2, only the injectivity of composition is used, not of the whole of P. So no r component is compared. W is generic, so the cell is natural in e.

**Steps 1–3 of §5: no (ext) hidden.**
- Step 1 uses Π_Z := ∀(x : X → S; E ↓ x → Z), whose entry has the primitive source E ↓ x. Over A the cell c is of type ≡. A ⊗ J ≃ A because J is contractible, and E ↓ (ι_B j) ≃ E ↓ (ι_C k) is composition of r with c. Both happen inside the comma, with no transport of E.
- Step 2 maps into the pullback E_B. That is a map into a limit, not an entry with source E ×_S B.
- Step 3 uses step 1.

**Steps 4 and 5 over A, by contraction: holds.** The statement is a term over (S; x, y : A → S; c : x ≡ y; g_x, g_y; θ : g_x ≡ tr_c ; g_y), with κ pulled back along x and y. Nothing in it uses that S is a pushout. So it may be stated with y free.
- Contract (y, c) to (x, refl). Then tr_refl ≡ 1 by (con-β) for base change.
- After that (g_y, θ) is a singleton too.
- Both sides become κ|_x followed by g_x.
- The pullback's transport is the right one to use. The A-part of L is defined with it, and α is not involved.
- Step 4 on E_B uses η ∘ e_B factoring through E ↓ B as (e, b, 1), and then κ. Step 5 uses can|_{E_B} ≡ e_B.
- The short proof of step 4, which uses (effective), is rightly not used.

**Point 2, the rectangle over J ⊗ I without the total object at →: holds.** Rectangle §2 uses:
- the comma family o↓Q, from interval test §1 with (Z);
- its restrictions C₀, C₁ to the rows, and the transport h;
- R, made from id_J and the arrow family of J;
- the map J ⊗ I → J, now from (arrow);
- "6 over J" with naturality and uniqueness with the given data, which is §7a and compares classifying maps, not total objects;
- the retract argument of interval test §2, which uses lifts only.

No fibre over an inner point of J ⊗ I and no glued total object is computed. Two facts it does use: maps into J are detected at points (the subsection's point 3), and naturality over A = J, which needs the clause and so comes after step 5 of Proposition W. The order is right. The other uses before (P) are all at ≡: the pushouts W ⊔_I C and I ∨ Z, and the wedge I ∨ I.

**On the question about the audit of §4b.** The texts I know that compare the r component, through the injectivity of P, are these:
- the Lemma of `extension-by-comma.md` §2 (X-1, now after (P));
- step 1 of `fibrations-by-lifts.md` §2 (V-2, a string after contracting p);
- `fibrations-from-cells.md` Lemma 2, composition of lifts, where the comparison is over the composite of two arrows of the base, so a string.

I know of none over something that is not a string. But I have not searched the audit's deeper citations for this.

So the claim of §4h stands: K₀′, and K₀ by §4f, proves the equation half of (coh) from the other rules. The condition is the one Theorem E carries, the audit of §4b up to its deeper citations.

## Update 26: "The last step without the audit of (H)"

*2026-12-29. Checks the list in that subsection of §4h against the suspension note (§§1–4) and the coherence note (§§1–4), both read in Updates 16 and 22.*

**Verdict: the list holds, with two additions (Y-1, Y-2).** With them, the route through the two notes uses nothing beyond *The order of the steps*, and the condition on the audit of §4b falls away.

**Item by item.**
- *Families and gluing.* Suspension §1 glues two copies of S(A) along A, giving S(A) ⊔_A (S(A) ×_I E), and then uses the quotient presentation of B. Suspension §2 pulls back the endpoint family along the collapse r. Suspension §4 glues the family from id_A and A × A → A to the ones with fibres ⊤ and A. All of these are pushouts at ≡ along A or along points, or pullbacks, or (lift) into ⋆. **No total object over a cylinder at → is computed.** S(A) ×_I E is a pullback.
- *Crossings.* The displayed equivalence of suspension §1 is the chain comparison's (2), so it uses Lemma N, as in step 4 of Proposition W.
- *Full images instead of copowers: holds.* A cube is generated by its vertices and its cells of positive dimension (tensor of I's, by (arrow)). The latter lie in the full image of the vertices, because that image is fully faithful. So as in point 3, the cube is that full image. Its core is the set of vertices for three reasons:
  - distinct vertices are separated by the edge projections to I, where Hom_I(1, 0) = ∅;
  - Aut(v) is a part of End(v);
  - End(v) ≡ ⊤ by coherence §3's induction with suspensions §2.

  This replaces both the copower step of coherence §3 and the "full image and copower arguments" in the second paragraph of endomorphisms §1. For I, the full image of {0, 1} contains i. The rest of coherence §3, gauntness of homs by (1), of limits, and of the arrow object by 4, uses only (arrow) and limits.
- *Coherence §2 and §4.* (1) uses (arrow) only. The strict structure is built outside the kernel, by induction on dimension, as the subsection says. The Gray boundaries are by V-3.

**Y-1 (transport along a composite, coherence §1).** The comparison really composes the two cocartesian comparisons and reassociates "in total object and base by the same generic associativity path". In the kernel that is a comparison of Q-points, r component included. After contracting o and c, the base arrows become ℓ₁ ▹ p and ℓ₂ ▹ p, but the continuation b : p e₂ → x stays an arrow of X. So the r equation is over a *mixed* string: two images under p, then b. It is not over a string in one object, as the list says. **It reduces to one.** Glue a free arrow to E at e₂, E′ := E ⊔_⊤ I, with p′ := (p, b) : E′ → X. Then b ≡ b′ ▹ p′ and p ≡ incl ; p′, both cells ≡. Contract p′ along (E′, 1) → (X, p′) as in W-2. What is left is a coherence over the string (ℓ₁, ℓ₂, b′) in E′, which step 4 covers. The same applies to `fibrations-from-cells.md` Lemma 2, which I called a string in Update 25 without this step.

**Y-2 (the connections in suspension §3).** The contractions of cubes use min and max on I ⊗ I, "from 4". In the kernel these are maps I ⊗ I → I with prescribed sides, and (arrow) gives them once Hom_I(0, 1) ≡ ⊤, because the filler is a cell in a hom that is ⊤. So they come after (thin), which is where the suspension notes are used. This belongs in the list.
