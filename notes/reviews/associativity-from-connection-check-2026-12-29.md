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
