# Canonicity and conservativity rows for the changed §6 (S122, S123)

*2026-12-23, thread "Review the conservativity reduction proof", at the coordinator's request. Argument level. **§§1, 2 and 4 are read** (`reviews/s122-s123-metatheory-check-2026-12-23.md`): the conclusions hold; M-1 to M-3 are written in. The sheet changes are PR 3626 (S122: one condition on signatures, carriers over an object in place of a displayed base, Core without the `grpd_k` clause), PR 3632 (S123: (arrow) in place of (tensor) and of disks as inputs), and PR 3634 (S124, §7, not covered here). "Conservativity" means here the soundness rows of `kernel-soundness.md` S.2 and the Theorem R rows of `theorem-r-proof.md` S.3. "Canonicity" means the rows in Gl, T5 included.*

## 0. Result

| Change | Soundness (C, D) | Theorem R (𝒱^J) | Canonicity (Gl) | New input? |
|---|---|---|---|---|
| (arrow) (§1) | Theorem S at (Dʲ, D¹), after currying | the (shape) package of §4.13 at (Dʲ, D¹), after the currying of §4.12 (a) | a pullback of three restrictions, each an equivalence | no |
| one condition (§2) | algebras for any S, coalgebras for a colimit-preserving S | P4 with the weak H4′(b) of H-1. Being pointwise at vertices is not needed | the fibre arguments of CN §§10.4, 10.6, with any covariant source for first structures | no |
| carriers over an object (§3) | structures in the slice over B | P4 in slices | the same, in the slice over the glued B | no |
| Core (§4) | a last structure of the new kind. That it is the core is (core-grpd) | P4 for last structures; pointwise, since I is constant | the glued last structure, which is componentwise by K1 | no |

**The point to check first, the parameters of (arrow).** The researcher's note warns that (arrow) has parameters (X⃗, Y⃗, A, and s, t, p, q) and comparisons that depend on them (κᵢ, moved along κ₀ and κ₁), while (tensor) was the closed statement Inv(c) at constant shapes. **This adds no input.** The parameters enter only through one object, the residual R := X⃗\A/Y⃗, because a cell in the gap after X⃗ is a cell between maps into R. The data (s, t, p, q, r) is a map out of one constant object ⟦Q_j⟧, and the comparisons are the fibre of restriction along a constant map ⟦Q_j⟧ → ⟦Dʲ⟧ ⊗ I. So every package is the one for (lift) at the closed list (Dʲ, D¹), which is the Proposition of `reviews/free-arrow-check-2026-12-23.md` §5. The details are in §1.

## 1. (arrow)

**The closed form.** Write K_j := ⟦Dʲ⟧ ⊗ I. Let Q_j := Q_{j,1} be the Steiner polygraph of Dʲ ⊗ D¹, with its top cell (top of Dʲ) ⊗ i, and let c_j : ⟦Q_j⟧ → K_j be the canonical map. *(M-1: an earlier version left out the top cell, and with it r, and claimed that fillers are unique. That is false.)* Then:
- a j-cell c : s → t between multimaps (X⃗, I, Y⃗ ▸ A), in the gap after X⃗, is a map K_j → R with R := X⃗\A/Y⃗. This is Gray-biclosure, by the residual case of the input rule, which is a separate rule and has its own rows;
- (s, t, p, q, r) is a map ⟦Q_j⟧ → R, with s and t its values on ∂Dʲ ⊗ I and r the value at the top cell. The faces of the cylinder data are literally s[0], s[i] and so on, so p and q need no move (`reviews/free-arrow-check-2026-12-23.md` §5). The displayed ∂ᵢ differs from the boundary of the top cell of Q_{j,1} only by a coherence, since two displays give equivalent rules (F-3 there). So r is a filler of that boundary, up to a P1 value;
- (arrow) says that restriction along c_j, Map(K_j, R) → Map(⟦Q_j⟧, R), is an equivalence relative to (s, t), and (unit) says that its fibres are contractible. κ₀, κ₁ and κᵢ are the components of a path in the fibre, and the moves in κᵢ are along the earlier components.

**Soundness in C and D.** c_j is an equivalence in C by Theorem S (Steiner 2004, Campion; `shape-form-metatheory.md` §1, read), so restriction along it is one, for every R. The citations are those of the old (tensor) row at (D¹, Dʲ). The reflection C → D keeps ⊗ and equivalences, so the row holds in D.

**Theorem R.** At a shape J′ the data are the parameters in 𝒱^{J′}, and with them R, a P2 value (§4.12 (a)), and a map ⟦Q_j⟧ → R. The solutions are the maps K_j → R with a path from their restriction. ⟦Q_j⟧ and K_j are **constant** in J′, and c_j is an equivalence, so restriction along it is one for every R. *(S-contr)* holds: the solution space is a fibre of an equivalence. *(S-face), (S-deg):* the currying is natural in J′ (Lemmas 1.2 and 1.3), and so is restriction along a constant map. *(unit-β):* on the data with c ≡ [p, q, r], prescribe the constant path, and extend by the relative Lemma S. This is the (S-contr) bullet of §4.13 with Campion's polygraph replaced by Q_{j,1}. **H-1 does not enter,** because only maps out of constant objects are used, and R need not be pointwise at vertices.

**Canonicity (Gl).** For glued objects, Map_Gl((K_C, K_s, e), (R_C, R_s, ρ)) = Map_C(K_C, R_C) ×_{Map_C(K_C, G R_s)} Map_𝒮(K_s, R_s). Glued free shapes, their tensors and pushouts are componentwise: colimits in C ↓ G are, and the glued tensor has the C-part K_C ⊗ I_C (Lemma L, (G2)). And c_j is a map of Gl, by the check on generators in CN §17.3. So restriction along the glued c_j is the pullback of three restrictions:
- in C, along c_{j,C}, into R_C, which is an equivalence by Theorem S;
- in C, the same restriction into G(R_s), an equivalence by Theorem S;
- in 𝒮, an equivalence by (arrow) in the syntax.

A pullback of equivalences is an equivalence. So (arrow) holds in Gl^{(J′)}, and the glued value of [p, q, r] has syntactic part [p, q, r]. *This is CN §17.3 (c_j in Gl) seen through maps into R. The right factor of m is not needed, since ⊗ is componentwise in the comma.* The derived (tensor) and (shape) are bodies, covered by Theorem′ with plain replacement. The currying uses glued residuals, which are H3 for Gl (`kernel-soundness.md` §62).

**The algorithm** (a pointer for `canonicity-algorithm.md`). The three β cells [p, q, r][0] ≡ p, [p, q, r][1] ≡ q and [p, q, r][i] ≡ r are the reduction rules for a closed [p, q, r] put at the cells of I. The condition of §7.6 (a), that canonical values of a tensor are m-words, now concerns the derived (tensor). It holds if its body reduces to (arrow) and residual lifts, which I have not checked.

## 2. One condition on signatures

A first entry ends in a carrier, (F⃗ ▸ X), where the Fᵢ are any covariant expressions. A last entry starts from a carrier with fixed objects beside it, (K⃗, X, K⃗′ ▸ F) or with X.N.

**Soundness.** For first structures, the forgetful functor from algebras of any functor creates limits. With cell entries these are inserters and equifiers, which are also created. Every former is accessible (the accessibility lemma of S.4), so the category is complete and accessible, and it has an initial object (Adámek–Rosický 2.72). For last structures, the source K⃗ ⊗ X ⊗ K⃗′ (or K⃗ ⊗ X.N ⊗ K⃗′) preserves colimits, so colimits are created, and presentability gives the terminal object. This is the argument of `reviews/first-and-last-comparison-check-2026-12-23.md`, read.

**Theorem R.** (S-face) and (S-deg) need the first or last structure in 𝒱^J to be preserved by restriction to end faces and by p*. *First:* restriction and p* have right adjoints, Ran along the face and p_*. These lift to algebras, because restriction and p* commute with every former. That is the weak H4′(b) of H-1 (`theorem-r-proof.md` §5.0, as restated), and it holds for every covariant expression, including K\X with K varying. For p* the counit p*p_*N → N is not invertible, so a cell entry u → v also uses that the terms u and v are natural along it (Corollary 5.0 at the earlier entries). So restriction and p* are left adjoints on algebras and preserve initial objects. *Last:* the lemma on last structures (§4.1), whose extension by ∅ works because K ⊗ ∅ = ∅. **So the vertex-pointwise H5 by the relative Ran is not needed, and P4 holds for the whole grammar.** This matters because a first source may now be K\X with K varying, which is not pointwise at vertices. *In 𝒮^{(J)}*, which Gl^{(J)} needs, existence is by the finite signature Δ^J of diagrams of structures (M-2 of `reviews/s122-s123-metatheory-check-2026-12-23.md` §2).

**Canonicity.** *First:* the glued initial structure over the syntactic one, U_s, is the initial algebra in the slice C/G(U_s) of the glued source's C-part, which is accessible (CN §10.6, first bullet). It is initial among all glued algebras, because base change along G(rec) sends algebras to algebras for any source. *Last:* CN §10.4 and §10.6 as they stand, with U-3's step 2 for X.N, and K_C ⊗ – preserving colimits for the fixed objects.

## 3. Carriers over an object

A carrier X over B, with p and the cells o, is the old displayed base t made into entries, with t := (B, the w's). Structures are algebras in C/B, and morphisms preserve p and o, so they are morphisms over t. All rows are the old ones in the slice: soundness in C/B, which is presentable; Theorem R in 𝒱^J/B; and canonicity in Gl/B_Gl, with the fibre over G(U_s) taken over G(B_s). The refused case (z, then p : X → A of another kind) is outside the condition, so no row is needed.

## 4. Core

Core(Y) := ∀(X; ι : X → Y; k, k′ : X × I → X ⊗ I; k ; can ≡ 1; can ; k′ ≡ 1) is a last structure of the new grammar. X × I is X.N with N := I → ⊤, and X ⊗ I is a μ with X in its sources. **W-1, for the sheet:** the cell can ; k′ ≡ 1 is between maps out of X ⊗ I, which is not a last source. Read it on the multimap (X, I ▸ X ⊗ I), with I as a fixed object beside X, which is how the grammar allows it. Say so.
- *Soundness.* It is a last structure. It is the core because, in C, can is invertible iff X is a groupoid (`signature-places.md` Theorem 1, now (core-grpd), derived from (effective) at →).
- *Theorem R.* P4 for last structures. The object source I is constant, so Core is also pointwise at vertices, which P8′'s rows for (img) and (cells) use. P8′'s Core bullet, written in after H-4, should now read "a last structure with the constant I", in place of the last groupoid with Inv(ev_k).
- *Canonicity.* The glued last structure is (P, Core(Y_s), x), with P the last C-structure over G(Core Y_s). By K1 (`canonicity-descent-and-image.md` §2.2), G(Core S) → Core(G S) is invertible at closed S, so P = Core(Y_C) there and Core is componentwise, as the (img) and (cells) rows need. **K1 under the new definition** (M-3 of `reviews/s122-s123-metatheory-check-2026-12-23.md` §3): G(Core S) and Core_C(G S) are groupoids, and both have the closed maps ⊤ → S as points, since ⊤ is a groupoid. So the map between them is invertible. That G(Core S) is a groupoid uses (core-grpd) *in the syntax*, and that G preserves Inv(ev₁). (core-grpd) is not used inside Gl, so there is no circle.

## 5. Rows that need a reader

Items 1 to 3 (§1, the Theorem R part of §2, and §4) are read in `reviews/s122-s123-metatheory-check-2026-12-23.md`. Left: M-2 there, existence in 𝒮^{(J)}, by "Prove the whole kernel sound".

§2's soundness and Gl rows, and §3, are the old rows restated, and need no new reading. W-1 is for the sheet, owned by "Rewrite the kernel summary sheet". The algorithm pointer in §1 is for the canonicity algorithm's author.
