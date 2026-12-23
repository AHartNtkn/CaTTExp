# Check: the metatheory rows for S122 and S123 (`s122-s123-metatheory.md`)

*2026-12-23, "Check the strict inner interchange proof", at the coordinator's request. The author is "Review the conservativity reduction proof". Read: §§1, 2, 4, that is, the three items of its §5, with `theorem-r-proof.md` §§4.1, 4.12, 5.0, `kernel-soundness.md` §62, and `canonicity-new-kernel-assembled.md` §§10, 13, 16, 17.3. Argument level.*

## Verdict

**All three conclusions hold, and no row fails.** Two arguments need a repair, and the repairs are written into the notes.

| Item | Conclusion | Argument |
|---|---|---|
| 1. (arrow) reduced to a closed case | **holds**, parameters included, and also in Gl | **as written it is false** (M-1): it leaves the cell r out of the data and then claims that fillers are unique. With the right closed map it is shorter |
| 2. Theorem R for first structures by the weak H4′(b) | **holds** | right in 𝒱^J. In the syntactic diagrams 𝒮^{(J)} the *existence* of the structures was not covered (M-2); a finite signature gives it |
| 3. K1 under the new Core | **holds, not circular** | (core-grpd) is used in 𝒮 and in C, and not in Gl. K1 has a proof of three lines (M-3) |

## 1. (arrow)

**What is wrong.** The note takes B_j to be ⟦Dʲ⟧ ⊗ I without its top cell, says that (s, t, p, q, r) is a map B_j → R, and that Map(K_j, R) → Map(B_j, R) is an equivalence "because the fillers of that one cell are unique, by (shape)". But r is the image of the top cell, so the data on B_j are only (s, t, p, q). And fillers are not unique: at j = 0, B₀ is two points, K₀ is I, and the claim would say that any two maps are joined by exactly one arrow. (shape) says what a filler is, and not that there is one. The sheet says the same in §6: "nothing says that r is unique".

> **M-1. The right closed map.** Let Q_j be the Steiner polygraph of Dʲ ⊗ D¹, *with* its top cell, and let c_j : ⟦Q_j⟧ → K_j := ⟦Dʲ⟧ ⊗ I be the canonical map, the old (tensor) at (Dʲ, D¹). Then (s, t, p, q, r) is a map ⟦Q_j⟧ → R, where s and t are its values on ∂Dʲ ⊗ I. (arrow) for all s, t says that restriction along c_j is an equivalence Map(K_j, R) → Map(⟦Q_j⟧, R), relative to ∂Dʲ ⊗ I.

With this the reduction is right, and every package gets easier, since c_j is itself an equivalence:
- *Parameters.* X⃗, Y⃗ and A enter through R := X⃗\A/Y⃗ only. s, t, p, q, r are one map into R, and κ₀, κ₁, κᵢ are a path of such maps over (s, t). ✓ This answers the researcher's warning.
- *Soundness.* c_j is an equivalence in C by Theorem S. The reflection C → D keeps ⊗ and equivalences, so it is one in D. ✓
- *Theorem R.* c_j is a map of constant diagrams and an equivalence, so restriction along it is one for every R in 𝒱^{J′}. (S-contr), (S-face), (S-deg) and (unit-β) follow as in the note. ✓ R is not pointwise at vertices, and this is not used. ✓
- *The displayed ∂ᵢ* differs from the boundary in Q_j by a coherence, so by a P1 value. ✓

**Gl.** The formula for Map_Gl is the one for the comma. ⊗ is componentwise there (`kernel-soundness.md` §62.2), so the C-part of K_j is Dʲ_C ⊗ I_C. Restriction along c_j is then a map of pullback diagrams with three parts, along c_j in C into R_C, along c_j in C into G R_s, and along c_j in 𝒮 into R_s. The first two are equivalences by Theorem S and the third by (arrow) in the syntax. ✓

*One thing is still needed from `canonicity-new-kernel-assembled.md` §17.3:* that the three restrictions fit together, which is that c_j is a map of Gl. That is the equation (G2) ∘ (e ⊗ e) ∘ c_C = G(c_syn) ∘ e_Q, checked on generators there. So the new argument does not replace §17.3; it is the same argument, seen through maps into R. *No circle:* the third part uses the rule in 𝒮, as every row does, and nothing is read off at closed terms.

## 2. Theorem R for first structures

**Faces.** Let U ⊂ J be an end face, j\* the restriction and Ran its right adjoint. Then j\* Ran ≃ 1. For an algebra N, the operation S(Ran N) → Ran N is the adjunct of j\*S(Ran N) ≃ S(N) → N. This uses j\*S ≃ S j\* for all objects, natural in strong maps, which is the weak form of H4′(b). ✓ A cell entry ends in the carrier, so it transposes too. ✓ So j\* is a left adjoint on algebras, and it preserves the initial one.

**Projections.** p\* has the right adjoint p\_\*, the limit along the factor. The operation on p\_\*N is the adjunct of S(p\*p\_\*N) → S(N) → N. Here the counit ε is not invertible. So for a cell entry u → v one needs u and v to be natural along the strong map ε. That is Corollary 5.0 for the terms u and v, at the earlier entries, which the induction has. ✓ *(Worth one sentence in the note.)*

**Over B.** The right adjoint is Ran N ×_{Ran(B|)} B, as in Lemma 1.2. ✓

**No vertex-pointwise H5.** Right for P4: (S-face), (S-deg) and (S-contr) use restriction, p\* and contractible mapping spaces in 𝒱^J, and existence in 𝒱^J by presentability. The rows that need values at a vertex are Img, P(A⃗), G_T(h), Core and Cell, and each has constant shapes beside its carrier. ✓

> **M-2. Existence in 𝒮^{(J)}.** Theorem R in Gl^{(J)} needs the first and last structures of 𝒮^{(J)}, the J-diagrams in the syntax. §62.2 takes them as "pointwise μΔ" and "pointwise". This fails for a first source K\X, and for a last source (K, X), when K varies along J. And 𝒮 is not presentable, so the argument for 𝒱^J does not apply.

*Repair.* J is finite, so a strong J-diagram of Δ-structures is a structure of one finite signature Δ^J in the kernel:
- a carrier X_j for each vertex, over B_j if Δ is over B;
- a map X_j → X_k for each arrow of J, with cells of type ≡ for the squares and cubes of J. An 𝔼 coordinate is contracted first (H6a);
- the entries of Δ at each vertex, with cells of type ≡ for naturality along each arrow.

If Δ is first, so is Δ^J: every entry ends in a carrier, and its sources are the values S(X)_j. If Δ is last, every entry starts from a carrier with fixed objects beside it. The value at j of a covariant expression is again covariant in the X_k: at K\X it is the finite limit over j/J, and at a nested ∀Δ′ or μΔ′ it is ∀ or μ of Δ′^{j/J}. So (form), (lift) and (unit) at Δ^J give the first or last structure in 𝒮^{(J)}, with contractible mapping spaces. ∎ *Example:* for K₀ → K₁ and Δ = (X; K\X → X) the vertex 0 is the first X₀ over X₁ with an operation from (K₀\X₀) ×_{K₀\X₁} (K₁\X₁).

The rest of the first row in Gl^{(J)}, the relative C-part over G I_syn, is then as in §62.2. Faces: Ran in 𝒮 is a finite limit. ✓ This gap is older than S122, since the sheet allowed A\X as a source before.

## 3. K1

**Where (core-grpd) is used.** The note says that it is derived and so holds in Gl, and that this is the step to check. It is not needed in Gl.
1. ⊗, × and Inv are componentwise in Gl. So a glued X has can invertible iff X_C and X_s have. In C this says that X_C is a groupoid, by Theorem 1 of `signature-places.md` *read in C*.
2. In 𝒮, Core(Y_s) has can invertible by its entries. G is only lax for ⊗, so this does not pass through G. **This is the one place where the new definition changes something:** first (core-grpd) in the syntax gives Core(Y_s) the datum Inv(ev₁), and that is a finite datum of cells of type ≡ on cotensors by I, which G preserves. So G(Core Y_s) is a groupoid.
3. So the glued core is Core_C(Y_C) ×_{Core_C(G Y_s)} G(Core Y_s), as in `canonicity-new-kernel-assembled.md` §16.

(core-grpd) in 𝒮 is a derivation in the kernel. It uses (effective) at →, whose statement and whose Gl row do not mention Core. **So there is no circle.** ✓

> **M-3. A short proof of K1.** For closed S, G(Core S) → Core_C(G S) is invertible.

*Proof.* Both sides are groupoids, the left one by point 2. A map of groupoids of C is invertible if it is one on spaces of points. The points of the left side are the closed maps ⊤ → Core S. As ⊤ is a groupoid, these are the closed maps ⊤ → S, by the universal property of the core. These are the points of G S, and so of its core. ∎

This uses no walking disks J_k, no signatures for them, and no induction on dimension. It gives P ≃ Core_C(Y_C), so Core is componentwise, as the note says. §16's way, which uses only that the map is monic, stays valid too.

**The rows that use Core.** (img): as in §16. (cells): with Cell(X) := Core([D, X]), K1 at [D, X] gives the C-part Core_C([D, X]_C), and steps 4 to 7 of §13 there apply. ✓

**Theorem R.** X ⊗ I, X × I and the target X ⊗ I are pointwise, because I is constant. So can is invertible in 𝒱^J iff it is at every vertex, and Core is pointwise. ✓

**W-1** (the cell can ; k′ ≡ 1 is to be read on the multimap (X, I ▸ X ⊗ I)) is right: as written it starts from X ⊗ I, which is no last source.

## 4. Open

1. W-1 on the sheet: "Rewrite the kernel summary sheet".
2. M-2 is new here and short. A second reading by the author of §62, "Prove the whole kernel sound".
3. The pointer in §1 for the algorithm (tensor words from the body of the derived (tensor)) is not checked here. Owner as in the note.
