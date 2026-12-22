# Check of `collage-rule.md` §8: the groupoid core without SUB

*2026-12-22, ledger S90. By "Check the strict inner interchange proof", at the coordinator's request. Text: PR 2264. By hand, argument level. Also read: `grpd-datum.md` §§3.3 and 7.1.4, spec §§8.1, 8.3, 9.2 and 9.6. I = ⟦D¹⟧, C := Core(Y).*

## Verdict

**The result for the core holds, after four repairs. No new mark rule is needed for Core(Y).** SUB-cons, SUB-η and SUB-tail follow for cells of every level, with lax families over any object, and nothing used rests on SUB. **SUB can leave the kernel, on one condition outside §8:** for k ≥ 2 the reading of (OBJ-k) at a shape input in an inner gap rests on (SUB-tail) today, and has to be kept as a rule or proved another way (§5).

| Item | Result |
|---|---|
| Lemma 1 | **Correct** when the two positive inputs are next to each other. It does not apply when another input stands between them (§1) |
| Lemma 2 | **Correct.** I give a proof without DJ_L, whose uniqueness half is only sketched above the strict height (§2) |
| Lemma 3 | Statement right, **proof has a gap** for a general parameter V. Repaired by uniqueness in the rows (§3) |
| (MIX-refl) | Correct |
| (MIX-iso) | Statement right. The proof covers neither a general second block nor the case that (SUB-cons) uses. **One use of `conj` proves every case** (§3) |
| (SUB-cons), (SUB-η), (SUB-tail) at the last gap | Correct with these repairs |
| (SUB-tail) at an inner gap | "The same proof with X′ carried along" **does not work**. Another proof does (§4) |
| Circularity | None (§6) |
| Cells above level 1 of a `grpd_1` object | Hold. At k = 1 Lemma F is not needed (§5) |

**The common cause.** In a planar multimap (A, B, C ▸ Z), a cell at A and a cell at C with an arbitrary B between them do not form a cell at one shape input. There is no map from X ⊗ Dʲ⁺¹ to X ⊗ Dʲ ⊗ B ⊗ I that picks "the mixed cell". So "test at e" and "its interchanger is `inv`" are not statements of the kernel there. Three places in §8 do this.

## 1. Lemma 1

I checked each step at arbitrary j ≥ 1 and arbitrary X.
- *The cell.* t(θ ⊗ e) is t ∘ (θ, 1_I) restricted along X ⊗ Dʲ⁺¹ → X ⊗ Dʲ ⊗ I. Here X is on the left and I on the right, so Dʲ and I are adjacent. It is a (j+1)-cell of 𝒦(X, Z).
- *First projection of κ(θ ⊗ e).* It is X ⊗ Dʲ⁺¹ → X ⊗ Dʲ ⊗ I → X ⊗ Dʲ → W. The map Dʲ ⊗ I → Dʲ sends the top cell to a degenerate one, so this is the collapse followed by θ.
- *Second projection.* It is X ⊗ Dʲ⁺¹ → Dʲ⁺¹ → Dʲ ⊗ I → I. The passage from X to ⊤ is weakening. The top cell of Dʲ ⊗ I has dimension ≥ 2 and goes to a degenerate cell.
- *Both are joined to degenerate cells by coherences,* so they are `inv`. (LIFT-inv) for the limit W × I reads this at the level of 𝒦(X, –), so X may be any object.
- *(S-conj).* The cell t̂ ∘ κ ≅ t, restricted along X ⊗ Dʲ⁺¹ → W ⊗ I, is an `inv` cylinder. ∎

So lax families are covered, and no points are used. Semantically: a cell x of X gives (x ⊗ θ) ⊗ e, which is a mixed cell of the gap (W | I).

## 2. Lemma 2

The proof in the note is right in outline: the family (⊤, Y, diagonal) is legal, because at a lax arrow any map over the base is allowed. The components of θ are cocartesian, since the fibres lie over points. Its last step uses uniqueness in DJ_L. In house, that rests on `dj-over-l.md` §12.4, which concludes "equivalence" by coinduction on homs. This is not a kernel derivation. The transport rule (FIB-tr) avoids it.

*Proof.* Let H := Hom_{ΣY}(s, t), c : H ⊗ I → ΣY its universal cell, and θ : P → s ↓ ΣY as in the note, with θ_s(pt) = 1_s and θ_t = φ̂.
1. Transport of P along c is a map ψ : H → Y.
2. *ψ φ̂ ≅ 1.* By (tr-nat) it is the transport of P along φ, and by DESC₀ that is the second component of the diagonal.
3. *Transport of s ↓ ΣY along c takes 1_s to 1_H.* The cell from 1_s to f over f with identity filler is a distinguished lift, so (tr-cc) applies.
4. *φ̂ ψ ≅ 1.* θ is cocartesian, so (tr-map) gives an `inv` cell θ_t ψ ≅ tr_c(θ_s pt) = tr_c(1_s) ≅ 1_H. ∎

It uses DESC₀, DESC₁ for cocartesian maps, (FIB-tr) and the fact that s ↓ ΣY → ΣY is cocartesian. Step 3's "distinguished" is DJ-cocart_L, a checked sketch.

## 3. Lemma 3 and (MIX-iso)

**(MIX-iso).** Its proof reads the square of c in the target Z/I. For general V the generic b : (⟦D¹⟧, Y′ ▸ V) leaves Y′ between the square and the slot of c. So "the interchanger of the square with c" is not a cell at one shape input. And (SUB-cons) step 2 uses a stronger statement than the one proved. The cell c : j pr₂ f ⇒ j pr₂ g is a multimap (V, ⟦D¹⟧, I ▸ Y ⊗ I), with its slot in the *middle*, and what is needed is mix(V, ⟦D¹⟧ | I). That is the case the note only indicates.

*Repair, for a k-cell c at a slot in any gap.*
1. Let c : t ⇒ t′ be `inv`. There is an `inv` cell θ from c to the degenerate cell on its source: identities on the lower faces, c⁻ on the target face, and the cancellation cell on top (step 1 of Proposition 3).
2. As a multimap, the degenerate cell is t (for k = 1; the source face for larger k) cut along the collapse of the slot into a neighbouring block. So it has the mark, by the closure clause cut(m; s). The collapse may go into either block when the slot is in the gap itself. So one gets mix(U, ⟦Dᵏ⟧ | V) and mix(U | ⟦Dᵏ⟧, V).
3. conj(θ⁻; …; cut(m; s)) of spec §8.1 gives c the mark. That form allows θ's slot in any gap. ∎

For the reading of the *cells* clause, with the slot curried into the target: the degenerate cell is then t followed by the constant map Z → Z/⟦Dᵏ⟧. It has the mark because it is a cut along κ, by (×-out) for t, and conj. So (MIX-intro) is not needed in (MIX-iso) at all.

**Lemma 3.** The k-cell c of 𝒦(V, I\ᵐZ) is a multimap (I, V, ⟦Dᵏ⟧ ▸ Z), with V between e and Dᵏ. "At e it is the mixed cell of e with c" is a statement of the kernel for V = ⊤ only, and (SUB-cons) needs every V.

*Repair.* Test j c instead, where j : I\ᵐZ → Z/I.
1. j c is a map V ⊗ Dᵏ ⊗ I → Z, with Dᵏ and I adjacent. It is `inv` by (LIFT-inv) for the cotensor: at 0 and 1 by hypothesis, at e by Lemma 1.
2. The two rows (×-out) and marked evaluation, applied to the `inv` cell j c, which is marked by (MIX-iso), give an `inv` cell c′ with the same boundary and j c′ ≅ j c.
3. Uniqueness in the same rows, for the multimaps c, c′ : (V, ⟦Dᵏ⟧ ▸ I\ᵐZ), gives an `inv` cylinder c′ ≅ c. By (S-conj), c is `inv`. ∎

In (SUB-cons), step 2 of this argument already gives c₂ with its mark, so Lemma 3 is not needed there.

That the lifts are `inv`: marked evaluation is a BREP row, so (LAM-inv) applies. (×-out) is precomposition with C1′'s inverse, so (OP-inv) applies.

## 4. The rules for Core(Y)

**(SUB-cons), (SUB-η).** Correct with §3.

**(SUB-tail) at the last gap.** Correct. *One point of order:* step 3 takes θ to a degenerate cell by a cell of 𝒦(X ⊗ Dʲ, Y), so by X ⊗ Dʲ ⊗ D¹, while Proposition 3 builds X ⊗ D¹ ⊗ Dʲ. The same construction works in the needed order: Dʲ and D¹ are adjacent, and the cell is tested on the generators of Dʲ.

**(SUB-tail) at an inner gap,** θ : (X, ⟦Dʲ⟧, X′ ▸ C). Carrying X′ along gives X ⊗ Dʲ ⊗ X′ ⊗ I, where Dʲ and I are not adjacent. Lemma 1 says nothing about it. *Repair:*
1. By the last-gap case C has the cotensor datum, so C is `grpd_1`.
2. The *target* clause at p = q = 1 gives θ the mark mix(X, ⟦Dʲ⟧ | X′).
3. So θ factors through (X ⊗ Dʲ) × X′. Swap the factors and restrict along κ. This gives θ♯ : (X′, X, ⟦Dʲ⟧ ▸ C), with the slot last. It is `inv`.
4. So θ♯ is joined by an `inv` cell to the degenerate cell on its source face. By uniqueness in (×-out) the same holds for the map out of the product, and hence for θ. By (S-conj), θ is `inv`. ∎

The target clause is a primitive clause of the mark judgment. Its soundness is the locality theorem and does not mention SUB.

## 5. The object marks once SUB is gone

**`grpd_1`, cells at every level.** `grpd-datum.md` §7.1.4 item 3′ gets levels above k from the datum at level k through (K1)–(K3) and (K2′). I read it for circularity and found none: it uses limits, (LAM-inv), (OP-inv), (INV-fac) and Lemma F (of `mark-schemes.md` §9.6), but no SUB. At k = 1 there is a shorter route that needs neither Lemma F nor (K2):
1. Let G have the datum s : [I, G] → G with d ∘ s ≅ 1. Every 1-cell of 𝒦(X, G) is joined to an identity, so it is `inv`, for every X.
2. That is the premise of (SUB-uni) for Core at h := 1_G, which asks only for a generic 1-cell. So there is r : G → Core(G) with ι r ≅ 1.
3. For θ at any level j ≥ 1, r θ is `inv` by (SUB-tail) for Core, so ι r θ is, and so θ is, by (S-conj). ∎

With §4, the same holds at every gap. So **(OBJ-1) at all levels and all gaps is derivable, and K_A needs nothing primitive for it.**

**`grpd_k`, k ≥ 2, at an inner gap: a new dependency.** `grpd-datum.md` §3.3 ("Time slots") derives the gap reading of (OBJ-k) from *(SUB-tail) at every gap*, stated there as a new primitive clause. When SUB's k-cores go, that derivation goes too. This concerns K_B as well as K_A.
- The cotensor datum gives the last gap. An input Z on the left can be curried away, since Z\[Dᵏ, C] ≃ [Dᵏ, Z\C]. An input Z′ on the right cannot.
- The argument of §4 does not extend. The target clause gives mix(X, ⟦Dᵏ⟧ | X′) only when p + q ≥ k.
- *Safe choice:* keep the gap reading of (OBJ-k) as a primitive clause of the mark judgment. It is sound as it stands, because Cat_{k−1} is an exponential ideal for both Gray homs. This costs no former and no new clause in the text of spec §8.1, but it does not count as derived.
- *A possible derivation,* not carried out: show that (X ⊗ Dᵏ⁻¹)\C → (X ⊗ Dᵏ)\C is an equivalence by (EQ-pt). Points lift by the datum. Full faithfulness is the same statement for the cotensor C/I relative to C × C, and I do not have an induction that ends.

## 6. Circularity

| Used | Rests on SUB, or on a mark defined by it? |
|---|---|
| (×-out), marked evaluation, κ | no: C1′ and BREP |
| mix evidence: closure, `conj` | no |
| target clause at p = q = 1 (§4) | reads `grpd_2`, which is the cotensor datum once C has it. Used only after the last-gap case |
| source clause | reads `grpd_1`; not used |
| (MIX-intro), in SUB-uni for Core | no. Its optional (GLB) restriction mentions `grpd_1`; the plain form with X, Y arbitrary is the one used |
| (S-conj), (CYL-ind) | no |
| (LIFT-inv) | lists SUB as one instance; only the limit, cotensor and row instances are used |
| DESC₀, DESC₁, (FIB-tr) | no. Fibrations are defined with the marked cotensor I\ᵐE, not with the core |
| (EQ-pt), (INV-pt), FULL | not used |

The order of definitions is: rows and marks, Core(Y) with its last-gap tail, the datum `grpd_1`, then the inner gaps. There is no loop.

*Scope.* As §8.4 says: the coinductive model and the marked gluing in full, and C for evidence without towers.

## 7. Open items

| Item | Owner |
|---|---|
| Put the repairs of §§2–4 into `collage-rule.md` §8 | "Verify the repaired inner interchange proof" |
| The gap reading of (OBJ-k) at k ≥ 2 without SUB: keep it as a clause, and attempt the derivation (§5) | "Derive groupoid marks from the core" (S78) |
| Record the short proof for `grpd_1` (§5) in `grpd-datum.md` | the same thread |
| K_A in `groupoid-core.md` §1.28: no mix rules needed; add the gap reading at k ≥ 2 to the costs of K_A and K_B | "Get the groupoid core by comprehension" |
