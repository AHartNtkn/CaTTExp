# Tensoring two families over a base that is not a groupoid

*2026-12-23, ledger S125 (N-1 of `reviews/mates-as-an-equivalence-check-2026-12-23.md`). By "Check the strict inner interchange proof". Argument level. **Read**: `reviews/fibrewise-tensor-check-2026-12-23.md` (holds, with write-ins F-1, F-2 and T-1, listed in §5). "Family" means a covariant fibration unless the other sign is named. f ; g is f first.*

## 0. Outcome

> **Theorem T.** Let S and S′ be objects whose homs are groupoids, and U → S, V → S′ families. There is a family **U ⊠ V → S × S′** with fibre U_s ⊗ V_{s′} at (s, s′) and with transport σ_! ⊗ σ′_!. More factors go in the same way, with fixed objects among them (families over ⊤).

No rule is added. *Uses:* Theorem 14 of [`filtered-colimits-finality-lax-adjoints.md`](filtered-colimits-finality-lax-adjoints.md) §3.2, with S = S′ = Δ (§3). *Relation to C1* of `objects-from-homs.md` §4.4: §4.

*The difficulty.* The object U ⊗ V has a map to S × S′ that is not a family: a lift of σ in U and a cell of V make a square with a directed filler, where a transport needs an invertible one. So these squares have to be inverted. Then one has to compute the fibres, and the pullback of U ⊗ V to a point of S × S′ is not a tensor at first sight. Lemma 1 says that the comma version of it is one.

## 1. Pulling a tensor back along one factor

> **Lemma 1.** Let P → U be a contravariant fibration with groupoids as fibres. Then for every W the map P ⊗ W → (U ⊗ W) ×_U P is an equivalence. The mirror statement for W ⊗ P → (W ⊗ U) ×_U P holds too.

Here U ⊗ W → U collapses W.

*Proof.*
1. *W = I.* This is (C2)⁻ (`second-variance-from-the-first.md`, Corollary 3, as used in `localisation-of-families.md` §1): (U ⊗ I) ×_U P is P ⊗ I with its squares inverted at the arrows of P that are vertical over U. These are invertible already, since the fibres are groupoids.
2. *W = ⟦Dⁿ⟧ × G, for a groupoid G and any n.* Both sides preserve colimits in W: the left one as ⊗ does, the right one as (U ⊗ –) does and pullback along a contravariant fibration does ((universal) and (U1)⁻). The disk ⟦Dⁿ⁺¹⟧ is made from ⟦Dⁿ⟧ ⊗ I by collapsing ends. Step 1 applied to P ⊗ ⟦Dⁿ⟧ → U ⊗ ⟦Dⁿ⟧, which by the hypothesis for n is a base change of P → U and so a contravariant fibration with groupoid fibres, gives the step from n to n + 1. A groupoid G commutes with everything.
3. *All W.* Let Z be any object. The multimaps (P, W ▸ Z) are the maps W → P\Z. The maps (U ⊗ W) ×_U P → Z are also represented, in two steps:
   - Π → U is the last structure of an x : X → U with a map X ×_U P → Z. This is the usual function object along a fibration. So a map (U ⊗ W) ×_U P → Z is a map U ⊗ W → Π over U.
   - H is the last structure of an entry e : (U, W ▸ Π) with a cell of type ≡ between e followed by Π → U and the projection to U. Its W-points are the maps U ⊗ W → Π over U.

   Composition with the map of the Lemma is natural in W, so it gives h : H → P\Z. By 2 it is an equivalence on the cells of every dimension, over any groupoid. So h is an equivalence by **(cells)**. This holds for every Z, so P ⊗ W → (U ⊗ W) ×_U P is an equivalence. ∎

*Why in two steps.* A last entry may not start from (U ⊗ W) ×_U P directly: the extension X.N extends the carrier W and not the tensor U ⊗ W.

*In step 2 n is a variable.* The statement at n is "Inv of one map", so it is a locus in ℕ, provided that the ⟦Dⁿ⟧ ⊗ P form a family over ℕ. They do, since ℕ is a groupoid and the family D → ℕ is given: P ⊗ D is a first structure, and D is over ℕ.

## 2. Proof of Theorem T

**The object.** Let F → S × S′ be the free family on U ⊗ V → S × S′. Its objects over (s, s′) are the triples of a point x of U ⊗ V over (t, t′) and arrows σ : t → s, σ′ : t′ → s′. Consider in it the vertical arrows
```
(u ⊗ v, σ ; τ, σ′)  →  (σ_! u ⊗ v, τ, σ′)          from the lift of σ at u,
(u ⊗ v, σ, σ′ ; τ′)  →  (u ⊗ σ′_! v, σ, τ′)         from the lift of σ′ at v.
```
The first family is indexed by the tensor of the object of the (u, σ) with V, so it contains a cell for each cell of V, and the second in the same way. Let **U ⊠ V** be F localised at both.

**It is a family.** The arrows are closed under transport, which only changes τ and τ′. So Proposition B′ of `lost-results-still-wanted.md` applies, in the form of `localisation-of-families.md`, where the index of the arrows may be any object. It also says that the fibre at (s, s′) is the fibre of F, localised at the arrows above.

**The fibres.** The fibre of F at (s, s′) is the pullback of U ⊗ V along S ↓ s → S and S′ ↓ s′ → S′. These are contravariant fibrations with groupoid fibres, since the homs of S and S′ are groupoids. So are P := U ×_S (S ↓ s) → U and P′ := V ×_{S′} (S′ ↓ s′) → V. By Lemma 1 and its mirror
```
(U ⊗ V) ×_U P ×_V P′   ≃   (P ⊗ V) ×_V P′   ≃   P ⊗ P′ .
```
P is the comma of the (u, σ : t → s). The arrows to be inverted are ℓ ⊗ P′ and P ⊗ ℓ′, with ℓ : (u, σ ; τ) → (σ_! u, τ), and ℓ′ the same for V. As ⊗ preserves localisations in each variable, the result is P[ℓ⁻¹] ⊗ P′[ℓ′⁻¹]. The inclusion U_s → P, u ↦ (u, 1), has the left adjoint (u, σ) ↦ σ_! u, whose unit is one of the ℓ, and which sends every ℓ to an invertible arrow. So P[ℓ⁻¹] ≃ U_s, and in the same way P′[ℓ′⁻¹] ≃ V_{s′}. So the fibre is **U_s ⊗ V_{s′}**.

**The transport** along (σ, σ′) sends the class of (u ⊗ v, 1, 1) to that of (u ⊗ v, σ, σ′), which is σ_! u ⊗ σ′_! v by the inverted arrows. The same holds for cells. ∎

## 3. Maps out of the fibres, and Theorem 14

> **Corollary 2.** For a family T → S and an object C there is a contravariant family of groupoids over S with the fibre "maps T_s → C" at s, whose transport is composition with σ_!.

*Proof.* The object of pairs of a w : W → S and a map W ×_S T → C is a last structure, and it is a contravariant fibration with fibres the function objects of T_s and C, as T is covariant. Keep only the cartesian arrows and the invertible cells between them (Theorem A of `objects-from-homs.md`). ∎

**E_• as one family (N-1).** Let P → Δ be the family of the ordinals [m], and Pᵒᵖ → Δ that of the [m]ᵒᵖ. The homs of Δ are sets. By Theorem T there is a family over Δ × Δ with the fibres [m] ⊗ A ⊗ [n]ᵒᵖ. Restrict it to the diagonal, and call it T. Corollary 2 gives the contravariant family of groupoids of the maps θ : [m] ⊗ A ⊗ [m]ᵒᵖ → C over Δ. The conditions on θ in step 2 of Theorem 14 are properties, and by step 3 there restriction respects them. So the groupoids of the maps A → E_m are a full sub-family, and **E_• is one family over Δ.**

**The two maps out of it.**
- Let T_≤ be the full sub-object of T on the (i, a, j) with i ≤ j. If i ≤ i′ ≤ j′ ≤ j, all that lies between (i, j) and (i′, j′) satisfies the condition too. So the fibre of T_≤ is the staircase of [m] ⊗ A ⊗ [m]ᵒᵖ, with nothing missing. A monotone φ respects i ≤ j, so T_≤ is a sub-family.
- The projection that forgets j is a map of families from T_≤ to the family of the [m] ⊗ A. By the reading, §3, it is the localisation at the arrows in j. So the maps T_≤ → C that invert these arrows are the maps [m] ⊗ A → C, which are the chains of L, naturally over Δ.
- So restriction to T_≤ is a map from E_• to L_• of families over Δ. The same with i ≥ j and R_•. ∎

With this Theorem 14 holds without a condition.

## 4. The coend of `objects-from-homs.md` §4

There one needs X_n ⊗ [n] with X contravariant over Δ and [n] covariant, and then the coend. Theorem T is for two covariant families. What carries over:
- **Lemma 1 is about one factor at a time** and does not mention S. So it also computes pullbacks of X ⊗ P along commas of either factor where the fibration P → U in the Lemma is contravariant. For a contravariant X one needs the Lemma for covariant fibrations, that is, with (C2) in place of (C2)⁻, and the proof is the same.
- The fibres X_n are not groupoids there, but this is not a condition of the Lemma: only the fibres of S ↓ s are, and they are the sets of arrows of Δ.
- *Not done here:* that the family Q^ω descends to the coend.

So the external tensor over Δ × Δ, or over Δᵒᵖ × Δ, should not be the obstacle to C1. For "Extend classifiers and fibration colimits".

## 5. To be read

1. Lemma 1, step 2 (the induction) and step 3 (the two last structures).
2. §2, the use of B′ with two families of arrows, and the fibres.
3. §3, the family T_≤.

*Write-ins from the reading:*
- **F-1.** The fibres of P ⊗ D and (U ⊗ D) ×_U P over ℕ are P ⊗ Dⁿ and (U ⊗ Dⁿ) ×_U P. ℕ has decidable equality, so D = Dⁿ ⊔ D_{≠n}, and coproducts are disjoint and universal. Then the locus L contains 0 and is closed under suc.
- **F-2.** The Lemma at W₁ and at W₂, for all P, gives it at W₁ ⊗ W₂. At a groupoid G it holds by Theorem C. So it holds at G ⊗ Dⁿ, and at V ⊗ D over ℕ, as (cells) needs.
- **T-1.** §2's first family is A ⊗ I ⊗ V → F, with I in a middle gap. B′ applies to it, because its step (K2′) is Lemma 1 applied twice: the pullback is P_A ⊗ I ⊗ P_V over P_A ⊗ P_V.
- **Limit.** Lemma 1 needs P to have groupoid fibres. For U = ⊤ and P = I, the pullback is I × I and not I ⊗ I.
