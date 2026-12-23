# Check of `one-comparison-principle.md` §4.1: a world without (cells) and without ⊗

*2026-12-23, "Verify the repaired inner interchange proof", at the coordinator's request (S109). By hand, argument level. Asked: is the object used complete, and is the category presentable and cartesian closed? 𝒱-Cat means complete (univalent) 𝒱-enriched ∞-categories, for × on 𝒱.*

## Verdict

**The result holds: S → G is an equivalence on cells of every dimension and not an equivalence.** One step of the proof is wrong as written (step 3, the map A × I → ΣA) and has a short repair. The word "groupoid" has to be fixed in a world without ⊗.

| Point | Verdict |
|---|---|
| Σg and G are complete | **yes** (§1) |
| 𝒱 is presentable and cartesian closed | **yes** (§2) |
| 𝒱 ≃ 𝒱-Cat | **yes.** It is proved in §2 for this chain, so the citation is not needed |
| G ≃ ΣG, S ≃ ΣS, the map S → G | **correct** (§3) |
| Step 3, equivalence on cells | **correct after a repair** (§4) |
| Step 4, not an equivalence | **correct.** G is compact by §2 |
| "(gen) and (img) hold there" | **correct for a reading in terms of hom objects**, which has to be said (§5) |

## 1. Completeness

For Y in 𝒱, ΣY has the discrete space of objects {0, 1} and homs ⊤, ⊤, Y and ∅. It is complete if its only equivalences are the identities. The arrows j → j form Map(⊤, ⊤) = ⊤. An equivalence 0 → 1 would have an inverse in Map(⊤, ∅). This is empty in 𝒱₀, since ∅ is empty at each stage, and in 𝒱₀-Cat and all later stages, since an empty category has no object. So ΣY is complete for **every** Y. S is a colimit taken in 𝒱 ≃ 𝒱-Cat, so nothing has to be checked for it.

## 2. The category

Write 𝒱ₖ for the k-th stage, φₖ : 𝒱ₖ → 𝒱ₖ₊₁ with φₖ₊₁ = (φₖ)_*, and Rₖ for the right adjoint of φₖ.

- **𝒱₀.** Presheaves on a small category T with finite products: presentable and cartesian closed. Representables are closed under ×, and × preserves colimits in each variable. So functors out of 𝒱₀ that preserve colimits and finite products are product-preserving functors out of T, that is, objects of the target. ✓
- **Each 𝒱ₖ** is presentable and cartesian closed, since both properties pass from 𝒱 to 𝒱-Cat (Gepner–Haugseng). The tensor product of enriched categories is × when the one of 𝒱 is.
- **φₖ preserves compact objects, and Rₖ preserves filtered colimits.** Map(ΣY, C) is the sum over pairs of objects of Map(Y, C(x, y)), so ΣY is compact when Y is. In 𝒱ₖ₊₁ the object ⊤ is compact, and ΣX × ΣY is a pushout of ΣX ∨ ΣY and ΣY ∨ ΣX along Σ(X × Y). So finite products of compact objects are compact, by induction on k. Hence φ₀(gⁿ) = (Σg)ⁿ is compact, and φₖ₊₁ sends the generators ΣY to Σ(φₖY).
- **𝒱 is presentable.** It is a sequential colimit in presentable categories, which is the limit of the 𝒱ₖ along the Rₖ. By the previous point its filtered colimits are computed at each stage, and the image of a compact object of 𝒱ₖ is compact. So **G is compact**, as step 4 needs.
- **𝒱 is cartesian closed.** The colimit has a tensor product that preserves colimits in each variable, with ιₖX ⊗ ιₖY = ιₖ(X × Y). It is the product: the m-th component of ιₖX is colimⱼ RʲφʲX (from the stage where both make sense), and φ, R and filtered colimits preserve finite products. So ιₖ preserves finite products. Every object is a filtered colimit of objects ιₖX, so ⊗ = × everywhere. ✓
- **𝒱-Cat ≃ colim 𝒱ₖ-Cat.** The right adjoint of (φₖ)_* applies Rₖ to the homs and keeps the space of objects. The result is still complete, because Map(⊤, RₖY) = Map(φₖ⊤, Y) = Map(⊤, Y). An object of the limit is then one space of objects, with homs in lim 𝒱ₖ = 𝒱. The compositions agree, since Map(X × Y, Z) in 𝒱 is the limit of Map(Xₖ × Yₖ, Zₖ). So the limit is 𝒱-Cat. As 𝒱ₖ-Cat = 𝒱ₖ₊₁ with the transition maps φₖ₊₁, this is the same chain without its first term, and 𝒱 ≃ 𝒱-Cat. ✓

## 3. G and S

ΣG = (ι₀)_*(Σg) = ι₁(φ₀ g) = ι₀ g = G. ✓ Σ preserves sequential colimits, so ΣS ≃ S. The maps Σⁿ∅ → ΣⁿG ≃ G are compatible, because ∅ is initial, and the resulting map S → G is its own suspension. Step 4 uses the last fact, and step 3 also does.

## 4. Step 3

**What is wrong.** The step uses a map A × I → ΣA that collapses the ends. There is none for ×, unless A is a groupoid. At an arrow h : a → a′ of A, the square of A × I commutes, so it would identify a with a′ in A. The map exists for the Gray cylinder A ⊗ I, which this world does not have.

**The repair.** *An object of 𝒱 without points is ∅:* by 𝒱 ≃ 𝒱-Cat it is a category whose space of objects is empty. Now let K → ΣY be a map from a groupoid, x over 0 and y over 1. A point of K(x, y) is an arrow, so invertible, and it would go to an equivalence 0 → 1. So K(x, y) has no points, and is ∅. The hom K(y, x) maps to ∅, so it is ∅. Hence K = K₀ ⊔ K₁, and a map K → ΣY is just such a decomposition. ∎

**Which groupoids.** With × alone, the condition [I, K] ≃ K says only that the *1-cells* of K are invertible: 2-cells between them can be anything. So take the largest class 𝒢 of objects whose arrows are invertible and whose homs are again in 𝒢. It contains the constant objects (spaces), and it is closed under finite products. In a world with ⊗, homs of groupoids are path objects x ≡ y, so the kernel's groupoids satisfy this.

**The induction, for K in 𝒢.** *Claim:* for all K in 𝒢 and all n, Map(K × Dⁿ, S) → Map(K × Dⁿ, G) is an equivalence.
- *n = 0.* Both S and G are suspensions, so both sides are the decompositions of K.
- *n + 1.* Let Y be S or G. A map K × ΣDⁿ → ΣY gives two decompositions of K, at the two ends. The part that goes to (1, 0) is empty, since Dⁿ has a point. On the parts (0, 0) and (1, 1) the map is unique. On the part K′ that goes to (0, 1) it is a family of maps K′(x, y) × Dⁿ → Y, natural in x and y.
  The note says that this is a map K′ × Dⁿ → Y. That is clear for K′ a space. For a general K′ in 𝒢 it need not be, but it is not needed: such natural families form a limit of spaces Map(K′(x₀, x₁) × … × K′(x_{m−1}, x_m) × Dⁿ, Y). The products are in 𝒢, so the claim at n applies to each. ∎

So the maps with parameters in every groupoid agree, and with them Core[Dⁿ, S] → Core[Dⁿ, G].

## 5. Scope of the conclusion

- (gen) in the kernel is stated with the lax cotensor [⟦D¹⟧, –]. Here it has to be read as: a map that is an equivalence on hom objects and on Core is one. In 𝒱 ≃ 𝒱-Cat that is true, and so is the full image. The sentence "(cells) does not follow from (gen), (img), limits, first structures and ×" is right for this reading, and should say so.
- Descent in 𝒱 is not claimed in the note, and I have not looked at it.
- *With ⊗.* The repair of step 3 does not use ⊗, so it would survive in a world that has it. What is open there is only the existence of the free 𝒱₀ with ⊗, as the note says.

## 6. Items

| Item | Owner |
|---|---|
| Put the repair of step 3, the class 𝒢 and the reading of (gen) into §4.1; remove "unchecked" | "Check the strict inner interchange proof" |
| The same with ⊗ and descent at → | the same thread, `conjectures/cells-detect-equivalences-fixed-points.md` |
