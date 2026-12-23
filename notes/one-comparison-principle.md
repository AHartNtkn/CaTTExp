# The comparison rules, with and without "an object is its cells"

*2026-12-23, ledger S109. Thread "Check the strict inner interchange proof", at the coordinator's request. Argument level. Read, and it holds, with small points (`reviews/one-comparison-principle-check-2026-12-23.md`). Second version: it answers the coordinator's question what the kernel looks like with the rule (cells), and it repairs the reduction of (prod), in which "Verify the repaired inner interchange proof" and I found the same gap. (prod), (full), (img), (gen) are as in `rules-from-wanted-results.md` §7. (C2) is in `universality-new-kernel.md`.*

## 0. Answer

> **(cells)** A map is an equivalence if it is one on cells of every dimension.

1. It has a finite form (§1), and it is a wanted result in its own right ("an object is its cells", now a row of `wanted-results.md`). It is not Whitehead's theorem: for groupoids the premise in dimension 0 is already the conclusion, and nothing is said about homotopy groups.
2. **It replaces (gen).** Then (full) is a theorem, and what is left of it as a rule is (img) alone: *the objects of Img(g) are the given ones.*
3. **It does not make (prod) go away.** It reduces (prod) to one case: B ⊗ K ≃ B × K for a groupoid K and any B, with the unit law (§3). Two groupoids are not enough, as far as I can see.
4. **I recommend the set B of §2:** (prod) in its general form, (img), and (cells). It has the same size as the present set, each rule says one thing that a user can read, and it proves more.
5. (cells) holds in the inductive and in the coinductive model, and I see no obstacle for canonicity (§§4, 5).

(C2) is a theorem in both sets. No statement covers (prod) and the rest: the model 𝒬 of `product-comparison.md` §1 satisfies (cells), (img) and (gen) and refutes (prod).

## 1. The rule

**Before the rule.** It needs these terms, all from the rule for universal objects:
- ℕ, a first structure;
- the disks as one family over ℕ, with I = ⟦D¹⟧:
  ```
  D := μ( X over ℕ;   o : ⊤ → X over 0;   s, t : ℕ → X over succ;
          c : X ⊗ I → X over succ (from the ℕ of X);   c at 0 ≡ s,   c at 1 ≡ t )
  ```
- for an object X, the family of its cells [D, X] over ℕ: maps W → [D, X] over ℕ are maps W ×_ℕ D → X, a last structure with an entry of shape (F);
- Core.

That the fibre of D at n is the disk Dⁿ is a theorem (`wanted-rows-derivations.md` §1). It uses descent for ⊤ ⊔ ℕ. The *statement* of the rule does not use descent.

```
(cells)   arity:   X, Y : ⋆,   f : X → Y,   e : Inv( Core[D, f] : Core[D, X] → Core[D, Y] )
          type:    Inv(f)
```

- *Why Core.* Without it the premise at 0 is f itself, and the rule is empty.
- *What the premise says.* For every n, the groupoid of n-cells of X maps by an equivalence to that of Y. A user proves it by induction on n, or for all n at once.
- *Converse:* formal, since everything in the premise is a functor of f.
- *It is not an infinitary rule.* It has one premise, over ℕ. It also does not say that a cell with an infinite tower of inverses is of type ≡. The inductive model satisfies the rule and has such cells (§4).

> **Proposition 1.** (cells) gives (E′), and so (gen).

*Proof.* Let f : M → B be fully faithful, and let Core(B) → B lift to M. Then Core(M) ≃ Core(B), since f is monic. By full faithfulness [Dⁿ⁺¹, M] ≃ M² ×_{B²} [Dⁿ⁺¹, B]. Core preserves limits, so the map on cores is an equivalence at 0 and at every n + 1. As ℕ ≃ ⊤ ⊔ ℕ, it is one over ℕ. ∎

*The converse* holds for objects of a given finite dimension: compare cores, then homs over the cores (`wanted-rows-derivations.md`, Corollary 2), and so on n times. For a general object this does not stop, and I know no other proof.

## 2. The two sets side by side

| | **A: now** | **B: with (cells)** |
|---|---|---|
| the tensor | (prod): P(A₁, …, Aₙ) ≃ A₁ × … × Aₙ | the same |
| full images | (full): k : G → Core(X) is invertible iff h : Img(g) → X is | (img): Inv( G → Core(Img(g)) ), for g : G → L with G → Core(L) monic |
| objects and cells | half of (full), as (gen) | (cells): Inv(Core[D, f]) gives Inv(f) |
| operation symbols | (prod) at n = 0, 2; (full) in two directions | (prod) at n = 0, 2; (img); (cells) |
| theorem in one, rule in the other | (img), (gen) are the two directions of (full) | (gen), by Proposition 1; then (full) |
| proves that a map bijective on cells of every dimension is an equivalence | for objects of a given finite dimension | in general |
| what has to exist before the rules | I, Core, Img | also ℕ and D |
| (C2), (COLL′), full faithfulness on objects | theorems | theorems |

**What is left of (full)** in B is a rule about *existence*: objects can be selected. Its content is that every monic family of objects is the family of objects of some full sub-object (`reviews/img-derivability-2026-12-23.md`, Proposition 1). (cells) says when two objects agree and cannot build one. So (img) does not follow from (cells) by any argument I see. The signature of Img(g) does not change.

**Which is simpler?**
- *Number:* the same, one rule more in name and the same number of operation symbols.
- *Each statement:* (cells) and (img) are one sentence each. (full) is one sentence that needs Img, Core, X, k and h, and it is in fact two operations.
- *Unity:* in A the two halves are "Core and full image are inverse". In B this is a theorem.
- *Cost:* the arity of (cells) mentions ℕ and D. These are terms built by an earlier rule, not new formers.
- *Strength:* B is at least as strong. I do not know that it is strictly stronger (§4).

By standard 14 the reason for B is that its extra strength is a result users want. If that row were dropped, A would be the better set.

## 3. What (cells) says about (prod)

> **Theorem 2.** Suppose descent, (img), (cells), the unit law, and
>
>     (prod-K)    B ⊗ K ≃ B × K   for every B and every groupoid K.
>
> Then P(B, W) ≃ B × W for all B and W.

*Proof.* Let Z be any object. Let X be the function object for ×, whose W-points are maps B × W → Z, and Y the object whose W-points are maps P(B, W) → Z. Let f : X → Y be restriction along P(B, W) → B × W. If f is an equivalence for every Z, the theorem follows by Yoneda. By (cells) it is enough to compare points for W = K ×_ℕ D, with K a groupoid over ℕ.
1. *P(A, Dⁿ) ≃ A × Dⁿ for every A,* by induction on n. For n = 0 it is the unit law. For n + 1, apply (C2) to the projection A × Dⁿ → Dⁿ, a fibration. It says that A × (Dⁿ ⊗ I) is (A × Dⁿ) ⊗ I with the squares inverted that come from arrows of A. By induction A × Dⁿ is P(A, Dⁿ), so this is P(A, Dⁿ ⊗ I). Collapsing the two ends is a pushout, which both sides preserve. For n = 0 the step is Theorem 1 of `product-comparison.md`. The statement is about one map of objects over ℕ, so its locus in ℕ exists and the induction is legitimate. So P(A, D) ≃ A × D.
2. *P(B, K ⊗ D) ≃ B × K × D.* The mixed cells between B and K, and between K and D, are invertible already. So P(B, K ⊗ D) = P(B ⊗ K, D) ≃ P(B × K, D) by (prod-K), and this is B × K × D by 1.
3. *From K ⊗ D to K ×_ℕ D.* K ⊗ D lies over ℕ × ℕ, and K ×_ℕ D is the part over the diagonal. Equality of numbers is decidable, so this part is a summand, and P(B, –) and B × – preserve coproducts. ∎

*Here the disk is in the last slot,* where Theorem 1 of `product-comparison.md` and (C2) have it. The first version had it on the left, and needed the mirror image of Theorem 1, which is not known.

*Can (prod-K) be reduced to two groupoids?* Use (cells) in the variable B. Then one needs B = K′ ⊗ Dⁿ, so the case K′ ⊗ K and the case I ⊗ K ≃ I × K. The second is not known. The crossing arrows of I ⊗ K should be K, and `groupoid-on-the-right.md` shows this only for maps into groupoids. So the smallest hypothesis I have is: two groupoids, and I with a groupoid on its right.

**Conclusion for (prod).** The general form has no side condition and one shape for all n. The reduced form has a condition, or two cases. So (prod) should stay as it is. Theorem 2 explains what it assumes: that ⊗ with a groupoid is a product.

## 4. Models

- *Inductive Cat_ω,* the limit of the (∞,n)-categories along the maximal sub-(∞,n)-categories. An object is determined by its spaces of n-cells with their structure, and a map that is an equivalence on these spaces is one. The space of n-cells of X is Core[Dⁿ, X]. So (cells) holds.
- *Coinductive Cat_ω,* where a cell with a coinductive inverse is an identity. It is a full subcategory of the inductive one, namely the objects that are complete in this stronger sense, and the inclusion has a left adjoint. Maps out of Dⁿ into such an object are the same in both. So a map between such objects that is an equivalence on cells is one, and (cells) holds.
- *Presheaves with constant I, the model 𝒬, and the model of `without-fibration-types.md` §3:* ℕ, D, Core and [D, –] are computed at each stage, and so is Inv. So (cells) holds because it holds in Cat_ω.
- *A model with (gen) and without (cells)?* See §4.1.

### 4.1 Does (cells) follow from the other rules?

*Answered 2026-12-23: no, by the model of `cells-and-ghost-disks.md` §2.7 (unread), in which (gen) fails as well. What follows is the state before that. With (gen) added the question is open.*

*Asked by "Make the kernel uniform in CaTT style", with first and last structures and (nat) allowed.* I find no proof, and there is a reason to expect none. There is no model yet.

**What a proof meets.** Let f be an equivalence on cells. Put all its iterated homs in one family: over Uₙ, the groupoid of pairs of parallel (n−1)-cells of X, let fₙ be the map between the objects of cells with that boundary. This is one map of families over ℕ, and f is f₀. Let Lₙ ⊂ Uₙ be the locus where fₙ is an equivalence. By (gen) and `wanted-rows-derivations.md`, Theorem 1, u is in Lₙ iff every point of Uₙ₊₁ over u is in Lₙ₊₁. So truth passes *down* from n + 1 to n, and it never starts. Induction on ℕ needs the other direction.
- *First structures* give maps out of an object generated by its cells. That Y is one is the question. Let Y′ be the first structure on the cells of Y with their compositions. Then Y′ → Y is an equivalence on cells if Y′ is computed correctly, and to conclude Y′ ≃ Y is (cells) again.
- *Last structures* give X → Y inverse data if one can build it corecursively. A map Y → X is not an element of a last structure over ℕ. Only its values on cells are.
- *(nat)* says that open terms respect maps of structures. It speaks of terms, and the inverse of f is not given by one.

**A world without (cells), but without ⊗.** Among the 𝒱 with 𝒱 ≃ 𝒱-Cat there is one that refutes (cells). *Argument level, **checked, holds*** (`reviews/world-without-cells-check-2026-12-23.md`; step 3 is repaired after it). The check also proves 𝒱 ≃ 𝒱-Cat for the chain below, that 𝒱 is presentable and cartesian closed, and that ΣY is always complete.

1. *The category.* Let 𝒱₀ be presheaves of spaces on the free category with finite products on one object g. A functor 𝒱₀ → 𝒲 that preserves colimits and finite products is a choice of an object of 𝒲. Let φ : 𝒱₀ → 𝒱₀-Cat choose Σg, which has two objects and g as its only hom that is not ⊤ or ∅. Let 𝒱 be the colimit of 𝒱₀ → 𝒱₀-Cat → 𝒱₀-Cat-Cat → …. Then 𝒱 ≃ 𝒱-Cat, and the image G of g satisfies **G ≃ ΣG**: a disk with nothing at the bottom of its dimensions.
2. *The map.* Let S := colim ∂Dⁿ = colim Σⁿ∅. Then S ≃ ΣS, and ∅ → G gives S → G.
3. *It is an equivalence on cells,* with parameters in every groupoid K of 𝒱.
   - *Groupoids.* With × alone, [I, K] ≃ K constrains the 1-cells of K only. So let 𝒢 be the largest class of objects whose arrows are invertible and whose homs are in 𝒢. It contains the spaces and is closed under finite products. The kernel's groupoids satisfy this.
   - *Maps K → ΣY.* An object of 𝒱 ≃ 𝒱-Cat without points is ∅. Let x lie over 0 and y over 1. A point of K(x, y) is invertible, so it would give an equivalence 0 → 1 in ΣY, and there is none. So K(x, y) = ∅. K(y, x) maps to ∅, so it is ∅ too. Hence K → ΣY is a decomposition K = K₀ ⊔ K₁.
   - *Induction on n,* for all K in 𝒢 at once. At n = 0 both sides are the decompositions of K. For n + 1, let Y be S or G. A map K × Dⁿ⁺¹ → ΣY is a decomposition of K into the parts over (0, 0), (1, 1) and (0, 1), with a natural family of maps K′(x, y) × Dⁿ → Y on the last part K′. Such families are a limit of the spaces Map(K′(x₀, x₁) × … × K′(xₘ₋₁, xₘ) × Dⁿ, Y). The products are in 𝒢, so the case n applies to each. As S ≃ ΣS and G ≃ ΣG, S and G have the same cells.
4. *It is not an equivalence.* G is compact, so a section G → S factors through some Σᵏ∅. Maps G ≃ ΣᵏG → Σᵏ∅ are the 2k constant ones, as there is no map G → ∅. The identity of G is not one of them: at every stage it lies in the summand Map(g, g). ∎

(gen) and (img) hold there when they are read with hom objects, in place of the cotensor [⟦D¹⟧, –], which needs ⊗: an object is given by its space of objects and its homs. Descent is not claimed. So **(cells) does not follow from (gen), (img) in this reading, limits, first structures and ×.** What is left open is whether the Gray tensor with descent at → changes this. Then G ⊗ I has to exist, and one would add it in the same way as G. It would be enough to have a Gray tensor on 𝒱-Cat that is functorial in (𝒱, ×, ⊗), and then to start from the free such 𝒱₀ on one object. I have not proved that it exists. So I expect that (cells) does not follow with ⊗ either, but this is open.

*A tempting construction that fails.* Take an ultrapower of the compact objects of Cat_ω and complete it under filtered colimits. It has disks of non-standard dimension and the standard ℕ, and ∂D^N → D^N refutes (cells) while (gen) holds. But the loops of S¹ are then the non-standard integers, so ΩS¹ ≃ ℤ fails, and with it descent.

The remaining question, with ⊗, is drafted in `conjectures/cells-detect-equivalences-fixed-points.md`. It is not in the outbox until it has been read by someone without project context.

**So for now (cells) is an assumption.** It holds in every model in use and gives a wanted result.

## 5. Canonicity

*What the rule computes.* Let y : ⊤ → Y be a closed point, and let f have an element of the premise. y is a closed cell of dimension 0 of Y, over the numeral 0. The premise gives a closed cell x of X with f x ≡ y. So the inverse that the rule gives has f⁻¹ y ≡ f⁻¹ f x ≡ x: on closed points it is the inverse in the premise. The same holds for closed cells of any numeral dimension. So no closed term gets stuck on (cells).

*In the gluing.* The row is of the same kind as those of (gen) and (img): an operation whose type is Inv of a map.
- Inv is a property, so the operation is determined, and only its existence in the glued model is to be shown.
- There a map is an equivalence iff its syntactic part and its part in inductive Cat_ω are. The first is the rule itself. For the second one uses (cells) in Cat_ω.
- This needs that the glued ℕ has the numerals as its closed points, and that Core and [D, X] are computed componentwise. The first is canonicity's own clause for ℕ. The second is K1 of `canonicity-new-kernel-assembled.md`, which the core needs in any case, and which requires the gluing over the *inductive* model.

*Decidability.* The premise is an entry of Inv given by the user, as for (full). The checker searches for nothing.

*Naturality of open terms,* the row in `theorem-r-proof.md`: Inv, Core and D are pointwise, as in P8′ there.

## 6. To check, and owners

| Item | Owner |
|---|---|
| Whether B replaces A in the spec | "Make the kernel uniform in CaTT style", after the reading |
| If B is adopted: the sentence in spec ch. 3, "no rule concludes a cell of type ≡ from infinitely many cells". It should say: from infinitely many cells of *inverse data* | "Make the kernel uniform in CaTT style" |
| If B is adopted: the rows of (cells) in the proofs of soundness, canonicity and naturality | the owners of those notes |
| A proof of (cells) from the other rules, or a model that separates them | this thread. The draft question waits for a cold reading |
