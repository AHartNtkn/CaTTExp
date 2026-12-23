# Is a product a tensor with its mixed cells inverted, by the other rules?

*2026-12-23, ledger S106, S109. By "Verify the repaired inner interchange proof", at the coordinator's request. Argument level. Read and holds, with four points to add (`reviews/product-comparison-check-2026-12-23.md`). I = ⟦D¹⟧. The statement is (prod) of `rules-from-wanted-results.md` §7.1: P(A₁, …, Aₙ) → A₁ × … × Aₙ is an equivalence, where P(A₁, …, Aₙ) is the tensor with its mixed cells inverted. n = 0 is (A1) and n = 2 is (C1′). The other rules are the coherence rule, limits, initial models, (eqv), (gen), (img) and descent ((DESC) of `descent-and-what-it-gives.md` §1).*

## 0. Outcome

1. **(C1′) does not follow from the other rules** (§1). A model satisfies all of them, (A1) included, and refutes (C1′) for two *sets*. So descent and (gen) do not help. (cen) fails there too.
2. **The case W = I is a theorem** (§2): P(A, I) ≃ A × I for every A. So "a natural transformation is given by its components and invertible squares" does not need (C1′).
3. With `groupoid-on-the-right.md`, both uses that kept (C1′) in the kernel (`full-by-image.md` §5) are covered without it. **(C1′) stays for another result:** functions of two arguments are functions on pairs, already for two sets (§3).

## 1. A model without (C1′)

The model is 𝒬 := Fun((ℕ, ≤), Cat_ω) of `ordinary-math.md`, Theorem 6.4 (b): sequences X₀ → X₁ → ⋯, with (X ⊗ Y)_m = colim_{i+j ≤ m} X_i ⊗ Y_j. Shapes are constant sequences. The unit is ⊤, so (A1) holds. Let y(k) be ∅ before degree k and ⊤ from k on. It is a set. Then

    y(1) ⊗ y(1) = y(2),        y(1) × y(1) = y(1).

There are no mixed cells to invert, so P(y(1), y(1)) = y(2), and (C1′) fails. y(1) is a groupoid, so (cen) fails too, and also the comparison with the groupoid on the left.

*The rules of the present kernel hold in 𝒬.* Theorem 6.4 was written for an older kernel. What has been added since:
- *The tensor with a shape is pointwise.* If Y is constant, (X ⊗ Y)_m = X_m ⊗ Y. So [I, X], commas, cells of type ≡, Inv and full faithfulness are pointwise. Hence (eqv) holds.
- *Groupoids and Core.* X → [I, X] is an equivalence iff it is so in each degree. So groupoids are the sequences of groupoids, Core is computed in each degree, and so is |W|.
- *(gen) and (img).* A map X → L is fully faithful iff it is so in each degree. The full image in each degree is a sequence, since maps carry images to images, and it is the initial one. So (gen) and (img) hold because they hold in Cat_ω.
- *Descent.* A fibration over S is a sequence of fibrations E_m → S_m, whose maps E_m → E_{m+1} are maps of fibrations over S_m → S_{m+1}. The glued object S is computed in each degree, also for →, since A ⊗ I is. In each degree, descent is an equivalence between fibrations over S_m with their maps and gluing data with their maps, and it is natural in S_m. The maps of gluing data are pairs h_B, h_C with the cell σ, which is what (DESC) asks at level 1. So the equivalences pass to sequences. This uses that (DESC) at level 1 is stated for any two fibrations, not only for glued ones.
- *Linear sources.* 𝒬 is presentable, biclosed and cartesian closed, and base change along a fibration is pointwise. So they preserve colimits.
- *The coherence rule over planar contexts and trees* holds in every representable multicategory of this kind.
- *First and last structures, with (nat),* hold too, by the check.

So this is an argument at the level of the earlier Theorem 6.4, with descent, (gen) and (img) added.

*What the model does not refute.* Groupoids as targets behave well: I\C is computed in each degree, so C ≃ I\C holds, as Theorem A of `groupoid-on-the-right.md` says it must.

**So (C1′) and (A1) are both assumptions.** (A1) fails in the model 𝒢 of the same theorem. (For a while (A1) was the case of (shape) with one point, `what-could-still-go.md` §1.1. With points placed as ( ▸ X), as on the sheet now, it is not, and 𝒢 refutes (A1) only.) That (prod) is one statement for all n does not make it derivable at any n other than 1.

## 2. The case W = I

> **Theorem 1.** For every A, P(A, I) → A × I is an equivalence. The proof uses descent and, through (COLL′), (gen) and (img). In words: a map A ⊗ I → Z whose mixed cells are invertible is the same as a map A × I → Z.

*Proof.* Let P := P(A, I). It is A ⊗ I with its naturality squares inverted: one family of 2-cells, over the arrows of A, with its parameter on the left. View P and A × I over I.

1. *Ends.* Fibres over an end preserve pushouts (`collage-rule.md` §4, Proposition 1), so both ends of P are A. The same holds for A × I.
2. *Crossing arrows of P.* Let i₀ : A → P be the end 0. By descent, a fibration over P is a pair F₀, F₁ of fibrations over A with a map h : F₀ → F₁ over A, by (DESC) at →. Inverting the squares is a pseudo pushout: the two paths of length 2 around a square, A₁ → A ⊗ I with A₁ := [I, A], are glued along their composites. So (DESC) at ≡ applies, and it says that h commutes with transport, that is, h is a map of fibrations.
   Let E be given by F₀ = F₁ = [I, A], with the target as projection, and h = 1. Let e : A → E be the constant arrows, over i₀. For a fibration F over P, a map of fibrations E → F is a pair h₀, h₁ with h₁ ≡ tr ∘ h₀. Here tr ∘ h₀ is a map of fibrations because tr is one, and tr is one because F lives over P and not only over A ⊗ I. This is where the inversion is used. So the pair is a map of fibrations h₀ : [I, A] → i₀*F over A. [I, A] is the free fibration on 1_A, so h₀ is the same as a map A → i₀*F over A. This is the hypothesis of Lemma 1 of `descent-and-what-it-gives.md` §2, for a family of sources. So i₀ ↓ P ≃ E, and the crossing arrows of P are the fibre of E over the end 1, which is [I, A].
3. *Crossing arrows of A × I* over 0 → 1 are also [I, A]. The map P → A × I respects this: both sides send u : a → a′ to the composite of the arrow over I at a with u.
4. By (COLL′) an object over I is the collage of its ends and its crossing arrows. So a map over I that is an equivalence on these three is an equivalence. ∎

*Consequences.*
- *Natural transformations.* An arrow f → g of the function object A\ᵐB is a map A × I → B. By Theorem 1 it is a map A ⊗ I → B with invertible squares: components f a → g a with invertible naturality cells. For a family of transformations over a groupoid V, take A × V for A and use V ⊗ I ≃ V × I, the next item. This needs the function object to be defined by the entry A × W → B. Defined by multimaps with a pseudo gap, it would need (C1′) again.
- *K ⊗ I ≃ K × I* for a groupoid K, since its mixed cells are invertible.
- *I × I* is I ⊗ I with its square inverted. So a pseudo square is a square with a cell of type ≡. `wanted-rows-derivations.md` §3, step 3, uses this.

## 3. What (C1′) is for

**Decision (2026-12-23, coordinator): (C1′) stays,** with (A1), as the one product statement (prod) for n objects. It gives a result that is wanted and that was missing from the list:

> Functions of two arguments are functions on pairs: for sets A, W, a multimap (A, W ▸ C) is a map A × W → C. The same holds for groupoids. For any two objects it holds for the multimaps with invertible mixed cells: a functor of two variables is a functor on the product.

*Examples.* x ↦ f(x, x) for f : (A, A ▸ C) and a set A. A monoidal product, given as a functor of two variables, is a functor C × C → C.

| | From the other rules | Needs (C1′) |
|---|---|---|
| Ordinary functions A × W → C, currying them, function objects | Yes. The function object has the entry A × W → C | |
| ℕ ⊗ W ≃ ℕ × W, for any W | Yes, below | |
| A ⊗ ⟦D¹⟧ with its mixed cells inverted is A × ⟦D¹⟧ | Yes, §2 | |
| A ⊗ W ≃ A × W for sets or groupoids that are variables, so f(x, x) for f : (A, A ▸ C) | | **Yes** |
| A\C and A\ᵐC are the same for a set A | | **Yes** |
| A functor of two variables is a functor on the product, for any A and W | | **Yes** |

*Sets are not covered by `groupoid-on-the-right.md`.* That note shows without (C1′) that the mixed cells of W ⊗ K are invertible for a groupoid K, and that arrows into a groupoid are constant. To pass from there to W ⊗ K ≃ W × K it uses (C1′). In the model of §1, y(1) ⊗ y(1) has no mixed cells at all, and it is still not the product. So the rule is needed already for two sets, and not only when there are mixed cells to invert.

*ℕ ⊗ W ≃ ℕ × W.* The tensor preserves colimits in each input, so a map ℕ ⊗ W → X with X carrying z : W → X and s : X → X is given by recursion, and ℕ ⊗ W is the initial (X, z, s). For ℕ × W: maps ℕ × W → X are maps ℕ → [W → X], with the function object for ×. Those that commute with z and s are given by recursion with the point z and the step s ∘ –, so there is exactly one. Hence ℕ × W is initial too. ∎ The same works for lists and for every object with a recursion that has one recursive input.

(A1) is different. Without it nothing can be discarded, and evaluating a multimap at a point ⊤ → A is lost.

## 4. Items

| Item | Owner |
|---|---|
| The four points of the reading (`reviews/product-comparison-check-2026-12-23.md` §4) | the author, "Verify the repaired inner interchange proof" |
| (A1) and (C1′) stated as one operation family (prod) | "Make the kernel uniform in CaTT style" |
