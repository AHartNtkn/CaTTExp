# Is a product a tensor with its mixed cells inverted, by the other rules?

*2026-12-23, ledger S106, S109. By "Verify the repaired inner interchange proof", at the coordinator's request. Argument level, **unchecked**. I = ⟦D¹⟧. The statement is (prod) of `rules-from-wanted-results.md` §7.1: P(A₁, …, Aₙ) → A₁ × … × Aₙ is an equivalence, where P(A₁, …, Aₙ) is the tensor with its mixed cells inverted. n = 0 is (A1) and n = 2 is (C1′). The other rules are the coherence rule, limits, initial models, (eqv), (gen), (img) and descent ((DESC) of `descent-and-what-it-gives.md` §1).*

## 0. Outcome

1. **(C1′) does not follow from the other rules** (§1). A model satisfies all of them, (A1) included, and refutes (C1′) for two *sets*. So descent and (gen) do not help. (cen) fails there too.
2. **The case W = I is a theorem** (§2): P(A, I) ≃ A × I for every A. So "a natural transformation is given by its components and invertible squares" does not need (C1′).
3. With `groupoid-on-the-right.md`, both uses that kept (C1′) in the kernel (`full-by-image.md` §5) are covered without it. **I know of no row of `wanted-results.md` that needs (C1′) now.** §3 says what is lost without it.

## 1. A model without (C1′)

The model is 𝒬 := Fun((ℕ, ≤), Cat_ω) of `ordinary-math.md`, Theorem 6.4 (b): sequences X₀ → X₁ → ⋯, with (X ⊗ Y)_m = colim_{i+j ≤ m} X_i ⊗ Y_j. Shapes are constant sequences. The unit is ⊤, so (A1) holds. Let y(k) be ∅ before degree k and ⊤ from k on. It is a set. Then

    y(1) ⊗ y(1) = y(2),        y(1) × y(1) = y(1).

There are no mixed cells to invert, so P(y(1), y(1)) = y(2), and (C1′) fails. y(1) is a groupoid, so (cen) fails too, and also the comparison with the groupoid on the left.

*The rules of the present kernel hold in 𝒬.* Theorem 6.4 was written for an older kernel. What has been added since:
- *The tensor with a shape is pointwise.* If Y is constant, (X ⊗ Y)_m = X_m ⊗ Y. So [I, X], commas, cells of type ≡, Inv and full faithfulness are pointwise. Hence (eqv) holds.
- *Groupoids and Core.* X → [I, X] is an equivalence iff it is so in each degree. So groupoids are the sequences of groupoids, Core is computed in each degree, and so is |W|.
- *(gen) and (img).* A map X → L is fully faithful iff it is so in each degree. The full image in each degree is a sequence, since maps carry images to images, and it is the initial one. So (gen) and (img) hold because they hold in Cat_ω.
- *Descent.* A fibration over S is a sequence of fibrations E_m → S_m, whose maps E_m → E_{m+1} are maps of fibrations over S_m → S_{m+1}. The glued object S is computed in each degree, also for →, since A ⊗ I is. In each degree, descent is an equivalence between fibrations over S_m with their maps and gluing data with their maps, and it is natural in S_m. The maps of gluing data are pairs h_B, h_C with the cell σ, which is what (DESC) asks at level 1. So the equivalences pass to sequences.
- *Linear sources.* 𝒬 is presentable, biclosed and cartesian closed, and base change along a fibration is pointwise. So they preserve colimits.
- *The coherence rule over planar contexts* holds in every representable multicategory of this kind.

So this is an argument at the level of the earlier Theorem 6.4, with descent, (gen) and (img) added.

*What the model does not refute.* Groupoids as targets behave well: I\C is computed in each degree, so C ≃ I\C holds, as Theorem A of `groupoid-on-the-right.md` says it must.

**So (C1′) and (A1) are both assumptions.** (A1) fails in the model 𝒢 of the same theorem. That (prod) is one statement for all n does not make it derivable at any n other than 1.

## 2. The case W = I

> **Theorem 1.** For every A, P(A, I) → A × I is an equivalence. In words: a map A ⊗ I → Z whose mixed cells are invertible is the same as a map A × I → Z.

*Proof.* Let P := P(A, I). It is A ⊗ I with its naturality squares inverted: one family of 2-cells, over the arrows of A, with its parameter on the left. View P and A × I over I.

1. *Ends.* Fibres over an end preserve pushouts (`collage-rule.md` §4, Proposition 1), so both ends of P are A. The same holds for A × I.
2. *Crossing arrows of P.* Let i₀ : A → P be the end 0. By descent, a fibration over P is a pair F₀, F₁ of fibrations over A with a map h : F₀ → F₁ over A, by (DESC) at →. Over the inverted squares it says that h commutes with transport, that is, h is a map of fibrations.
   Let E be given by F₀ = F₁ = [I, A], with the target as projection, and h = 1. Let e : A → E be the constant arrows, over i₀. For a fibration F over P, a map of fibrations E → F is a pair h₀, h₁ with h₁ ≡ tr ∘ h₀. So it is a map of fibrations h₀ : [I, A] → i₀*F over A. [I, A] is the free fibration on 1_A, so h₀ is the same as a map A → i₀*F over A. This is the hypothesis of Lemma 1 of `descent-and-what-it-gives.md` §2, for a family of sources. So i₀ ↓ P ≃ E, and the crossing arrows of P are the fibre of E over the end 1, which is [I, A].
3. *Crossing arrows of A × I* over 0 → 1 are also [I, A]. The map P → A × I respects this: both sides send u : a → a′ to the composite of the arrow over I at a with u.
4. By (COLL′) an object over I is the collage of its ends and its crossing arrows. So a map over I that is an equivalence on these three is an equivalence. ∎

*Consequences.*
- *Natural transformations.* An arrow f → g of the function object A\ᵐB is a map A × I → B. By Theorem 1 it is a map A ⊗ I → B with invertible squares: components f a → g a with invertible naturality cells. For a family of transformations over a groupoid V, take A × V for A and use V ⊗ I ≃ V × I, the next item.
- *K ⊗ I ≃ K × I* for a groupoid K, since its mixed cells are invertible.
- *I × I* is I ⊗ I with its square inverted. So a pseudo square is a square with a cell of type ≡. `wanted-rows-derivations.md` §3, step 3, cites (C1′) for this, and Theorem 1 at A = I is enough.

## 3. What (C1′) is still for

For general A and W it says that a function of two inputs, given as a multimap f : (A, W ▸ C) with invertible mixed cells, is a function on pairs A × W → C. *Without it:*

| | Without (C1′) |
|---|---|
| Ordinary functions A × W → C, currying them, function objects | Work. The function object has the entry A × W → C |
| x ↦ g(x, x) for g : A × A → C | Works |
| x ↦ f(x, x) for a multimap f : (A, A ▸ C), A = ℕ | Works. ℕ ⊗ ℕ ≃ ℕ × ℕ: both have the recursion principle of ℕ in the first input, with parameters in the second [sketch] |
| The same for a set A that is a variable | **Lost.** In 𝒬 there is no map A → A ⊗ A in general |
| A\C and A\ᵐC are the same for a set A | **Lost** for a variable set A |
| W ⊗ K ≃ W × K for a groupoid K, as objects | **Lost.** Groupoids as targets are not affected |

In each lost row a user can state the result with × from the start, and then has it. So the question is whether one wants to pass from ⊗ to × for *unknown* sets. The list has no such row. By standard 14 that is a reason to take (C1′) out, unless a use is found.

*Before it goes, check:* the row (×-out) of spec §8.3, which is the only entry of `derived-rules.toml` that uses it; the surface, where a multimap with a pseudo gap may be written as a function on pairs (`surface-faithfulness.md`); and that A × L is allowed as a source on its own account. It is in the grammar of `core-and-points-operations.md` §2C.

(A1) is different. Without it nothing can be discarded, and evaluating a multimap at a point ⊤ → A is lost.

## 4. Items

| Item | Owner |
|---|---|
| Independent reading. Weak points: descent in 𝒬 (§1), and step 2 of Theorem 1 | requested from the coordinator |
| Whether (C1′) leaves the kernel, after the reading | "Make the kernel uniform in CaTT style" |
| ℕ ⊗ ℕ ≃ ℕ × ℕ written out | "Verify the repaired inner interchange proof" |
