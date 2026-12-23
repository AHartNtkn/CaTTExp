# Does the lax square give every (D¹, Dʲ)?

*2026-12-23, thread "Settle what the surface may identify", at the coordinator's request after PR 3488. Argument level, **unread**. Notation as on the sheet: I = ⟦D¹⟧, and (k, j) means Inv([a ⊗ b] : ⟦Q_{k,j}⟧ → ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧), the case (Dᵏ, Dʲ) of (tensor).*

## 0. Result

1. **From (1, 1) alone the hom objects of a lax arrow object follow** (§1). For arrows x, y of Z, Hom_{Z/I}(x, y) is the comma object of the two whiskerings, as an object, and so at every parameter.
2. **The gluing does not go past j = 1** (§2). At j = 2 each route needs a statement of total dimension 3, and these statements only reduce to one another: (1, 2) ⟺ (2, 1) given (1, 1). What is used is the **top 3-cell of I ⊗ ⟦D²⟧**. Equivalently, it is the 3-cell of the lax cube I ⊗ I ⊗ I, or the 2-cell entry of the comma object of item 1. The reason is general: suspension raises a disk by one dimension, the cylinder I ⊗ – raises the total by one, and no step lowers it.
3. **Conjecture: no finite set of pairs is enough** (§3). Let ⊠ₙ be the lax Gray tensor with the mixed generators of dimension ≥ n + 1 inverted. It satisfies (1, j) for j < n, and it refutes (1, n). If ⊠ₙ models the other rules, then (tensor) cannot be cut down to finitely many closed statements. §3 lists the rules that remain to check.

So the rule stays a family indexed by j, like (prod) over n. Unlike (prod), it does not collapse to its first cases. Stated as one rule over all lists of pasting contexts, as the sheet now does, it is still one statement.

## 1. What (1, 1) gives

Let x : x₀ → x₁ and y : y₀ → y₁ be arrows of Z, that is, points of Z/I = ∀(e : (W, I ▸ Z)). A map V → Hom_{Z/I}(x, y) is an arrow between the maps !;x and !;y : V → Z/I. That is a map V ⊗ I → Z/I, and so a map V ⊗ I ⊗ I → Z with the given ends. By (1, 1), with V ⊗ – applied, it is a map V ⊗ ⟦Q_{1,1}⟧ → Z. By *Diagrams as inputs*, with L = V, that is a Q_{1,1}-diagram in the multimaps (V, – ▸ Z): two arrows a : !;x₀ → !;y₀ and b : !;x₁ → !;y₁ between maps V → Z, and a 2-cell s : (!;x) · b → a · (!;y), the other edges being fixed. This is a structure on V of the cone
```
Comma(x, y) := ∀( a : !;x₀ → !;y₀,  b : !;x₁ → !;y₁,  s : (!;x) · b → a · (!;y) ).
```
By (lift) and (unit) for maps, Hom_{Z/I}(x, y) ≅ ∀Comma(x, y). This uses (1, 1), V ⊗ – on an iso, (shape), and the rule for maps. It does not use (1, 2). The mirror holds for I\Z with c_{1,1} read on the other side.

## 2. Where j = 2 gets stuck

Three ways of gluing ⟦D¹⟧ ⊗ ⟦D²⟧ from squares:

1. *Suspension.* ⟦D²⟧ is I ⊗ I with {0} ⊗ I and {1} ⊗ I collapsed. That needs only (1, 1), by the argument of `reviews/cells-of-structures-design-check-2026-12-23.md` §1.2, step 1. Then I ⊗ ⟦D²⟧ is I ⊗ I ⊗ I collapsed along I ⊗ ∂I ⊗ I, because I ⊗ – preserves pushouts. By (1, 1), I ⊗ (I ⊗ I) ≅ I ⊗ ⟦Q_{1,1}⟧ = I ⊗ ⟦∂Q_{1,1}⟧ ∪ I ⊗ ⟦D²⟧. **This contains I ⊗ ⟦D²⟧ again.** With the other bracketing, (I ⊗ I) ⊗ I contains ⟦D²⟧ ⊗ I, which is (2, 1).
2. *Homs.* A 2-cell of Z/I between x and y is a 1-cell of Hom_{Z/I}(x, y) ≅ ∀Comma(x, y), by §1. An arrow into ∀Comma is (lift) at an arrow for each entry. At the 2-cell entry s this is (1, 2). So (2, 1) ⇐ (1, 2), and the mirror gives (1, 2) ⇐ (2, 1).
3. *Review §1.2.* It gives (k + 1, j) from (1, k + j) and (k, j), and in mirror form (k, j + 1) from (k + j, 1) and (k, j). Every pair of total dimension n follows from (1, n − 1), or from (n − 1, 1), together with lower pairs. It never comes from lower pairs alone.

**So the first j at which more is used is j = 2.** The extra input is one cell: the top generator (c, top₂) of Q_{1,2}, a 3-cell between composites of the lax squares (c, s₁) and (c, t₁) and the 2-cells {0, 1} ⊗ top₂. Each further j adds exactly one cell in the same way, the top generator of Q_{1,j}. Everything else in ⟦D¹⟧ ⊗ ⟦Dʲ⟧ is glued from lower pairs by the kernel's pushouts.

## 3. Why no finite subfamily should be enough (conjecture)

**The model.** Work with the lax Gray tensor ⊗ of the soundness model C (`kernel-soundness.md` §1). Call a generator of ⟦Θ₁⟧ ⊗ … ⊗ ⟦Θₘ⟧ **n-mixed** if at least two of its factors have positive dimension and its total dimension is ≥ n + 1. Put A ⊠ₙ B := A ⊗ B with the n-mixed cells inverted, a localisation. Define multimaps (A, B ▸ C) as the maps A ⊠ₙ B → C.

**What is clear.**
- (1, j) for j < n: every generator of I ⊗ ⟦Dʲ⟧ has dimension ≤ j + 1 ≤ n, so nothing is inverted, and Q_{1,j} is free as before.
- (1, n) fails: c_{1,n} sends the top generator of ⟦Q_{1,n}⟧, which is a free and non-invertible (n + 1)-cell, to an invertible cell. ⟦Q⟧ is a first structure of points and cells in the multimaps ( ▸ X), so it does not depend on the tensor. c therefore has no inverse.
- *Associativity:* see §3.1.
- (prod) holds: a product inverts all mixed cells, and ⊠ₙ inverts a subset of them. So the product is the same as in C. (A1) holds.
- *The coherence rule.* The coherences over a context are images of those of C under the localisation, so the cells that SC accepts exist. Joins of type ≡ map to joins.

### 3.1 Associativity (the first check)

The coherence rule needs one thing from the tensor: composition of multimaps over planar trees must be associative and unital (sheet §8). Its terms of the operation case are such composites, and SC computes them in the free strict Gray model. Interpreted in ⊠ₙ, this holds strictly, by inheritance:

1. **⊠ₙ-multimaps form a sub-multicategory of the lax Gray multicategory.** Define (A₁, …, A_m ▸ B) as the Gray maps A₁ ⊗ … ⊗ A_m → B that invert every n-mixed generator. There is no bracketing in this. Identities qualify. Now take a composite f ∘ (g₁, …, g_m) and an n-mixed generator of the total tensor.
   - *Its positive factors lie in one block.* Then g_i inverts it.
   - *They lie in several blocks.* Then its image is the tensor of the images. That is a pasting whose top cells are generators (b₁, …, b_m) of the same total dimension, with at least two positive factors, so they are n-mixed and f inverts them. If some image drops in dimension, the top part is an identity.
   - In both cases the image is a pasting whose top cells are invertible, so it is invertible.
   So composites qualify, and associativity and the unit laws are those of Gray, literally.
2. **Representability.** A ⊠ₙ B represents the binary multimaps by definition. The ternary multimaps must also be the maps out of (A ⊠ₙ B) ⊠ₙ C. Write L for localisation. Tensoring preserves colimits, so L(X) ⊗ C is X ⊗ C with each cell s ⊗ c inverted, for s inverted in X and c any cell of C, provided that
   > (†) Jᵏ ⊗ C is Dᵏ ⊗ C with every generator (top, c) inverted. Equivalently, a k-cell of the lax hom [C, Z] whose components at every cell of C, naturality cells included, are invertible is invertible.

   Given (†), both bracketings invert exactly the n-mixed triples. If c has dimension 0, (s, c) is s again. If s = (a, b) has a factor of dimension 0, ((a, b), c) is a pair of positive factors. So representability holds.

(†) is the usual fact that an invertible lax transformation is one with invertible components and invertible naturality cells. Its converse direction is (INV-fac), which is sound in C. It does not contradict the sheet's example γ on ΣM, whose naturality cells are not invertible. *Status:* (†) is cited, not proved here. For strict 2-categories it is standard. In all dimensions it needs a reference or a proof, which is the first item of §3.2.

**So associativity does not fail.** The model does not fail early. Only (†) is used, and it concerns invertibility in C and not ⊠ₙ itself.

### 3.2 After `tensor-rule-independence.md` (2026-12-23)

That note's models 𝒱ₙ keep the Gray tensor and satisfy every rule except descent at ≡. In them, (k, j) holds iff k + j ≤ n. So **without descent at ≡**, no finite part of (tensor) is enough, and ⊠ₙ adds nothing there. ⊠ₙ matters only if it satisfies descent at ≡, where 𝒱ₙ fails.

**n = 1 is out.** ⊠₁ inverts every mixed cell, so it is the cartesian product. That is the model of `descent-comparison-form.md` §4a, where (effective) at → fails, and (cells) fails as well.

**n ≥ 2 is not refuted by the same example.** That example lives in 1-categories (A = I, E₀ = I, E₁ with ends ⊤ and I). There every generator of E₀ ⊗ I has dimension ≤ 2 < n + 1, so E₀ ⊠ₙ I = E₀ ⊗ I. Its pushout is the one of C, where the rule holds.

**Why descent at ≡ might hold.** Objects, maps and colimits are those of C. Only the multimaps change. The colimits of descent at ≡ glue along invertible data, which ⊠ₙ leaves alone. The fibration data (α, o, ℓ, c, Inv(P)) use T E = [I, E]_⊠ₙ, which differs from C's [I, E] only in cells of dimension ≥ n. *Plan:* show that Fib_⊠ₙ(X) is the full subcategory of the cocartesian fibrations of C cut out by a condition on cells of dimension ≥ n, and that this condition is local. A local condition descends along ≡, since descent holds in C. If the condition is not local, that gives a counterexample.

**Priority.** Low. (tensor) is one statement for all lists either way, and no rule waits for this.

### 3.3 What remains to check (if §3.2's plan succeeds)

(†) in all dimensions. Biclosedness of ⊠ₙ: the residuals should be the sub-objects of the lax residuals whose components are invertible in dimension ≥ n + 1, and that set must be closed under composition. Then the rules that use I ⊗ – or the residuals in high dimension: descent and (effective) of sheet §7, through the ℓ-form and T E = [I, E]; (img) and (cells); and `trunc n`. If they all hold, (tensor) at (D¹, Dⁿ) is independent of the cases j < n, for every n.

**Why it matters.** It decides whether the rule can be one closed statement. If ⊠ₙ fails one of these rules, that rule implies (1, n) from lower cases. That would be a real derivation, and it would show which rule carries the higher tensors.

*Answered by another model, 2026-12-23:* `tensor-rule-independence.md` §1a (read) satisfies every other rule, descent at ≡ included, and (k, j) iff k + j ≤ n. An earlier one, §2 there (read), keeps the Gray tensor and gives the cells of dimension > n a second copy. There (k, j) holds iff k + j ≤ n, and every rule but descent at ≡ holds.

## 4. Status

S118 is closed: no. 𝒦ₙ of `tensor-rule-independence.md` §1a was read in `reviews/tensor-rule-independence-1a-check-2026-12-23.md`. ⊠ₙ (§3) is not pursued further.
