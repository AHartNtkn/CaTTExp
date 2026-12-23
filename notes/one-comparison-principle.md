# Is there one statement behind the comparison rules?

*2026-12-23, ledger S109. Thread "Check the strict inner interchange proof", at the coordinator's request. Argument level. Read (`reviews/one-comparison-principle-check-2026-12-23.md`): §1 holds, Theorem 2 has a gap in step 1, and a changed proof is given there. It continues `rules-from-wanted-results.md` §7. (prod) and (full) are as there: P(A₁, …, Aₙ) ≃ A₁ × … × Aₙ, and "Core and full image are inverse", with its halves (img) and (gen). (C2) is in `universality-new-kernel.md`. D is the family of the disks Dⁿ over ℕ.*

## 0. Answer

1. **(C2) is not a rule.** It is a theorem from descent, (gen) and (img). So there are two comparison rules to discuss, (prod) and (full).
2. **They are different ideas, and should not be merged.** (prod) is about ⊗. (full) is about objects and their arrows. Each has its own content, which the other cannot give (§3).
3. **One principle does lie behind part of both,** and it has a finite form:

> **(cells)** A map f : X → Y is an equivalence if every cell of Y, of any dimension, comes from exactly one cell of X. Formally: if Core([D, X]) → Core([D, Y]) over ℕ is an equivalence, then f is one.

It gives (gen) (§1). It also reduces (prod) from arbitrary objects to **groupoids** (§2). What is left of (prod) is: on groupoids, ⊗ is ×.

4. **What to do.** Keep (prod) and (full). Replace (gen) by (cells) only if (cells) is wanted as a result. I think it may be: it is the Whitehead theorem for ω-categories, and a user would expect it (§4).

`rules-from-wanted-results.md` §7.3 says that this principle "has a premise for each n" and is not finite. With D as a family over ℕ it is one premise.

## 1. (cells): its form, and that it gives (gen)

*The family D* is defined by recursion on ℕ: D₀ = ⊤, and Dₙ₊₁ is Dₙ ⊗ I with its two ends collapsed to points. The step is positive, so D exists with these fibres (`wanted-rows-derivations.md` §1). [D, X] is the object over ℕ whose fibre at n is [Dⁿ, X]: maps W → [D, X] over ℕ are maps W ×_ℕ D → X, an entry of shape (F).

```
(cells)   arity:  X, Y : ⋆,  f : X → Y,  an element of Inv( Core([D, X]) → Core([D, Y]) )
          type:   Inv(f)
```

- *Sound.* In Cat_ω a functor that is an equivalence on the groupoids of n-cells for all n is an equivalence. In a model computed at each stage, such as presheaves or 𝒬 of `product-comparison.md` §1, Core, D and ℕ are computed at each stage, so it holds there.
- *It is of the kind of (eqv):* data in, an equivalence out.

> **Proposition 1.** (cells) gives (E′), so also (gen).

*Proof.* Let f : M → B be fully faithful, and let Core(B) → B lift to M. Then Core(M) ≃ Core(B). By full faithfulness an (n+1)-cell of M is an (n+1)-cell of B with its two end points in M: [Dⁿ⁺¹, M] ≃ M² ×_{B²} [Dⁿ⁺¹, B]. Core preserves limits, and Core(M)² ≃ Core(B)². So the map on cores is an equivalence at 0 and at every n + 1, and so over ℕ. ∎

*The converse,* (gen) gives (cells), I can show only for objects of finite dimension. By Corollary 2 of `wanted-rows-derivations.md`, f is an equivalence if it is one on cores and on homs over the cores. The homs are compared in the same way, one dimension lower, and this stops if X and Y are `trunc n` for a given numeral n. In general it does not stop. This is the same step where `groupoid-on-the-right.md` §7 stops.

## 2. (prod) from its case for groupoids

> **Theorem 2.** Suppose descent, (img), (cells), and K ⊗ K′ ≃ K × K′ for groupoids K, K′. Then P(A, B) ≃ A × B for all A and B.

*Proof.* Let X := Fun^×(B, Z), whose W-points are maps W × B → Z, and Y := B\ᵐZ, whose W-points are multimaps (W, B ▸ Z) with invertible mixed cells, that is, maps P(W, B) → Z. Let f : X → Y be restriction along P(W, B) → W × B. If f is an equivalence for every Z, the theorem follows by Yoneda. By (cells) it is enough to look at cells of f over groupoids. A cell over a groupoid K → ℕ has W = K ×_ℕ D.

1. *Disks.* P(Dⁿ, B) ≃ Dⁿ × B, by induction on n.
   - n = 0 is the unit, (prod) at n = 0.
   - P(I, B) ≃ I × B is Theorem 1 of `product-comparison.md` with the shape on the left. That theorem has it on the right. The mirror image has to be checked, since its proof reads an object over I from the last slot.
   - For the step, (C2) at the base Dⁿ and the fibration Dⁿ × B says that (Dⁿ ⊗ I) × B is (Dⁿ × B) ⊗ I with its mixed cells inverted. By induction this is Dⁿ ⊗ B ⊗ I with the cells that involve B inverted. Exchange B and I, since both B ⊗ I and I ⊗ B become B × I. The result is P(Dⁿ ⊗ I, B). Collapsing the ends keeps this, by (U1).
2. *Splitting off K, when K is on the left:* K ⊗ V ≃ K × V for every V. Apply (cells) to restriction along K ⊗ V → K × V, now as a statement about V. The cells have V = K′ ×_ℕ D. Over a set of dimensions, K′ ×_ℕ D is a part of K′ ⊗ D, and K ⊗ K′ ⊗ D ≃ (K × K′) ⊗ D by the case for groupoids. So one needs (K × K′) ⊗ Dⁿ ≃ K × K′ × Dⁿ, for the groupoid K × K′. This is the case n = 1 of `product-comparison.md` §2 ("K ⊗ I ≃ K × I"), taken up in dimension by the pushouts that build Dⁿ.
3. *Together:* P(K ×_ℕ D, B) ≃ K ×_ℕ P(D, B) ≃ K ×_ℕ (D × B). The first uses 2, and the second uses 1 at each n. Statement 1 is a locus in ℕ, for one object over ℕ, so induction applies. ∎

*What the case for groupoids says.* It cannot be dropped: in the model 𝒬, (cells) holds and y(1) ⊗ y(1) is not y(1) × y(1), for a *set* y(1). I do not know whether two sets are enough.

## 3. Why (prod) and (full) stay apart

| | What it is about | Fails without it |
|---|---|---|
| (prod), on groupoids | the tensor. Without the rule, nothing connects ⊗ of two groupoids with limits | the models 𝒢 (n = 0) and 𝒬 (n = 2), where (cells) and (full) hold |
| (gen), or (cells) | an object has nothing besides its cells | no model known |
| (img) | a full image has no objects besides the given ones: existence of full sub-objects | no model known. (cells) does not visibly give it, since it needs to know the objects of an initial model |

- *(prod) cannot come from a principle about objects and cells.* 𝒬 satisfies every such principle, since objects, cores and cells are computed there in each degree, and it refutes (prod).
- *The common form,* "this map is an equivalence", is shared with every theorem. As a rule it needs a list of cases, and no decidable condition describes them (`rules-from-wanted-results.md` §7.3).
- *"A map out of a tensor or an image is determined by its values on families over groupoids"* is true as a consequence. For tensors it is Theorem 2 together with (cells). For images it is initiality. As a rule it would not say what the values are, and that is the content of (prod).

So the honest list of ideas is three: ⊗ on groupoids is ×; an object is its cells; objects can be selected. (full) puts the last two together because Core and full image are inverse. That is a real unity, and not only a notation.

## 4. Should (cells) replace (gen)?

- *For.* It is a statement that users know: a functor is an equivalence if it is bijective on cells of all dimensions. The present rules give it only for a given finite dimension. With it, (prod) could be stated for groupoids only, which is what it is about.
- *Against.* (full) is one statement with two directions, and (cells) would break it into (cells) and (img). The number of rules stays the same if (prod) is kept. The arity of (cells) uses ℕ, D and Core, so it is a larger one than that of (gen).
- *By standard 14* it depends on whether the Whitehead theorem in all dimensions is wanted for itself. If it is, (cells) is the better rule, since (gen) is a case of it. If not, nothing changes.

*Is (prod) better stated for groupoids?* Not on its own. The general form has no condition, and the reduction needs (cells) and the long proof of §2. The reduction is useful as an explanation of what (prod) assumes.

## 5. To check, and owners

| Item | Owner |
|---|---|
| Whether the Whitehead theorem for ω-categories is a wanted row | "Verify the repaired inner interchange proof" |
| §2, step 1: the mirror image of Theorem 1, and the exchange of B and I | a reader |
| §2, step 2: K ⊗ (K′ ×_ℕ D) as a part of K ⊗ K′ ⊗ D | a reader |
| §1: soundness of (cells) in the models used for the kernel | a reader |
