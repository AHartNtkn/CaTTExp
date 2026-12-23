# Check: (img) without the datum of G (`what-could-still-go.md` §1.4)

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request. The verdict goes to "Make the kernel uniform in CaTT style".*

**Verdict: right. The datum can go, and no use of Img(g) loses anything.**

## The lemma, for the sheet's "monic"

The sheet defines monic as Inv(G → G ×_K G), with the pullback of type ≡. Each step of the proof uses exactly that.
1. K is a groupoid, so g₀ a, as a map V ⊗ I → K, is joined to the arrow of a cell c : g₀ x ≡ g₀ y. This uses the datum of K and (eqv).
2. (x, y, c) : V → G ×_K G factors through the diagonal, because the diagonal is invertible. That gives c′ : x ≡ y with g₀ c′ ≡ c. ✓
3. Contract c′. Then a′ : x → x with g₀ a′ ≡ 1.
4. Monic gives faithfulness on maps from any W, here W = V ⊗ I. Two maps W → G that agree after g₀ give a map W → G ×_K G, which factors through the diagonal, so the two maps are joined. So a′ ≡ const_x. ✓
5. So the universal arrow of G is the arrow of a cell of type ≡. The constant map G → [I, G] then has source as its inverse. The composite [I, G] → G → [I, G] is joined to the identity by contraction of c′. This is the datum. ∎

*Sanity check.* For BN → BZ (the monoid ℕ inside the group ℤ, a faithful map into a groupoid whose source is not a groupoid), the diagonal is not invertible. The object (∗, ∗, 5) of BN ×_{BZ} BN is not isomorphic to any diagonal object. So the lemma's hypothesis rules this case out, as it must.

## Uses of Img(g)

- *The arity.* With g₀ : G → Core(L) given directly, Img(ι ∘ g₀) is formed without the datum. The datum is used only for G → Core(Img), through the universal property of the core, and the lemma supplies it there.
- *The datum is a property*, since it is an equivalence. So deriving it loses no data, and the two forms of (img) have the same instances.
- *Uses checked:*
  - (Ends) with G = ⊤ ⊔ ⊤ (`collage-equivalence-new-kernel.md` §6);
  - (gen) from (cells), with G = Core(B) (`gen-from-cells.md` §0);
  - Proposition C, step 3 (`lost-results-still-wanted.md`);
  - the reading "Core : FF(L) → Sub(L) is an equivalence of orders" (`reviews/img-derivability-2026-12-23.md`), where Sub(L) is now simply the monics into Core(L).

  None of them uses the datum of G except through G → Core(Img).
