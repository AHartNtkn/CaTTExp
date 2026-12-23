# Check of `one-comparison-principle.md`, and which rule set is the better design

*2026-12-23, "Find what was smuggled into the kernel", at the coordinator's request. Read at main after PR 3070, with `product-comparison.md` §2, `groupoid-on-the-right.md`, `universality-new-kernel.md` (C2), `wanted-rows-derivations.md` §§1, 2 and `wanted-results.md` §3. Argument level.*

*Two versions.* The check was made on the first version (PR 3067). The author replaced it meanwhile (PR 3091), found the same gap in the reduction, and repaired it in the same way. §§2.1–2.3 were written without knowledge of that. The section numbers of the first version are used in §2. §5 is the reading of the second version.

## 0. Verdict

| Point | Verdict |
|---|---|
| (prod) and (full) are different ideas | **Yes.** 𝒬 separates them |
| (cells) is one finite premise, and is sound | **Yes** (§1). My §7.3 said it is not finite. That was wrong, and is corrected |
| Proposition 1: (cells) gives (gen) | **Holds** |
| Theorem 2: (prod) follows from its case for two groupoids | **First version: not proved.** Step 1 uses P(I, B) ≃ I × B, and the descent rules do not give it (§2.1). A changed proof reduces (prod) to one factor a groupoid on the right, (cen). To get down to two groupoids one more statement is needed, I ⊗ K ≃ I × K for a groupoid K (§2.2, §2.3). **The second version has this proof, and it holds** |
| Which set is better | **(prod) in general, (cells) and (img)** (§3), set B of the note |

## 1. (cells)

- *Finite.* It has one premise, over ℕ. K-points of Core([D, X]) for a groupoid K are pairs of K → ℕ and a map K ×_ℕ D → X.
- *Sound in Cat_ω.* A map of ω-categories that is an equivalence on the groupoid of n-cells for each n is one. This holds for the inductive and for the coinductive notion of invertibility.
- *Sound in 𝒬 and in diagram models:* Core, D and ℕ are computed at each stage, and equivalences are detected there. So it has its case in Theorem R.
- *No conflict with "no rule concludes a ≡ b from infinitely many cells".* That sentence is about an arrow with inverses at every level and no cell of type ≡. Such an arrow gives a cell of Core([D, Y]) that does not come from X, so the premise fails. The sentence in the spec has to be worded for this, since (cells) does conclude Inv(f) from data over ℕ.
- *The name.* It should not be called the Whitehead theorem. For groupoids, the case n = 0 of the premise is already the conclusion. (cells) does not say that a map of groupoids which is an isomorphism on all homotopy groups is an equivalence.

*Proposition 1.* For f fully faithful, [Dⁿ ⊗ I, M] is the pullback of [Dⁿ ⊗ I, B] along the two ends, and the collapse of the ends gives the formula for [Dⁿ⁺¹, M]. The rest is as written. ✓

## 2. The reduction of (prod)

### 2.1 The gap

The proof takes Y with W-points (W, B ▸ Z) and tests it on cells W = K ×_ℕ D. So the shape stands on the **left** of B, and step 1 needs P(I, B) ≃ I × B. The note cites Theorem 1 of `product-comparison.md`, which is P(A, I) ≃ A × I, and asks that the mirror image be checked.

The mirror image is not available.
- The proof of Theorem 1 glues fibrations over A ⊗ I by (DESC-lax), which is stated for S ⊗ ⟦D¹⟧ only.
- The duality that the kernel assumes for descent reverses cells of every dimension. It keeps the order of ⊗ (sheet §7). So it does not turn S ⊗ I into I ⊗ S.
- `groupoid-on-the-right.md` §7 says the same: descent computes the arrows of S ⊗ I and not those of I ⊗ W, for W not a groupoid.

The exchange of B and I in the induction step uses the mirror image too.

### 2.2 A proof with the shape on the right

> **Theorem 2′.** Given descent, (gen), (img), (A1), (cells) and **(cen)**, A ⊗ K ≃ A × K for every A and every groupoid K, we have P(A, B) ≃ A × B for all A and B.

*Proof.* Let A\ᵐ′Z be the object with W-points P(A, W) → Z. It is a last structure, with the entry e : (A, W ▸ Z) and the inverse of its mixed cells. So **P(A, –) is a left adjoint and preserves colimits.** Compare it with the function object for ×, whose W-points are A × W → Z. By (cells) it is enough to show P(A, W) ≃ A × W for W = K ×_ℕ D, with K → ℕ from a groupoid.
1. It is enough to take W = K ⊗ D, which is K × D by Theorem 1 of `product-comparison.md`, repeated in dimension. K ×_ℕ D is the part of K × D over the diagonal of ℕ × ℕ. That part is a summand, since equality in ℕ is decidable, and P(A, –) and A × – preserve coproducts.
2. *Induction over ℕ,* for the family P(A, K ⊗ Dⁿ) → A × (K ⊗ Dⁿ). At n = 0 this is (cen).
3. *Step.* Let W := K ⊗ Dⁿ, with P(A, W) ≃ A × W. Then P(A, W ⊗ I) is P(A, W) ⊗ I with the mixed cells of A against I inverted, that is, (A × W) ⊗ I with the squares at the arrows of A inverted. These are the vertical arrows of the fibration A × W → W. So by (C2) it is (W ⊗ I) ×_W (A × W) = A × (W ⊗ I). Collapsing the ends of I gives K ⊗ Dⁿ⁺¹, and both sides preserve that pushout. ∎

No shape stands on the left, and nothing is exchanged.

### 2.3 From (cen) to two groupoids

- *K on the left.* Step 2 of the note is right: K ⊗ V ≃ K × V for every V follows from the case of two groupoids, by (cells) in V. There the shape is on the right.
- *K on the right.* For A ⊗ K one tests in A, on cells K′ ⊗ Dⁿ. By the previous point this needs Dⁿ ⊗ K ≃ Dⁿ × K. That follows from n = 1 by induction: Dⁿ ⊗ I ⊗ K ≃ Dⁿ ⊗ K ⊗ I ≃ K ⊗ Dⁿ ⊗ I.
- **So what is missing is I ⊗ K ≃ I × K for a groupoid K.**

This is true in 𝒬, so the model does not exclude a derivation. Known without (C1′): the mixed cells of I ⊗ K are invertible, its ends are K, and every map from it to a groupoid is constant along I (`groupoid-on-the-right.md`). Missing is that its crossing arrows H → K are an equivalence. *An idea:* two crossing arrows a, b give a map K ⊗ I ⊗ I → I ⊗ K, by a, then b, then a connection I ⊗ I → I. That is a 2-cell between them, in each direction. So H should be codiscrete over K, and by the statement on maps to groupoids it is not empty. I have not carried this out.

## 3. The two sets, judged from the wanted results

| | Set 1: (prod), (full) | Set 2: (prod), (img), (cells) |
|---|---|---|
| Ideas | ⊗ is × once mixed cells are inverted. Core and full image are inverse | ⊗ is × once mixed cells are inverted. A full image has only the given objects. An object is its cells |
| Operation symbols | (prod), and two for (full) | (prod), (img), (cells) |
| Every row of `wanted-results.md` §3 marked **O** | yes, by (gen) | yes, since (cells) gives (gen) |
| Full subcategories | yes, by (img) | the same |
| Bijective on objects and on n-cells for every n implies equivalence | only for objects of a given finite dimension | yes |
| Arity | L, X, G, g, p | X, Y, f, and Core([D, –]) over ℕ. It uses ℕ and the family D |
| Known to be false | nothing | nothing |

**Set 2 proves everything that set 1 proves,** since (gen) and (img) give (full) back. What it adds is the row in the middle.

*Is that row wanted?* I think so. An ω-category is given by its cells, and a user who has matched the cells of two of them in every dimension expects to be done. *Example.* Let F, G be two ω-categories with a map between them that has been computed by recursion on n to be bijective on n-cells, such as two presentations of a free ω-category on a graph with cells in every dimension. (gen) reduces the claim to the homs, then to their homs, and never ends. I know of no derivation from (gen). This is the kind of thing Anthony's criterion speaks about: true, expected, and not available otherwise.

*What one gives up.* (full) is one sentence with two directions. In set 2 its two halves are apart. But the halves were always two operation symbols, and (gen), "B is generated by its objects and all arrows between them", is the less familiar one. (cells) is a sentence that every reader knows.

**Recommendation: set 2.** Nothing is lost by the change, since every use of (gen) goes through Proposition 1.

**(prod) stays in its general form in both sets.** The form for groupoids has a condition, and the reduction is not complete. If it were complete, it would explain (prod), and it would not improve it as a rule.

## 4. Items

| Item | Owner |
|---|---|
| I ⊗ K ≃ I × K for a groupoid K, without (C1′) (§2.3). It decides only how small (prod) could be | the same |
| Whether set B replaces set A in the spec | "Make the kernel uniform in CaTT style" |
| The points of §5 | the author of the note |

## 5. The second version

The row is now in `wanted-results.md`, and the note recommends the set that is set 2 here. I agree.
- *The family D* (§1 there). The signature is right. Over n + 1 it gives Dⁿ ⊗ I with its ends collapsed to s and t.
- *Theorem 2* (§3 there) is Theorem 2′ here. In its step 2, the mixed cells of K against D are invertible because K is a groupoid on the left, which the present rules give. Those of B against K are invertible by Theorem C of `groupoid-on-the-right.md`, first sentence.
- *Models* (§4 there). The inductive and the coinductive case hold. The remark on Goldthorpe's paper is a direction for a search, and nothing rests on it. I did not check the citation.
- *Canonicity* (§5 there). On closed points and on cells of numeral dimension the inverse is the one in the premise. ✓ That is enough, since a closed number is ≡ to a numeral.
- *Two small points.* (1) The name "Whitehead's theorem" suggests the statement about homotopy groups, which (cells) does not give (§1 here). "An object is its cells" is better. (2) The sentence in the spec, "no rule concludes a ≡ b from infinitely many cells", should be reworded when (cells) enters.
