# Check of the researcher's answer on the smallest kernel: is the mathematics right?

*2026-12-23, "Check the strict inner interchange proof", at the coordinator's request (ledger S112). Read: `conjectures/outbox/smallest-uniform-type-theory-answer.md` in full. Checked by hand, argument level: §3 (S, D, G, F, K, R), §3 E, §§6–8, and W5, W6, W8, W23, W25, W27–W29, W31, W40. The other derivations were read and not checked (§7). The comparison with our kernel belongs to "Ask researchers for the smallest kernel". I read no other review of this answer before writing.*

## 0. Verdict

| Question | Verdict |
|---|---|
| Full image for families (F) | **Sound.** It is the full subcategory of Cat_ω on a small list of objects |
| Marked localisation (G) | **Sound**, given the theorem cited. **Hard to use:** the test at a variable height can't be reduced to the finitely many generating cells (§2) |
| Hom formula for squares (R) | **Correct** (§3) |
| Naturality of terms (N), §§6, 7 | **Sound.** The proof over spans holds, with the right treatment of function objects and full images (§4) |
| Conditional canonicity (§8) | **Its hypotheses can't hold for the rules as written, and canonicity is false for them** (§5). N lacks a law at the identity. One added clause removes this counterexample |
| W8, W23, W27, W28, W29, W40 | **Correct.** Also W5, W6, W25 and W31. W28 and most of W27 are assumed in K. W29 and W40 are F itself |
| Recursion into objects with univalence for objects | **I found no contradiction** and I see why there is none (§6). The price is that ⋆ is used as a universe of the kind that is not an object |

## 1. The family rule F

*Reading.* Fam(A) is the core of the category of functors A → Cat_ω for the cartesian enrichment. The rule takes a small type S of generators v_s, and gives B with U : Fam(B) such that maps A → B are the families whose fibres are merely some v_s. This is the full subcategory of Cat_ω on the v_s.
- It is small: a small set of objects, with small homs [v_s, v_t]. It is complete, as a full subcategory of a complete one. ✓
- *The orientation of its homs.* H_C(x, y) has the W-points W ⊗ I → C with constant ends. By the sign rule ∂(w ⊗ i) = ∂w ⊗ i ± w ⊗ ∂i, the second term collapses, so the suspension is covariant in W. Hence H_B(s, t) ≃ [v_s, v_t], and not a dual. ✓ This is the same calculation as in `disks-and-cell-object-check-2026-12-23.md` §1.
- *The clause Fam(iS) ≃ Π(s:S) ⋆* is families over a groupoid as maps E → B. ✓
- *Edge(X, Y) ≃ M(X, Y)* is a functor I → Cat_ω. ✓
- *The vertices of a globe* (O(I) has only the two ends, merely): the retract argument through the full image of the two ends holds. ✓

**Why it does so much.** A family is a map into B, for a B that depends on the finite list of families in use. So a family over a colimit is given piece by piece by the universal property of the colimit. No fibration occurs. In particular nothing here needs a comma projection to be a fibration, or the lax square of our S113.

## 2. The marked comparison G

*Sound.* A × B is A ⊗ B with the cells x ⊗ y inverted, for x, y of positive dimension. The test ranges over D(r+1) → A and D(s+1) → B. Every mixed generator of a tensor of two globes is a tensor of two faces, so these tests see all of them. The converse is clear, since the product sends such a cell to a degenerate one. ✓ This is our (prod).

*What is missing for use.* b_rs : D(r+s) → D(r) ⊗ D(s) is a family over N × N. Its values are fixed at numerals only. To apply the rule, a user has to give Inv(h (x ⊗ y) b) for all r and s at once.
- *Example.* Take A = B = I and a square h : I ⊗ I → C whose 2-cell is invertible. The user expects a map I × I → C. For r ≥ 1 every x : D(r+1) → I is x′ d, with d the collapse. One then needs that (d ⊗ 1) b factors through a collapse, at a variable r. No rule says how b and d commute there, and I do not see how to derive it.
- The uses inside the answer avoid this. Into a groupoid, or into a target of dimension 1, every cell of that height is marked anyway.
- So W33 is proved as it is stated, but its hypothesis can be checked in fewer cases than one wants. *Repair:* give the faces and collapses of b_rs by recursion, or state the test on generators.

*Detection on globes.* "A map is an equivalence if it is one on maps from every D(r)" is our (cells). ✓ It is used in W5.

## 3. The square rule R, and pointwise invertibility

ΣW × I is the pushout of the two composites "ΣW, then I" and "I, then ΣW" along their common diagonal ΣW. Mapping out of it with fixed ends gives

    H_[I,V](u, v)  ≃  H_V(x, z) ×_{H_V(x, t)} H_V(y, t),

with the legs "compose with v" and "compose with u". ✓ This is for the **cartesian** arrow object. For the lax one the square has a directed cell and the pullback is wrong, as the answer says.

*W6.* Let J ⊂ [I, B] be the full image on the equivalences. The source map J → B is fully faithful, since its hom map is the pullback of "compose with u" for an equivalence u. It hits every object. By W5 it is an equivalence, so an arrow of [A, B] that is invertible at each object is an identity up to a path. ✓

*W5.* The step from homs to all globes is right: maps D(r+1) → A are pairs of objects with a map D(r) → H_A(x, y). ✓

## 4. The naturality rule N

*Statement.* For a term t : O(X) over Γ, X, s : S(X), and a structure map f : X → Y, there is a path f(t[X]) = t[Y].

*The proof in §7.* Terms are read in diagrams over J = Λ × … × Λ, where Λ = (0 ← ∗ → 1). For N the body is read over J × Λ at the span X ← X → Y, with Γ constant in the new coordinate. I checked the points where such a proof usually fails:
- *Function objects are not pointwise.* The answer uses the end over the future of a stage. ✓ At the two maximal stages the future is a point, so there one gets the ordinary function object. This is what gives the two ends their literal meaning.
- *Full images of families.* Taking the image of the fibres at each stage would be wrong. The generators at stage k are the whole diagrams v_s over the future of k, with homs the internal function objects. ✓ A family over a diagram A, whose transitions F_k → A*F_l are arbitrary maps, is then the same as maps A_k → B(k). ✓
- *Univalence for ⋆.* ⋆ at stage j is the core of the diagrams over the future of j. A path is an equivalence of diagrams. ✓
- *"Merely"* is computed at each stage. ✓ No rule uses a choice or a case distinction on truth, so a semantic operation such as "take the other point when there are two" is not definable.
- *Constant extension.* The future of ∗ in Λ is contractible, so ends over it do not change constant data. ✓
- *N inside N* adds one more coordinate. ✓

So N is sound. It allows **every** term as body, with no condition on types that contain X in both variances. That agrees with our Theorem R.

*It says less than our (nat).* The conclusion is about points of X. For a term t : M(K, X), with K over Γ, one gets a path f t[X](k) = t[Y](k) at each object k of K, and not a path of maps K → Y, nor the statement for directed cells of X. The question asked only for points. The same proof gives the stronger rule for a carrier expression as source, which is what we have.

## 5. Canonicity fails without a law at the identity

> **Claim.** For the rules as written there is a closed term of e ⊔ e that is not joined by a path to either tag.

*Proof.* Let S be: a point x of X, and a path E : 1_X = 1_X. Both entries are allowed by the grammar of §6. Let t := x.
1. *An instance.* X := S¹ with x := b, and E the rotation, a path 1 = 1 in M(S¹, S¹) whose value at b is the loop ℓ. Take f := 1 and for h the reflexive comparison. Then nat_(S,x) is a path 1(b) = b, that is, after the unit law, a loop v of S¹ at b.
2. *Two readings.*
   - The one of §7 takes the comparison at x that is part of h. So v is the trivial loop.
   - In the second reading, this one head nat_(S,x) is the first reading followed by the path E(t[Y, s′]), and all other heads are as before. This is defined at every stage of every J by the same formula. It has the required ends. No rule of the answer speaks about nat_(S,x) in any other way. So every rule still holds, and here v is ℓ.
3. Transport 0 along v in the family over S¹ with fibre ℤ and transport n ↦ n + 1, and ask whether the result is 0. This is a closed term of e ⊔ e. The first reading gives "yes" and the second "no".
4. A path from the term to a tag would hold in both readings. The tags are different in both. ∎

*Consequence for §8.* The theorem there is conditional, and its proof from the hypotheses may well be right. But the conclusion is false for these rules, so **the two hypotheses can't both hold.** The place is the last bullet of hypothesis 2, that the gluing lies over the chosen nat path. The answer names this bullet as an open point. It is not open: it fails.

*Repair.* Add the clause that we call (nat-β) (`ad-hoc-primitives.md` §2.3): **nat_(S,t)[X, s, X, s, 1, r] is the unit path,** for every structure s, with r the reflexive comparison. By the lemma there this clause determines nat at every f, for our rule. For the narrower N, whose conclusion speaks of points only, the lemma has to be proved again, since its proof applies naturality to the difference of two candidates, which is a path and not a point. So either add (nat-β) for paths too, or widen N as in §4. We found the same defect in our own earlier rule, with the same example.

*Other comparisons.* I did not examine whether the comparisons in O (the involution), R and F are pinned down in this sense. For universal objects there is no such gap, since the fibres are contractible.

## 6. Looking for a contradiction

The candidates are recursion N → ⋆, the rule (A = B) ≃ Eq(A, B), and full images.
1. *Size.* A paradox of Girard's or Russell's kind needs an index S for all objects. S has to be small, and ⋆, Fam(A) and sums over X : ⋆ are large. I looked for a way to turn a large type into a small one. Path types in ⋆ are small, by univalence, and the membership condition in F is small. M(A, B) is small and equivalent to a large sum, but only for a B that was made from a small S. None of these gives a small S that covers ⋆.
2. *Codes.* By recursion N → ⋆ one gets a small type S_n of codes with a decoding S_n → ⋆, closed one level at a time under [–, –], sums and products over smaller codes. The union over n is a small universe closed under these. It is predicative, and not contradictory.
3. *Univalence against N.* For an equivalence f, N and transport give two paths f t[X] = t[Y]. They need not be equal in the rules as written (§5), but that is no contradiction.
4. *Contravariant steps* such as E ↦ [E, Bool] are allowed in the recursion. In the diagram models the function object is the end, so N stays sound.

*A model.* Read "small" as smaller than an inaccessible cardinal κ. Then ⋆ is the large space of κ-small ω-categories, and all rules hold. Something like κ is needed: with E ↦ [E, Bool] the recursion gives ℶ_ω, and it can be iterated. **Our kernel has a model with fewer than ℶ_ω cells** (`wanted-rows-derivations.md` §1), so this theory assumes more about size.

*Is there a universe?* There is no object of objects, and ⋆ is not a term, so the wording of the constraint is met. But ⋆ is a type into which one maps, over which one sums, on which J and recursion act, and which has univalence. In type-theoretic terms this is a universe that is not itself small. Descent, Yoneda, BAut and effective quotients are short in the answer because of it. Whether this is acceptable is a design question, for the owner's comparison and for Anthony.

## 7. The derivations we may want to borrow

- **W8, adjoint from universal arrows. Correct.** P is the full image, in the pullback of [I, B] along f, of the triples (g_b, b, ε_b). By R, the hom of P over u : b → b′ is the pullback of H_A(g_b, g_b′) → H_B(f g_b, b′), which is an equivalence by hypothesis. So P → B is fully faithful and hits every object. The unit comes from the equivalence of the two cartesian comma objects over A × B, again by R and W5. ✓
  **This proof has no fibration and no lax square.** The row waits for S113 in our list. It needs R, W5 and the full image of a family indexed by Core(B), which we have as Img. So the question for us is whether R is derivable for our cartesian arrow object. If its derivation needs no lax square, the row is free.
- **W23, gluing of families. Correct**, for maps and higher cells too: multiply the indexing pushout by I or Dʳ. It rests on F.
- **W27, Yoneda. Correct.** K gives both halves: L_b ≃ H(a, b), and maps out of L.
- **W28. Correct, and assumed:** it is the first row of K.
- **W29. Correct.** Index by Σ(x : O(C)) P(x). This is our full subobject by Img.
- **W40, W31. Correct, and assumed:** W40 is F with v := F_k, and W31 is its core at one generator.
- **W25, effective quotients. Correct and short.** The family y ↦ R(x, y) lands in the core of a full image of propositions, which is a set, so it descends to the quotient. It rests on F, and so does not replace our proof by the join construction.

*Read and not checked:* W11, W12, W20, W21, W24, W30, W32, W34–W39, W41–W46, and the coherence schema C beyond the test on planar diagrams.

## 8. Items

| Item | Owner |
|---|---|
| Tell the researcher, if a follow-up is sent: canonicity fails without a law for N at the identity (§5), and b_rs needs laws at a variable height (§2) | "Ask researchers for the smallest kernel" |
| Comparison with our kernel, with §§4, 6 above | the same |
| Is R derivable for our cartesian arrow object without the lax square? Then W8 is free of S113 | this thread |
| Checking the remaining derivations, if something is to be borrowed from them | "Ask researchers for the smallest kernel" decides what is wanted |
