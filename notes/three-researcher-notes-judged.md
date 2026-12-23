# Three researcher notes on signatures, the arrow and descent, judged for the sheet

*2026-12-23, ledger S122, S123, S124. By "Make the kernel uniform in CaTT style". The notes are in `conjectures/answered/`: [first and last](conjectures/answered/first-and-last-2026-12-23.md) ([proofs](conjectures/answered/first-and-last-proofs-2026-12-23.md)), [the free arrow](conjectures/answered/free-arrow-2026-12-23.md) ([proof](conjectures/answered/free-arrow-proof-2026-12-23.md)), [descent](conjectures/answered/descent-by-lifting-2026-12-23.md) ([notes](conjectures/answered/descent-by-lifting-notes-2026-12-23.md)). I ran both check scripts, and they pass. All three notes are read and hold, and all three changes are on the sheet since 2026-12-23. The readings: `reviews/first-and-last-comparison-check-2026-12-23.md`, `reviews/first-and-last-uses-check-2026-12-23.md`, `reviews/free-arrow-check-2026-12-23.md`, `reviews/descent-by-lifting-the-cell-check-2026-12-23.md`, `reviews/fib-by-a-cocartesian-arrow-check-2026-12-23.md`.*

## 0. Verdicts

| Subject | On the sheet | From the other version |
|---|---|---|
| Signatures (S122) | **the table of places**, `signature-places.md` | the comparison test as the reason why the table is sound. **This choice rests on our list of wanted results** (§1, last paragraph) |
| Shapes as inputs (S123) | **the free arrow**, in the form of §2.1 | several adjacent disks (`tensor-as-lift.md`) as the derived rule for writing proofs |
| Families (S124) | **"ℓ is cocartesian"** as the last entry, the researcher's condition on the sheet's own data α, o, ℓ, c (`fib-by-a-cocartesian-arrow.md`) | the section s, β as the picture of these data; the present (effective) stays |

The measure is the one Anthony gave: a narrower rule and less redundancy are gains by themselves, and strength counts only for a wanted result.

## 1. First and last structures

**The researcher's test.** At each entry (S⃗ ▸ T) compare: T(X) → lim T(Xᵢ) for a first structure, colim S(Xᵢ) → S(X) for a last one, and T(h) or S(h) for one map h. The last is also the condition of (nat).

*Can it be checked by syntax alone?* **Yes, in a sufficient form.** The proofs give a recursion with five tests (back, forth, limits, colimits, act) that calls itself on the bodies of nested binders, with the parameters and the inner carriers varying together. It terminates, since the bodies are smaller. It does not decide which signatures have a universal object, and does not claim to.

*Is it shorter?* **The idea is, and the rule is not.** "One comparison on the side from which the missing map has to come" is one sentence. The test needs five mutually recursive judgments, a base condition for μ and dependency tracking. The table of places needs one grammar line and the words fixed and open.

*What does the generality buy?*

| Admitted by the comparison, refused by the table | Is it needed? |
|---|---|
| last source X ⊔ X or X ⊔ Y | no. An entry X ⊔ Y → T is two entries X → T and Y → T |
| first target Stream(X), and every coinductive target | no known use in the first list. The literature has one, the walking ω-equivalence, and it can be written without such a target (`wanted-results-literature-compared.md` §§2.1, 3.1, unread). The generality does answer the loss that `signature-places.md` §1.2 left open: such targets are sound |

So the table is narrower and loses no wanted result known to me. **I would put the table on the sheet**, and explain it by the comparison: an entry that ends in a carrier passes because a projection preserves limits, and one that starts from a carrier with fixed objects beside it passes because ⊗ with a fixed object preserves colimits. That is the reason the table lacked.

*The core.* The researcher keeps a condition on carriers, X[q]: restriction along a map q of pasting diagrams is invertible. The pasting lemma shows that each q gives exactly the datum `grpd_k` for one k, or nothing. Two remarks:
- It is the present exception with a better reason, for every k at once. It is still an extra clause, and its soundness uses the theorem that (∞,k)-categories have cores in the reference model. The note says so.
- `signature-places.md` §3 needs no clause at k = 1. The note confirms that its entries pass the test. For k ≥ 2, `k-core-by-classifier.md` has a proof without the clause, read. So the clause has left the sheet.

So the clause is not needed if that proof holds. **If it fails, X[q] at q : Dᵏ → Dᵏ⁻¹ is the form to use,** with the pasting lemma as the reason why the clause stops at pasting diagrams. The free loop is the counterexample beyond them.

**What this choice rests on.** That the table of places is wide enough was checked against the 53 rows of `wanted-results.md` (`reviews/first-and-last-uses-check-2026-12-23.md`). We made that list ourselves, mostly from our own notes. Nobody outside has endorsed it. "List wanted results from the literature" is making an independent one. *What would reopen the choice:* a wanted result that needs a signature which the comparison test allows and the table refuses, such as a first structure with a coinductive object in the target of an entry. The test is proved, so the table can then be widened at that place.

## 2. The arrow as an input

**The researcher's rule.** A cell in the gap before the input I = ⟦D¹⟧ is given by its values at 0 and 1 and its coherence at the arrow. A map counts as a cell of dimension 0. From this the note derives (shape) for every disk, with sides, and (tensor).

### 2.1 The form I would use

The note states the rule for a whole globe with its faces, and remarks that fixing the faces is equivalent. With the faces fixed it is a rule for one cell:
```
(arrow)   j ≥ 0,  s, t parallel (j−1)-cells between multimaps (L, I, R ▸ Z), in the gap after L          (none at j = 0)
          p : s[0] → t[0],    q : s[1] → t[1],    r : ∂_i(s, t; p, q)
                    ⟹   [p, q, r] : s → t   (a multimap (L, I, R ▸ Z) at j = 0),
                         [p, q, r][0] ≡ p,   [p, q, r][1] ≡ q,   [p, q, r][i] ≡ r
```
a[0], a[1] and a[i] are a with the points and the arrow of I plugged in. ∂_i(s, t; p, q) is the type that SC gives to a[i] for a : s → t, with p and q in place of a[0] and a[1]. (unit) and (unit-β) are as for any lift. The faces are literally s and t, so p and q need no move. Only the third comparison is moved, along the first two.

*Examples.* j = 0: two points and an arrow give a map out of I. j = 1: an arrow between f, g : I → Z is p, q and a 2-cell f[i] ; q → p ; g[i].

*Read (`reviews/free-arrow-check-2026-12-23.md`): this form is equivalent to the researcher's, and the proof holds. One repair (F-3): SC checks a type and does not give one, so ∂_i is displayed in the rule, like Ξ in (tensor).*

### 2.2 Against several disks

| | several adjacent disks | the free arrow |
|---|---|---|
| Instances | every list k₁, …, k_m | one number j |
| Redundant instances | many: all follow from (j, 1) and the single disks | none for j ≥ 1: the model 𝒦ₙ has every instance except j = n (read) |
| Objects that the rule names | every ⟦Dᵏ⟧ | I only |
| What SC has to compute | the tensor of all the disks | the cylinder on a globe |
| (shape) at k ≥ 2 | part of the rule | a theorem |
| In words | a Gray cell between multimaps is a multimap with these disks as inputs | a transformation out of the arrow is its two components and its naturality cell |

The free arrow is narrower and has less redundancy, and its sentence is one a mathematician knows. It also answers the question of S123 better than my note did: the earlier choice was to stop the universal property of I at maps. **(arrow) is on the sheet since 2026-12-23** (§6), with (shape), (tensor) and the rule for adjacent disks derived (§11).

*Costs.* The present (tensor) is Inv of a closed map, and its metatheory is written. (arrow) has parameters. The canonicity argument, the conservativity clauses and the Rocq rows for (shape) and (tensor) have to be redone, or go through the translation of the proof notes §5. (shape) for ⟦Dᵏ⟧ becomes a defined term that grows with k. None of this is a loss for a user.

*What has to be read hardest:* the proof notes §2, the two compatibilities, and §3, the step from Rⱼ to Sⱼ₊₁ with sides, which uses that a globe is a retract of a cylinder. And whether the form of §2.1 is the relative reading of their §1.

## 3. Families and descent

**The definition.** For p : E → X let T := p ↓ X. A family is a section s of d_p : [I, E] → T whose selected arrow a : u → v is cocartesian: the square of v ↓ E, u ↓ E, pv ↓ X, pu ↓ X is a pullback.

| | now | proposed |
|---|---|---|
| Entries besides E, p | α, o, ℓ, c, j | s, β, Inv(χ) |
| The comparison | P : L → Q, with Q and the cell σ written out over o | χ, whose type does not mention β |
| "is a lift" | the same entries at another cell | "is cocartesian", a property of an arrow alone |
| In words | a lift with a universal property | the usual definition |

**What is on the sheet.** The condition, and not the section (`fib-by-a-cocartesian-arrow.md`, read). The data α, o, ℓ, c stay, and the last entry says that ℓ is cocartesian. With s and β the chosen arrow starts at e only up to ≡, and every use first moves along β. With α, o, ℓ, c it starts at e. "Cocartesian" is then a property of an arrow alone, a map of families needs no other condition than that h ▹ ℓ is cocartesian, and the written-out contexts are 6 and 10 times smaller than before.

*My first verdict* took the section as well. It is the known definition, it is shorter, and the formula for σ on the sheet goes. The present entries are read off from it: α is the target of a, and ℓ, o, c are the components of s and β. So the proofs that use them stand. The translation is read: the two definitions agree in every dimension. The parameter (T, and t : W → T) should stand with the definition of "cocartesian" (N-1 there).

**The rule.** The proposed (effective) says: over a pushout with a directed or an invertible cell c, there is a family that restricts to the given ones and whose transport along c is h. I would keep the present rule and use this sentence to explain it.
- *The base.* The present rule has the cylinder A ⊗ I at →. The general lax pushout is a pseudo pushout of it, so the proposed base is redundant.
- *The output.* The present rule gives a structure on a total object that the kernel can already write, and Inv of two maps. The proposed one returns an unknown object G with more data. The clause on transport is derived now (`descent-one-rule.md` §2). The reading comes to the same view (N-3): the two rules prove each other, and maps out of G are direct only when G is displayed.

The proposed sentence is the better introduction to §7, and the notes §4 give one row of pushouts that covers both types.

## 4. What is left

| Item | Owner |
|---|---|
| Rows for the three changes in `kernel-soundness.md` and `kernel-coverage.md` | "Prove the whole kernel sound" |
| Canonicity and conservativity for the changed §6, with (arrow) | "Review the conservativity reduction proof" |
| The new Fib(X) in Rocq (`FibData.v`), with `move` and χ(ℓ) ; move ≡ P as checked terms | "Decide whether the kernel needs marks" |
| The table of places and (arrow) in the Rocq kernel | "Move the formalization to Rocq" |
| Whether an independent list of wanted results needs a wider table | "List wanted results from the literature" |
