# A second reading of `tensor-rule-independence.md`: the Proposition of §2, and §§3 to 5

*2026-12-23. Thread "Extend classifiers and fibration colimits", at the coordinator's request. Argument level. The first reading, of §§1 and 2, is `tensor-rule-independence-check-2026-12-23.md`.*

## 0. Verdict

- **The Proposition of §2 holds:** (tensor) at (D¹, Dʲ⁺¹) gives it at (D¹, Dʲ) as a retract. So no finite set of cases is enough, and any infinite set is.
- **§3 holds in every row.** One reason in it is wrong: the row for split idempotents (Q1).
- **§4 holds.** Its last sentence says more than the table shows (Q2).
- **§5: each rule has a wanted result.** Two entries need a precision:
  - (img): commutative monoids do not separate (img) from its weaker form (Q3);
  - (tensor): its place rests on S113′ (Q4).
- **Something stale was fixed in `wanted-results.md` §3.2.** The (cells) row said "With ⊗: open". The model 𝒩 settles that (Q5).

## 1. The Proposition of §2

Write s : ⟦Dʲ⟧ → ⟦Dʲ⁺¹⟧ for the source and d : ⟦Dʲ⁺¹⟧ → ⟦Dʲ⟧ for the collapse of the top cell. Then s ; d ≡ 1.

Let c : ⟦Q_{1,j}⟧ → ⟦D¹⟧ ⊗ ⟦Dʲ⟧ and c′ : ⟦Q_{1,j+1}⟧ → ⟦D¹⟧ ⊗ ⟦Dʲ⁺¹⟧ be the comparisons. Suppose g is an inverse of c′.

The maps s′ : ⟦Q_{1,j}⟧ → ⟦Q_{1,j+1}⟧ and d′ : ⟦Q_{1,j+1}⟧ → ⟦Q_{1,j}⟧ are given on generators.
- d′ sends the top generator to the identity of (a, d b), moved by a unit coherence.
- This move exists, because the image of a ⊗ top under I ⊗ d is an identity up to unitors.

On generators:
- s′ ; d′ ≡ 1;
- s′ ; c′ ≡ c ; (I ⊗ s);
- d′ ; c ≡ c′ ; (I ⊗ d).

So (I ⊗ s) ; g ; d′ is inverse to c:
- c ; (I ⊗ s) ; g ; d′ = s′ ; c′ ; g ; d′ = s′ ; d′ = 1;
- (I ⊗ s) ; g ; d′ ; c = (I ⊗ s) ; g ; c′ ; (I ⊗ d) = (I ⊗ s) ; (I ⊗ d) = 1.

Hence every case (1, j) follows from any case (1, k) with k ≥ j. Then:
- an infinite set of cases contains a k ≥ j for every j;
- a finite set does not, since 𝒱_n satisfies every case with j < n and fails at (1, n), §2.

The claim holds as stated.

## 2. §3, the earlier models

| Row | Verdict |
|---|---|
| 𝒢, 𝒬 | holds. In 𝒬, A ⊗ ⟦Dʲ⟧ is computed degree by degree (`product-comparison.md` §1), and the shapes are in degree 0. 𝒢 is also graded, with I₀ = (⊤, ∅, ∅, …) (`what-could-still-go.md` §3a). |
| idempotents split | **holds, for another reason (Q1)** |
| 𝒩 | holds. `cells-and-ghost-disks.md` §2.7: the least marks are closed under ⊗, so ⟦Θ⟧ and ⟦D¹ ⊗ Dʲ⟧ are those of Cat_ω. §2.7 also checks (img) and descent at both types, so 𝒩 is a model of all the other rules. |
| M3, gaunt | holds. Steiner's ⊗ of loop-free complexes is gaunt, and the shapes are. |
| M4 | holds. ⟦D¹ ⊗ D¹⟧ there is the localisation of the Gray square, which is Δ¹ × Δ¹. |
| M5 | holds, trivially. |
| M1 | holds. Only the first structure on (X, z, s) is changed, and (tensor) does not mention it. |

**Q1. The reason in the row for idempotents is false.**
- The row says "disks and their tensors have no idempotents". But ⟦D¹⟧ = I has one: the constant map at an end, I → ⊤ → I.
- The reason that works is in `img-is-independent.md` §§1, 2. 𝓛 is strong monoidal, and ⟦Θ⟧ and ⟦D¹ ⊗ Dʲ⟧ are those of Cat_ω. So ⟦D¹⟧ ⊗_M ⟦Dʲ⟧ = ⟦D¹ ⊗ Dʲ⟧.
- This review corrects the row in the note.

**(nat-β) has gained a reason.** This agrees with `wanted-results.md` §3.2, finding 3. With (nat) by contraction, the morphism 1_σ is written with the cell of (nat-β). So M2 is not a model of a statement on the sheet. It refuted only the bare (nat-β) of the earlier form.

## 3. §4, fewer rules

The sentence on diagrams of shape Θ₁ ⊗ … ⊗ Θₙ is right:
- at n = 1 it is the clause of §6 for Dᵏ;
- at n ≥ 2 it is (tensor).

That 𝒱₁ separates the two is the Theorem of §1.

The table of three models is right, where it can be checked:
- 𝒱₁ satisfies (prod) and (cells) (§1, read).
- 𝒢 and 𝒬 satisfy (cells). Their cells are computed degree by degree, and (cells) is a statement about cells.
- 𝒩 satisfies (prod) and (tensor) (§2.7).

**Q2. The last sentence overclaims.** "A statement that covers two of them would only be their conjunction" does not follow from the table.
- The table shows that none of the three implies another, given the remaining rules.
- It does not exclude a single natural principle that implies two of them. An example would be a statement about maps out of products of shapes that gives both (prod) and (tensor).
- The note's sentence can stay as a judgement, if it says so. *Suggested:* "No two of them imply each other, so a rule that covers two would have to be stronger than both; none is known."

Rule 14 asks this question of every rule. The table answers the weaker part of it.

## 4. §5, the wanted result behind each rule

I compared each entry with `wanted-results.md` §3.2 and with the model that refutes the rule.

| Rule | The result named | Does it need the rule? |
|---|---|---|
| (coh′), (coh-β) | laws of composition; transport computes at refl | yes. All rows use them (§3.2) |
| (eqv) | a structure moves along a proved equivalence | yes. Lemma 0 fails without completeness |
| first and last structures | ℕ, colimits; limits, function objects, streams | yes |
| inputs beside the carrier | natural transformations, currying | yes |
| (nat) with (nat-β) | two maps out of ℕ that agree on 0 and suc are equal | yes. M1 shows this |
| (tensor) | Yoneda; comma projections and free fibrations are fibrations | **yes in the weak sense (Q4)** |
| (prod) at 0 | constant functions | yes. 𝒢 shows this |
| (prod) at 2 | functions on pairs | yes. 𝒬 shows this |
| (img) | commutative monoids | **the example is weak (Q3)** |
| (cells) | ff and surjective ⇒ equivalence | yes. 𝒩 shows this, and (gen) fails there too |
| (effective) at ≡ | ΩS¹ ≃ ℤ, disjoint coproducts, ℕ a set | yes. Sets with discrete homs, M3 |
| (effective) at → | homs of suspensions, paths in graphs, the fibres of a family | yes. ∞-groupoids |
| opaque definitions | none | right |

**Q3. (img): pick an example whose property is not closed under retracts.**
- In the model M of `img-is-independent.md`, a full image gains retracts. §3.5 there notes that for a property closed under retracts the weaker statement "every object of Img(g) is a retract of one of G" is enough, and that it holds in M.
- Commutativity of a monoid is such a property. A retract of a commutative monoid is a submonoid, so it is commutative. So "an object of the full subcategory of commutative monoids is commutative" is plausibly true in M. If it is, it does not show that (img) is needed.
- What fails in M is a property that is not closed under retracts. One example is "has exactly two elements": ⊤ is a retract of ⊤ ⊔ ⊤. The note should name such a row, or say that the commutative-monoid row is given only for its proof.
- The rule keeps its place either way, since (img) is wanted for every property (`img-is-independent.md` §3.5). This is a precision on the example, not on the rule.

**Q4. (tensor): the rows have no other proof. That a row fails without it is shown only without descent at ≡.**
- 𝒱₁ refutes (tensor) and also (effective) at ≡. So "(tensor) is independent" is known only relative to the rules without descent at ≡. That is S113′.
- Under rule 14 this matters for the shape of the sheet, not for the results. If (tensor) follows from all the rules, it becomes a theorem and leaves the list of rules.
- §6 calls S113′ low priority "since no rule waits on it". That is true for the results. It is not true for the list. The item should say that the place of (tensor) on the sheet waits on it.
- *Also:* the entry would be stronger if it named a wanted row that fails in 𝒱₁, not the proof gap "a square cannot be built". The candidate is row 2 of `wanted-results.md` §3.2a, "a 2-cell of C is an arrow of a hom of C". In 𝒱₁, a 2-cell carries the pair (t°, t_x), while an arrow of Hom(x, y) is reached through ⟦D¹⟧ ⊗ ⟦D¹⟧, whose maps out have t_x determined by t°. So the row plausibly fails there. I did not check it in detail.

**The two remarks of §5 hold.**
- *(prod) at 2.* `wanted-results.md` §3.2, finding 2, says the same.
- *(tensor) at every j.* It agrees with the Proposition of §2: a statement about all n-categories uses arbitrarily large j.

## 5. Q5: a stale cell in `wanted-results.md`

The (cells) row of §3.2 said "it does not follow from the rest without ⊗ … With ⊗: open".
- The model 𝒩 of `cells-and-ghost-disks.md` §2.7 satisfies (tensor) and all the other rules, descent included, and refutes (cells).
- So the cell now reads "no: the model 𝒩".

## 6. Items

| Item | Owner |
|---|---|
| Q1: the reason in the row for idempotents | done in this PR |
| Q2: the last sentence of §4 | done in this PR (rephrased) |
| Q3: a non-retract-closed example for (img) | done in this PR (the §5 entry names it, with the caveat) |
| Q4: S113′ decides whether (tensor) stays a rule | written into §6 of the note in this PR. S113′ owns the question |
| Q4, also: whether row 2 of §3.2a fails in 𝒱₁ | the note's author ("Find what was smuggled into the kernel"). Small, not done here |
| Q5 | done in this PR |
