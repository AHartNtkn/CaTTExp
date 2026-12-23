# Check of `truth-values-without-a-universe.md` §§2 to 4 and of its prompt

*2026-12-23, ledger S125-R. By "Verify the repaired inner interchange proof", at the coordinator's request. By hand, argument level. The prompt is `../conjectures/answered/truth-values-from-initial-algebras-prompt-2026-12-23.md`.*

## 0. Outcome

- **Theorem 1 holds. Proposition 2 and the other limits on a countermodel hold.**
- **Theorem 3 (§2a), added later, holds too** (§4).
- **The prompt is ready to send,** with small changes, all made (§§3, 4). None changes a question. One took back a claim that was not supported, and one added a hypothesis to item 6.

## 1. Theorem 1

- *Lemma 1.* x ⊔_a x → x is invertible iff Map(x, z) → Map(a, z) is monic for all z. So maps x → z under a form a proposition, and the full subcategory E(a) is a poset. Two objects are equal in it iff they are isomorphic under a, which is a proposition too, so its objects form a set. For an increasing sequence, Map_a(colim s, z) = lim Map_a(s_n, z), so the colimit is in E(a) and is the supremum. ✓
- *1 ⟺ 2.* I checked the poset L of the answer again: composition is the join, since f, g ≤ h gives fg ≤ hh = h. Suprema of increasing sequences are pointwise, central and idempotent. The constant map at the top is central, since every inflationary map fixes the top. ✓
- *2 ⟹ 3.*
  - The least element of E(a) is 1_a, so discreteness makes every a → x in E(a) invertible. ✓
  - b ⊗ S⁰ = b ⊔ b, and Map(b ⊗ S^m, z) = X^{S^m} for X := Map(b, z). The evaluation at a point has the fibres Ω^m(X, x), which are sets when X is m-truncated. A section of a map with sets as fibres is monic. The note did not say "section"; this is added. ✓
  - So X → X^{S^m} is invertible, and Ω^m(X, x) is a point for all x. That is (m−1)-truncated, also at m = 0, where it says that X is a proposition. ✓
  - The hypothesis is about all b and z at once, so the induction goes on. It starts at m = n − 1 and takes n steps, for a numeral n. ✓
  - At the end C is a poset with a least element and suprema, so it is the point. ✓
- *3 ⟹ 1.* In a poset, pushouts are joins, so Σ is such a 1-category. ✓
- *The remark on (∞,1)-categories* is right: in a stable category x ⊔_a x ≃ x makes the cofibre of a → x zero.

## 2. The limits on a countermodel

- *LPO.* It gives suprema of increasing sequences in Bool, so Bool would be discrete. ✓
- *Subobject classifier.* Ω has countable joins, and ⊥ ≠ ⊤. ✓
- *Covers of ℕ, countable choice.* Theorem 38c gives a poset with countable joins and ⊥ ≠ ⊤. Countable choice makes the identity of ℕ refine all covers. ✓
- *"Somewhere".* ¬D fails to hold in 𝓔 iff D ≠ ∅, and then the slice over D is nondegenerate and satisfies D. ✓
- *Proposition 2.* The object of increasing sequences is a pullback of L^ℕ and ≤^ℕ. That the supremum is the least upper bound is a map out of an object made by finite limits and exponentials. So Δ keeps all of the structure. ✓
  - *Actions of a group.* The exponential of two trivial actions is trivial, also for continuous actions of a topological group. ✓
  - *Locally connected sites.* On a basis of connected objects a constant sheaf has constant sections, so exponentials of constant sheaves are constant. ✓
- *Roberts' topos* is a category of continuous actions, over sets, of a group with a topology. It is a topos, so it has a subobject classifier, and ¬D holds there for this reason already.

## 3. The prompt

| | Place | Change |
|---|---|---|
| T-1 | question 2 | "neither implies the other in general" had support in one direction only: a topos where the covers fail. For the other, and among categories that have all the initial algebras, nothing is cited. It now says what is known |
| T-2 | item 4 | L was described as the idempotents that commute with the inflationary maps. They also have to be such maps themselves. The proof is now complete in the prompt |
| T-3 | item 6 | mapping objects that are m-truncated groupoids need the setting of question 3, not that of 𝓔. Said |
| T-4 | item 6 | the reasons for "poset" and "monic", and the last step from a poset to the terminal category, are added |
| T-5 | item 7 | needs 𝓔 nondegenerate. The passage from a counterexample to a slice where ⊥ = ⊤ is said |
| T-6 | item 8 | "all lack the join" was too strong: with countable choice the first has it. Now "not known to exist" |

*The other items.*
- *Item 1.* Right.
- *Item 2.* The proof is complete: b := q H(p) satisfies flat equations because the two sides without their outer operation are natural, and p, i are inverse, as p i = 1 by initiality and i p q = i a = q. ✓
- *The equivalence of the clauses question with truth algebras.* Both directions hold. ✓
- *Item 5* is Theorem 38b, read before.
- *Form.* It leads with the general question. The smallest case is marked as a fallback. All words are defined, and there is no project context.
- *Literature.* I looked up the pages of arXiv:2101.02994, 2102.08812 and 1311.3074. The first two are described correctly at the level of their abstracts. That Roberts' failure is at ℕ is not in the abstract. The natural numbers object is what the proof of his Proposition 3 uses, and an earlier reading here says the same. I did not check the *QuasiDecidable* file.

## 4. Second pass: §2a, §4 and the changed prompt (PR 4014)

*Added the same day. Item 6 of the prompt was changed after the first pass, to Theorem 3 of §2a.*

**Theorem 3 holds.** D holds iff every (∞,1)-category with colimits of sequences is a groupoid.
- *Lemma 2, a poset.* With ηL and Lη both invertible, L is a reflection, so composition with ηF is an equivalence Map(LF, G) ≃ Map(F, G) for G L-local. If there is u : L → L′ under 1, then ηL′ ; uL′ is η′L′, which is invertible. So L′ is a retract of LL′, and L′ is L-local. Then the groupoid of maps L → L′ under 1 is a point. So it is a proposition in every case. ✓
- *Lemma 2, suprema.* Colimits of functors are formed at each object. L keeps colimits of sequences, as they commute. L_n(colim_m L_m) is colim_m L_n L_m because L_n keeps them, and the diagonal of ω × ω is final. Lη and ηL are then colimits of the arrows L_n η_n and η_n L_n. A map out of the free category ω needs only its values on the generators, so no coherence is hidden here. ✓
- *Step 1.* The constant functor at a last object t keeps colimits of sequences, since the classifying space of ω is a point. η at t is the identity of t. So 1 ≤ const_t, and D makes it invertible. ✓
- *Step 2.* The slice has a last object, and its colimits of sequences are formed in C. x is a parameter, which is allowed, as D is one proposition over the base. ✓
- *If.* A poset that is a groupoid is discrete. ✓
- *The consequences* hold, the one on monoids too: a splitting e = s r with r s = 1 in a commutative monoid gives e = 1.

**The prompt.**

| | Place | Change |
|---|---|---|
| T-7 | item 6 | the proof uses the object of functors C → C. In the setting of question 3 only finite limits are assumed, and this object is a limit over all of Δ. So the item now assumes functor categories, and says when they exist: with countable limits, or for a fixed finite truncation. *In the kernel this is no gap,* since it has function objects |
| T-8 | question 3 | "objects of any height give the same condition" was about categories. Reworded |
| T-9 | item 7 | sharper: WLPO fails too, and not only LPO |

**§4, the attempts.** The seven rows describe their constructions rightly, with two corrections, both made.
- *Row 1.* "An increasing sequence of them exists merely as a sequence of f's" was not meant: each member merely has an f, and to get a sequence of f's is the choice that is missing.
- *Row 3.* "Needs LPO" was too strong. All suprema exist iff WLPO holds. If the constant maps with values b_k have a supremum s, then s(0) = 0 says that all b_k are 0, and s(0) = 1 that not all are.
- The paragraph on what is common to the rows is a description, and not a proof that nothing else works. The note does not claim more.

## 5. Open

| Item | Owner |
|---|---|
| ¬D, or a model where D holds | the prompt, and "List wanted results from the literature" |
