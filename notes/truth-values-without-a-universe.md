# Truth values closed under joins, without a universe

*2026-12-23, ledger S125-R (G38-2). "List wanted results from the literature", at the coordinator's request. By hand, argument level. §1 is a reading of the researcher's answer ([descent](conjectures/answered/families-over-infinitary-initial-algebras-analysis-2026-12-23.md), [joins](conjectures/answered/families-over-infinitary-initial-algebras-joins-2026-12-23.md)). §§2 and 3 are read and hold (`reviews/truth-values-prompt-check-2026-12-23.md`). §4 is unread.*

An **ω-poset** is a poset with suprema of increasing sequences, as an operation. It is *discrete* if x ≤ y implies x = y. Σ is the first poset with ⊥, ⊤ and countable joins, and D is the proposition ⊥ = ⊤ in Σ. "n-category" means a category whose homs between objects are (n−1)-truncated groupoids, for a numeral n ≥ 1.

## 0. Outcome

1. **The answer holds, and all it uses is in the kernel** (§1). So 0 ≢ 1 in the Cauchy reals follows from ¬D, and ¬D from one ω-poset that is not discrete. This needs less than Theorem 38b of `sketched-rows-written-out.md` §15.7, which asks that a join is true only if a member is.
2. **The kernel's categories do not give more than its posets** (§2, Theorem 1). D holds iff every n-category with finite colimits and colimits of sequences is the point, for every n. So one such n-category with two different objects would give ¬D. For (∞,1)-categories this is open.
3. **What a countermodel must avoid** (§3). If D holds somewhere, then there LPO is false, and there is no subobject classifier and no set of covers of ℕ that refine all others. Passing to objects with a group action, or to sheaves on a connected and locally connected space or site, cannot produce it from a base where ¬D holds.
4. **Whether the kernel proves ¬D is open.** I tried the constructions the kernel has besides sets (§4). Each stops at the same place: a sequence of objects that exist merely has to be lifted to codes.

## 1. Reading of the answer

### 1.1 Joins

**Holds.** I went through §§1 to 4.
- *§1.* h(x) ≤ a iff (T(x) ⇒ a = ⊤), by induction on x with a universally quantified. At a join, T(x_n) ⇒ T(⋁ x) gives the hypotheses, and the join is below a. So the order of Σ is implication of truth, with no recursion into propositions.
- *§2.* (4) ⇒ (1) is the test of §1 at a := p(s). The intervals give finite meets. Both right.
- *§3.* The cuts U : ℚ → L with U(q) = ⋁_{r<q} U(r) form a complete premetric space. The limit is a cut because U_δ(t) ≤ V(t + δ), and one shift η + 2θ/3 works in both directions. At q = 1 the cuts of 0 and 1 are ⊤ and ⊥. **The step that Theorem 38b needed and this one does not:** nowhere does a join being true give a member that is true.
- *§4.* For a bounded ω-poset X, the central idempotents among the inflationary monotone maps X → X that keep suprema form a poset with countable joins, and its bounds are 1 and the constant map at ⊤. They agree only if ⊥ = ⊤ in X. Composition is the binary join: fg is idempotent as f and g commute, and f, g ≤ h gives fg ≤ hh = h. Right.

*What it uses, and where the kernel has it.*

| Used | In the kernel |
|---|---|
| Σ, and maps out of it | a first structure: a set with ⊥, ⊤, a binary join, a join of sequences, and equations |
| Induction with "for all a" in the motive | the locus is a last structure with an entry from the product with L (`standard-results-written-out.md` §6, Theorem 9) |
| X^X, sections of the intervals, the maps that commute with all others | last structures. An equation for all arguments is an equation between two maps out of the object of arguments |
| "merely", in the definition of ∼_ε | (−1)-truncation, a first structure |
| Disjoint 0 and 1 in the decidable order of ℚ | (effective) at ≡ |

No universe, no classifier, and neither (img) nor (cubes). With Theorem 38a this gives:

> **Corollary.** If there is an ω-poset with x ≤ y and x ≢ y, then R is a complete Archimedean ordered field.

### 1.2 Descent

**Holds.** The three points that carry it:
- *The least closed family.* P is made as a first structure over A, with an auxiliary sort for each subformula, so that nothing is chosen under a ∀. It solves the clauses iff C(P)(h) ⟺ C(P)(k) whenever a(h) = a(k). *Why:* P(a(h)) gives merely a k with a(k) = a(h) and C(P)(k).
- *The coequalizer.* a : H(A) → A is the coequalizer of the outer values of the equations: B gets the structure b = q H(p), and i a = b H(i) = q H(p i) = q. The proof does not need that H keeps epimorphisms, so arities may be infinite.
- *Flat equations.* If both sides apply one operation to variables, the test is the given compatibility.

So for flat equations a family of propositions over a first structure is given by clauses, with arities of any size. The version for objects uses a homotopy coequalizer. In the kernel that is a first structure, and descent along it is (effective) at ≡.

*For what we want:* the equations of a poset with joins are not flat (⋁ of a constant sequence is its value), and neither is the separation rule of R. So this part does not decide G38-2.

## 2. Categories in place of posets

The kernel has first structures that are not sets, among them free categories with colimits. Do they reach further?

> **Lemma 1.** Let C be a category with pushouts and colimits of sequences, and a an object of C. The maps a → x with x ⊔_a x → x invertible form an ω-poset E(a), as a full subcategory of a ↓ C.

*Proof.* The condition says that Map(x, z) → Map(a, z) is monic for all z. So for x in E(a) the groupoid of maps x → z under a is a proposition, for every z under a. So E(a) is a poset. (Its objects are full, `full-by-image.md`.) A map ℕ → E(a) with s_n ≤ s_{n+1} gives a functor from the free category on 0 → 1 → 2 → … to a ↓ C, as the arrows are unique. Its colimit x in C has Map_a(x, z) = lim Map_a(s_n, z), a limit of propositions. So x is in E(a), and it is the supremum. ∎ No choice is made: the sequence is one of objects of a ↓ C, not of codes for them.

> **Theorem 1.** These are equivalent:
> 1. D;
> 2. every ω-poset is discrete;
> 3. for every numeral n ≥ 1, every n-category with finite colimits and colimits of sequences is the point.

*Proof.* 1 ⟺ 2 is §4 of the answer. 3 ⟹ 1: Σ is a 1-category with finite colimits and colimits of sequences.

2 ⟹ 3. Let C be such a category. By Lemma 1, with a as a parameter, every a → x in E(a) is invertible: 1_a is the least element of E(a), so 1_a ≤ x is an equality. Let m ≥ 0 and let all groupoids Map(b, z) be m-truncated. Define b ⊗ S⁻¹ := ∅ and b ⊗ S^{k+1} as the pushout of b ← b ⊗ S^k → b. Then Map(b ⊗ S^m, z) is the groupoid of maps from S^m to X := Map(b, z). The projection b ⊗ S^m → b gives the constant maps X → X^{S^m}. The fibre of the evaluation X^{S^m} → X at x is Ω^m(X, x), which is a set. The constant maps are a section of this evaluation, so they are monic, and b ⊗ S^m → b is in E(b ⊗ S^m). Hence it is invertible, and Ω^m(X, x) is a point for all x. So X is (m−1)-truncated. After finitely many steps all Map(b, z) are propositions. Then C is an ω-poset, so it is discrete by 2. It has a first object, so it is the point. ∎

*Example.* The category of the sets in a given family (`directed-classifier.md`) that has ∅ and ⊤ is not the point. So if D is not refuted, no such category can be shown to have finite colimits and colimits of sequences, whatever the family is.

*For (∞,1)-categories* the induction has no start, and I do not know whether 3 holds. In a stable category the maps in E(a) are all invertible: x ⊔_a x ≃ x says that the cofibre of a → x is 0. So Lemma 1 gives nothing there. An (∞,1)-category with countable colimits and two different objects does not obviously give ¬D.

## 3. What a countermodel must avoid

D is one proposition, so a model where ¬D is not provable gives, over the subobject D of ⊤, one where D holds. Suppose D holds.
- *LPO is false.* With LPO every increasing sequence in Bool has a supremum. So Bool is an ω-poset, and 0 ≤ 1 is not an equality.
- *There is no subobject classifier, and no set of covers of ℕ that refine all others* (Theorems 38b and 38c). So countable choice fails too, and with it the usual realizability models and setoid models are excluded.
- *It is not enough to add an action or a topology.*

> **Proposition 2.** Let Δ : 𝓔₀ → 𝓔 keep finite limits, finite coproducts, ℕ, and exponentials. If 𝓔₀ has an ω-poset with a global x ≤ y and x = y impossible, so has 𝓔.

*Proof.* The object of increasing sequences in L is made from L^ℕ and the order by finite limits and exponentials. So ΔL has an order and a supremum operation, and the equations hold. The equalizer of Δx and Δy is Δ∅ = ∅. ∎ Such Δ are the constant objects in the actions of a group, and in the sheaves on a locally connected site. The model of Roberts where the covers of ℕ fail (arXiv:1311.3074) is made from group actions of this kind, over sets.

So a countermodel must fail countable choice in an essential way, and not have, in some hidden corner, truth values that come from a better behaved base. I have none.

## 4. Attempts to build one in the kernel

| Candidate | What happens |
|---|---|
| Propositions "f has a value 1", for f : ℕ → Bool, up to equivalence | an increasing sequence of them exists merely as a sequence of f's. This is the known gap for the quotient of the delay monad |
| The delay monad itself, a last structure, with the sequences given as data | all suprema exist, but its order is not antisymmetric, and the quotient is the first line |
| Decreasing maps ℕ → Bool, with the pointwise order | the supremum needs LPO |
| The classifier of a given family of propositions or sets | a sequence of members exists merely. Iterating the construction does not close it after ω steps, since a sequence need not stay in one step |
| Trees that are codes for countable joins | truth is defined and right on trees (no equations). On the quotient the join is missing |
| The free category with finite and sequential colimits on one object p | that ∅ → p is not invertible is the same kind of question. The family b ↦ Map(p, b) exists with no recursion, but not the value of it at a colimit |
| Families over a first structure by (effective) | gives flat equations (§1.2). The law for constant sequences is not flat |

**What is common to them.** Where equality of codes is a negative condition (a ∀ of decidable ones), as in products and last structures, a join is not computed. Where it contains an ∃, it comes from a quotient, and a sequence does not lift.

## 5. Items

| Item | Owner |
|---|---|
| ¬D, or a model of the first structures where D holds. For researchers: `conjectures/outbox/truth-values-from-initial-algebras.md` | this note's author |
| Theorem 1 for (∞,1)-categories | not needed for G38-2. It is a question of the prompt only as part of the general one |
