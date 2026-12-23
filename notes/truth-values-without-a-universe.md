# Truth values closed under joins, without a universe

*2026-12-23, ledger S125-R (G38-2). "List wanted results from the literature", at the coordinator's request. By hand, argument level. §1 is a reading of the researcher's answer ([descent](conjectures/answered/families-over-infinitary-initial-algebras-analysis-2026-12-23.md), [joins](conjectures/answered/families-over-infinitary-initial-algebras-joins-2026-12-23.md)). §§2, 2a, 3 and 4 are read (`reviews/truth-values-prompt-check-2026-12-23.md`): they hold, with two corrections in §4. §2a was added later the same day and gives more than §2.*

An **ω-poset** is a poset with suprema of increasing sequences, as an operation. It is *discrete* if x ≤ y implies x = y. Σ is the first poset with ⊥, ⊤ and countable joins, and D is the proposition ⊥ = ⊤ in Σ. "n-category" means a category whose homs between objects are (n−1)-truncated groupoids, for a numeral n ≥ 1.

## 0. Outcome

1. **The answer holds, and all it uses is in the kernel** (§1). So 0 ≢ 1 in the Cauchy reals follows from ¬D, and ¬D from one ω-poset that is not discrete. This needs less than Theorem 38b of `sketched-rows-written-out.md` §15.7, which asks that a join is true only if a member is.
2. **The same question for categories of any height** (§2a, Theorem 3). D holds iff every (∞,1)-category with colimits of sequences is a groupoid. So one (∞,1)-category with colimits of sequences and one arrow that is not invertible gives ¬D, and with it 0 ≢ 1 in R. No other colimits and no truncation are asked. §2 is an earlier, weaker form with a different proof.
3. **What a countermodel must avoid** (§3). If D holds somewhere, then there WLPO is false, so LPO too, and there is no subobject classifier and no set of covers of ℕ that refine all others. Passing to objects with a group action, or to sheaves on a connected and locally connected space or site, cannot produce it from a base where ¬D holds.
4. **Whether the kernel proves ¬D is open.** I tried the constructions the kernel has besides sets (§4). Each stops at the same place: a sequence of objects that exist merely has to be lifted to codes.
5. **The averaging form of 0 ≢ 1** (§4a, from the second answer) holds. It is equivalent to a complete premetric space with a short path between two different points (Proposition 5). If WLPO is false, nothing made from ℕ and Bool by limits, function objects, dependent products and sums, sub-objects, and trees without equations is such a space or a non-discrete ω-poset (Theorem 8). So a construction has to use a first structure with a cell entry, of type ≡ (a quotient, equations) or →. Truncation to a proposition does not help.
6. **Effective quotients are needed** (§4b, Theorem 10). There is a category of sets with limits, dependent products, images and initial algebras of all signatures, where D holds and 0 ≡ 1 in R. Only effectiveness of equivalence relations fails.
7. **A countermodel has no small sums, or no small set of generators** (§4b, Theorem 11). So it is not made from sheaves in the usual ways.
8. **What the other three answers settle** (§4c). No row of the list changes. Families of truth values exist for all laws except those that make a join least, on one carrier.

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

No universe, no classifier, and neither (img) nor (fill). With Theorem 38a this gives:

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

*For (∞,1)-categories* this induction has no start, and in a stable category the maps in E(a) are all invertible, since x ⊔_a x ≃ x says that the cofibre of a → x is 0. §2a has another proof, which covers them.

## 2a. All (∞,1)-categories

> **Lemma 2.** Let C be an (∞,1)-category with colimits of sequences, and End(C) the full sub-object of Fun(C, C) on the functors that keep them. Call η : 1 → L in End(C) *idempotent* if ηL and Lη : L → LL are invertible. The idempotent ones form an ω-poset 𝓘(C), as a full subcategory of 1 ↓ End(C). Its least element is the identity.

*Proof.* Idempotent is a property, and so is keeping colimits of sequences (`full-by-image.md`).

*A poset.* Let η : 1 → L and η′ : 1 → L′ be idempotent, with a map u : L → L′ under 1. Say that a functor G : C → C is L-local if ηG is invertible.
- For G L-local, composition with ηF is an equivalence Map(LF, G) ≃ Map(F, G). This is the universal property of the reflection given by L, acting on Fun(C, C) by composition.
- L′ is L-local. The composite L′ → LL′ → L′L′ ≃ L′ of ηL′ and uL′ is the identity, as uη = η′. So L′ is a retract of LL′, by maps for which η is natural, so ηL′ is a retract of ηLL′. That is invertible, and retracts of invertible arrows are invertible.
- So Map(L, L′) → Map(1, L′), composition with η, is an equivalence. Its fibre at η′ is the groupoid of maps L → L′ under 1, so it is a point.

So this groupoid is always a proposition. A full subcategory of 1 ↓ End(C) whose homs are propositions is a poset.

*Suprema.* An increasing sequence L_n in 𝓘(C) is a functor from the free category ω on 0 → 1 → 2 → … to 1 ↓ End(C). Let L := colim L_n, formed at each object of C. It keeps colimits of sequences, as these commute with each other. As the L_n keep them too, LL ≃ colim_n colim_m L_n L_m ≃ colim_n L_n L_n, along the diagonal of ω × ω. Under this Lη is the colimit of the L_n η_n, and ηL that of the η_n L_n. So both are invertible. A map L → L′ under 1 is a point of a limit of the propositions L_n ≤ L′, so L is the supremum. ∎

> **Theorem 3.** D holds iff every (∞,1)-category with colimits of sequences is a groupoid.

*Proof.* *If.* Σ is a poset with suprema of increasing sequences. A poset that is a groupoid is discrete, so ⊥ = ⊤.

*Only if.* Suppose D, and let C have colimits of sequences.
1. *With a last object t.* Let L be the constant functor at t, with the one map η : 1 → L. It is idempotent, since every map between functors with value t is invertible. It keeps colimits of sequences: the colimit of the constant sequence at t is t, because Map(t, z) is the limit of the constant tower on it. So 1 ≤ L in 𝓘(C). By D this ω-poset is discrete (§1.1), so η is invertible. So every object is t, by an invertible map, and C is the point.
2. *In general.* For x in C the slice C ↓ x has a last object, and it has colimits of sequences, formed in C. By step 1 it is the point. So every arrow y → x is invertible. ∎

*Used:* Fun(C, C), commas, full sub-objects, colimits of functors at each object, and that colimits commute (`standard-results-written-out.md` §5). No choice: a sequence in 𝓘(C) is a sequence of functors with a property, never of codes. Idempotent objects of a monoidal category, and that they form a poset, are in Lurie, *Higher Algebra*, §4.8.2.

*Consequences.*
- Theorem 1 follows, and holds with no bound on n: a category with a first object that is a groupoid is the point. It also holds for stable categories, where Lemma 1 gives nothing.
- For an ω-category C whose colimits of sequences have their universal property for the cells of type ≡, apply this to its (∞,1)-core. If D holds, all 1-cells of C are invertible.
- D is also equivalent to: every (∞,1)-category with limits of sequences ω^op → C is a groupoid, by the opposite category. The kernel makes limits as last structures, with no quotient. But the object that has them has to be a category of given objects, and closing that under limits is the gap of §4 again.
- *One object.* A sequence of objects needs no lift when there is only one object. So a monoid M ≠ 1 in which 1 is the only invertible element, and for which each sequence m₀, m₁, … has a universal (c_n) with c_n = c_{n+1} m_n, would give ¬D. I have no such M. For a monoid that is a join semilattice it fails: with a join e ≠ 1, the sequence e, e, … has as its colimit a splitting of the idempotent e, and there is none.

## 3. What a countermodel must avoid

D is one proposition, so a model where ¬D is not provable gives, over the subobject D of ⊤, one where D holds. Suppose D holds.
- *LPO is false, and so is WLPO,* which says that a sequence in Bool is constantly 0 or is not. With WLPO every increasing sequence in Bool has a supremum: 0 if it is constantly 0, and 1 if not. This is least, since an upper bound 0 makes the sequence constant. So Bool is an ω-poset, and 0 ≤ 1 is not an equality.
- *There is no subobject classifier, and no set of covers of ℕ that refine all others* (Theorems 38b and 38c). So countable choice fails too, and with it the usual realizability models and setoid models are excluded.
- *It is not enough to add an action or a topology.*

> **Proposition 4.** Let Δ : 𝓔₀ → 𝓔 keep finite limits, finite coproducts, ℕ, and exponentials. If 𝓔₀ has an ω-poset with a global x ≤ y and x = y impossible, so has 𝓔.

*Proof.* The object of increasing sequences in L is made from L^ℕ and the order by finite limits and exponentials. So ΔL has an order and a supremum operation, and the equations hold. The equalizer of Δx and Δy is Δ∅ = ∅. ∎ Such Δ are the constant objects in the actions of a group, and in the sheaves on a locally connected site. The model of Roberts where the covers of ℕ fail (arXiv:1311.3074) is made from group actions of this kind, over sets.

So a countermodel must fail countable choice in an essential way, and not have, in some hidden corner, truth values that come from a better behaved base. I have none.

## 4. Attempts to build one in the kernel

| Candidate | What happens |
|---|---|
| Propositions "f has a value 1", for f : ℕ → Bool, up to equivalence | each member of an increasing sequence merely has an f, and that does not give a sequence of f's, not even merely. This is the known gap for the quotient of the delay monad |
| The delay monad itself, a last structure, with the sequences given as data | all suprema exist, but its order is not antisymmetric, and the quotient is the first line |
| Decreasing maps ℕ → Bool, with the pointwise order | all suprema exist iff WLPO holds. *If:* the value at n is 0 if s_k(n) = 0 for all k, and 1 if not. *Only if:* take the suprema of sequences of constant maps |
| The classifier of a given family of propositions or sets | a sequence of members exists merely. Iterating the construction does not close it after ω steps, since a sequence need not stay in one step |
| Trees that are codes for countable joins | truth is defined and right on trees (no equations). On the quotient the join is missing |
| The free category with finite and sequential colimits on one object p | that ∅ → p is not invertible is the same kind of question. The family b ↦ Map(p, b) exists with no recursion, but not the value of it at a colimit |
| Families over a first structure by (effective) | gives flat equations (§1.2). The law for constant sequences is not flat |

**What is common to them.** Where equality of codes is a negative condition (a ∀ of decidable ones), as in products and last structures, a join is not computed. Where it contains an ∃, it comes from a quotient, and a sequence does not lift.

## 4a. The averaging form (second answer)

*A reading of `conjectures/answered/truth-values-from-initial-algebras-averages-2026-12-23.md`, 2026-12-23, and two additions. Propositions 5 and 6 are read (`reviews/truth-values-limits-reading-2026-12-23.md`): they hold. The conclusion about limits did not follow from Proposition 6. Theorem 8, from that reading, gives it, and is **unread**.*

**The note on averages holds.** 0 ≢ 1 in R iff there are a rational vector space G, a symmetric convex B ⊂ G, an e ≠ 0 in B, and M : B^ℕ → B with 2M(x) = x₀ + M(Sx) and M(x/2) = M(x)/2.
- *Separation.* For xₙ = 2ⁿv the two laws give 2M(x) = M(Sx) and 2M(x) = v + M(Sx). So v = 0.
- *Completeness.* The formula L = a(tₙ) + 3tₙ M(Sⁿx) follows from the shift law, as 3tₙ M(Sⁿx) = (3tₙ/2) xₙ + 3tₙ₊₁ M(Sⁿ⁺¹x). The error is in (δ + 4tₙ)B, so the tolerance is the strict one.
- *Back.* This uses the ring and the order of R from Theorem 38a, whose proof does not use 0 ≢ 1.
- *In the kernel.* B^ℕ is a last structure, membership in rB is v/r ∈ B, and "merely" is used only in the definition of closeness. Nothing else is needed.

**A form with less structure.** The vector space is not needed.

> **Proposition 5.** 0 ≢ 1 in R iff there is a separated complete premetric space X with a short map γ : ℚ ∩ [0, 1] → X and γ(0) ≢ γ(1).

*Proof.* For "only if" take X = R. For "if", q ↦ γ(max(0, min(q, 1))) is short, so it extends to a map R → X, which sends rat 0 and rat 1 to γ(0) and γ(1). ∎

This is for R what "every ω-poset is discrete" is for Σ. Such an X comes from an ω-poset that is not discrete (§1.1). I do not know the converse, so R may be the easier of the two.

**What stops a construction without quotients.** WLPO says that a sequence in Bool is constantly 0 or is not. Call a set X *separated by tests* if x ≡ y as soon as f(x) ≡ f(y) for all f : X → Bool. Sub-objects and products of such sets are again such, and so are function objects into them. Dependent products along a map need not be (below).

> **Proposition 6.** Suppose one of these:
> 1. an ω-poset X has x ≤ y and a map f : X → Bool with f(x) ≢ f(y);
> 2. (G, B, M, e) is as above, and a map f : B → Bool has f(0) ≢ f(e).
>
> Then WLPO holds.

*Proof.* Let α : ℕ → Bool.
1. Let sₙ be y if α has a 1 before n, and x otherwise. If α has a 1, the supremum is y. If α is constantly 0, it is x. So f of the supremum decides whether α is constantly 0.
2. First, M(e, e, …) = e and M(0, 0, …) = 0, by the shift law: 2M(e, e, …) = e + M(e, e, …), and in the same way for 0. Say f(0) = 0 and f(e) = 1. Bisect the interval from 0 to e. This gives digits dₖ in {0, 1}, with lₙ = Σ_{k<n} dₖ 2^{−k−1} and uₙ = lₙ + 2⁻ⁿ, so that f(lₙe) = 0 and f(uₙe) = 1 for all n. Put c := M(d₀e, d₁e, …), in B.
   - *If f(c) = 0,* let d′ be d up to the first 1 of α and constantly 1 from there on. If the first 1 is at n, the shift law n times gives M(d′e) = lₙe + 2⁻ⁿe = uₙe, where f is 1. If α is constantly 0, then M(d′e) = c, where f is 0.
   - *If f(c) = 1,* use 0 in place of 1 from there on. This gives lₙe, where f is 0, or c, where f is 1.

   In both cases f(M(d′e)) decides whether α is constantly 0. ∎

> **Corollary 7.** If WLPO is false, every ω-poset that is separated by tests is discrete, and no (G, B, M, e) has B separated by tests.

*Proof.* If f(x) ≢ f(y) for one f then WLPO, by Proposition 6. So f(x) ≡ f(y) for all f, since equality in Bool is decidable, and x ≡ y. The same holds for 0 and e. ∎

*Corollary 7 does not cover all limits.* Let X be the set of the pairs (s, u) with s : ℕ → Bool and u a map to Bool from the proposition "s is constantly 0". This is the dependent product of Bool along the inclusion of the point 0 in Bool^ℕ, so a last structure. Let f : X → Bool tell (0, true) from (0, false). For any α compare f(α, const true) with f(α, const false). They differ if α is constantly 0, and agree if α has a 1. So f gives WLPO. If WLPO is false, X is not separated by tests, though it is made by limits. The next theorem uses a condition that dependent products do keep.

Let T be an object with a point. Call X *T-null* if every map T → X is constant, that is, if X → Fun(T, X) is invertible. Let W be the first ω-poset with two points 0 ≤ 1. Let J be the first set with points 0, 1 and a map M : J^ℕ → J such that

    M(x, x, …) = x,    M(x) = M(x₀, M(Sx), M(Sx), …),    M(x, y, y, …) = M(y, x, x, …).

> **Theorem 8.** Let WLPO be false, and let T be W or J, as sets (K-3).
> 1. ℕ and Bool are T-null.
> 2. The T-null objects are closed under limits, function objects from any object, dependent products along any map (Π_p X has T-null fibres if X has, and a T-null total object if the base is T-null too, K-2), dependent sums over a T-null base, sub-objects, and trees without equations whose shapes form a T-null object, with arities of any size. Every proposition is T-null.
> 3. A W-null ω-poset is discrete. A J-null separated complete premetric space has γ(0) ≡ γ(1) for every short γ : ℚ ∩ [0, 1] → X. In no (G, B, M, e) is B J-null.

*Proof.*
1. For maps to ℕ compose with the decidable test "is f(0)". So let f : T → Bool. *For W:* the w with 0 ≤ w ≤ 1 contain 0 and 1 and are closed under suprema, so they are all of W. By Proposition 6.1 for 0 ≤ w, f(0) ≢ f(w) is impossible. *For J:* let t be in J with f(0) ≢ f(t), say f(0) = 0. Run the proof of Proposition 6.2 from 0 to t. For digits d₀, …, d_{n−1} put p = (d₀t, …, d_{n−1}t), where 0t = 0 and 1t = t, and lₙ = M(p, 0, 0, …), uₙ = M(p, t, t, …). By the second law M(p, z) depends only on p and M(z). So M(p, t, 0, 0, …) = M(p, 0, t, t, …), by the third law. This is the midpoint: with digit 1 it is the next l, and u stays, by the first law. With digit 0 it is the next u, and l stays. The rest is as there, with M(p, t, t, …) = uₙ and M(p, 0, 0, …) = lₙ. So WLPO, which is false.
2. Fun(T, –) commutes with limits and with dependent products, and a dependent product over a base has as its fibres products of fibres. A map from T to a dependent sum has a constant first part, and then its second part is a map to one fibre. For a sub-object A of X, a map T → A is constant in X, and its value is in A because T has a point. A proposition is a sub-object of the point. *Trees:* show by induction on w that every g : T → Tree with g(0) = w is constant. The shape of g(t) is constant. So g(t) = sup(s, w_t), and for each position p the map t ↦ w_t(p) is constant by the hypothesis for w₀(p).
3. *W:* x ≤ y gives a map W → X with 0 ↦ x and 1 ↦ y, so x ≡ y. *Premetric spaces:* γ extends to R as in Proposition 5. The interval [0, 1] of R has M, the limit of the partial sums, with the three laws, by Theorem 38a, whether or not 0 ≢ 1. So J → [0, 1] → X sends 0 and 1 to γ(0) and γ(1). *Balls:* the shift law gives M(x, x, …) = x and M(x, y, y, …) = (x + y)/2 in B, hence the three laws. So J → B with 0 ↦ 0 and 1 ↦ e is constant, but e ≠ 0. ∎

*What this gives.* A construction of either kind by the means in 2, from ℕ and Bool, proves ¬¬WLPO. (Not WLPO itself: the hypothesis of Theorem 8 is its negation.) And ¬¬WLPO already gives ¬D, by §3. So such a construction can do no more than that assumption does. In a model where WLPO is false there is none. **What is left is a first structure with a cell entry (K-1), and not a sub-object of a null object:** of type ≡ (quotients, equations, pushouts), or of type → (Σ and W as they are written on the sheet with an order, free categories). Images in a null object and truncations to propositions are sub-objects, so they give nothing new.

> **Proposition 9.** Let 𝔛 be the ∞-topos of sheaves on the Cantor space K := Bool^ℕ. The rules hold in 𝒱_𝔛, and WLPO is false there.

*Proof.* *The rules.* They hold over every ∞-topos (`whitehead-and-cells.md`, Proposition 1), with (cells) in place of (fill). For (fill): in terms of the objects of cells in 𝔛, the hypothesis says that a map and all its iterated diagonals are covers, as "merely" is meant locally. So the map is ∞-connected, and it is invertible if 𝔛 is hypercomplete. K is compact Hausdorff and totally disconnected, so its covering dimension is 0, and the same holds for each clopen part. So 𝔛 is locally of homotopy dimension 0, hence hypercomplete (Lurie, *Higher Topos Theory*, §§7.2.1 to 7.2.3).

*WLPO.* Suppose WLPO holds on an open U that is not empty. U contains a clopen V that is not empty. V has a point x₀ and it is not isolated, so V minus x₀ is a disjoint sum of non-empty clopen V₀, V₁, … that shrink to x₀. Let α : V → Bool^ℕ be constantly 0 on Vₙ for even n and at x₀, and on Vₙ for odd n the sequence with its only 1 at n. It is continuous at x₀, as on Vₙ and all later parts the first n terms are 0 (N-4), and a map to Bool^ℕ in 𝔛 is a continuous one. So it is a sequence in Bool over V. The largest open set on which α is constantly 0 is the sum of the Vₙ with n even, and the largest on which it is not constantly 0 is the sum of those with n odd. Neither contains x₀. This contradicts WLPO on V. So WLPO holds on no such U, which says that it is false. ∎

So by Theorem 8 the kernel does not prove, by the means in 2 there, that a separating space or poset exists. ¬D does hold in this model, as 𝔛 has a subobject classifier. So it says something about these means only, and is no countermodel.

*The same for categories.* If the objects and the arrows of an (∞,1)-category C with colimits of sequences form W-null objects, and WLPO is false, then C is a groupoid: the ω-posets 𝓘(C ↓ x) of Theorem 3 are made from C by limits, function objects and sub-objects, so they are discrete, and the proof of Theorem 3 uses no others.

*With a quotient.* Take the bounded rational sequences, two being equal when their sums Σ 2^{−k−1}xₖ are. The relation is a condition for all n, so it is negative. The quotient has all laws except that M is defined only on sequences that lift to representatives. This is the gap of §4 again. That such lifts can fail is known: the quotient of Cauchy sequences of rationals need not be Cauchy complete (Lubarsky, *On the Cauchy completeness of the constructive Cauchy reals*, arXiv:1510.00639). The first such algebra, with e ≠ 0 not asked, maps to R, and by the above it has e = 0 iff 0 ≡ 1 in R. So there the question is again whether it collapses.

## 4b. Without effective quotients the answer is no

*Theorem 10 and Proposition 9 are **read, hold** (`reviews/null-sets-cantor-space-check-2026-12-23.md`), with N-1 to N-5 written in. Theorem 11 is **read, holds** (`reviews/theorem-11-and-second-prompt-check-2026-12-23.md`), with W-1 and W-2 written in.* Theorem 8 can be turned into a model. The null sets are closed under everything but quotients, and quotients can be replaced by their null reflections.

> **Theorem 10.** Let 𝔛 be the topos of sheaves of sets on the Cantor space, where WLPO is false (Proposition 9). Let 𝓝 ⊂ 𝔛 be the full subcategory of the objects that are W-null and J-null, internally. Then:
> 1. 𝓝 has finite limits, dependent products along all maps, stable disjoint finite sums, ℕ, sub-objects with stable images, and trees with shapes in 𝓝 and arities of any size. In it 0 ≢ 1 in ℕ.
> 2. 𝓝, and each slice of it, has initial algebras for all signatures with infinitary operations and equations, stable under pullback.
> 3. In 𝓝, Σ is the point, every ω-poset is discrete, and 0 ≡ 1 in the Cauchy reals.
>
> So 𝓝 has all that the researchers' question assumes, except that equivalence relations are effective.

*Proof.*
1. Theorem 8.2, read internally in 𝔛. ℕ and Bool are null by 8.1, and finite sums are sums over null bases. They are those of 𝔛, so disjoint and stable. The image in 𝔛 of a map in 𝓝 is a sub-object of a null object, so it is in 𝓝. A cover in 𝔛 between null objects is the coequalizer of its kernel pair in 𝔛, so also in 𝓝. Conversely let e : A → B be a regular epi of 𝓝, and I its image in 𝔛. I is null and e factors through it, so I = B and e is a cover in 𝔛 (N-1). So 𝓝 is regular, with the covers of 𝔛.
2. "Null" can be made part of a signature: for T = W, J add to each sort X an operation c : X^T → X, with the equation c(x) = x(t) for all x : T → X and t in T. If c exists, x(t) does not depend on t. If X is null, c is evaluation at the point. So c is unique, and algebras for the enlarged signature in 𝔛 are the algebras whose sorts are null. The arities T are objects of 𝔛, so the enlarged signature is again of the allowed kind, over 𝔛. 𝔛 has its initial algebras in all slices: X ↦ X^B is accessible and 𝔛 is locally presentable, so there are free algebras, and those that satisfy the equations are reflective. They are stable under pullback, since Π_S sends algebras over S to algebras, pointwise (N-2). This is classical reasoning about the model, and nothing the kernel uses. The sorts are null, limits and function objects agree in 𝓝 and 𝔛, so this is the initial algebra in 𝓝. For a dependent signature, a sort over an earlier null sort is treated fibre by fibre, and the total object is null by 8.2.
3. *Theorem 8.3 is applied in 𝔛,* where the reals of 𝔛 and Theorem 38a are available; Theorem 38a is not needed inside 𝓝 (N-5). The notions of ω-poset and of separated complete premetric space use limits, function objects, propositions and "merely" for sub-objects of null objects, so they are the same in 𝓝 and in 𝔛. By 8.3 every ω-poset in 𝓝 is discrete, so ⊥ ≡ ⊤ in the Σ of 𝓝. The Cauchy reals of 𝓝 are such a space, with the short path rat, so rat 0 ≡ rat 1. ∎

*Where effectiveness fails.* Take Bool^ℕ with "both or neither has a 1". Its quotient in 𝓝 is a null set. If the relation were effective in 𝓝, the quotient of 𝔛 would be a sub-object of that null set, so null. But countable choice holds in 𝔛: every open U of the Cantor space is zero-dimensional and Lindelöf, so each cover of U is refined by a disjoint one, and a surjection onto U has a section over U. For a sequence of surjections choose one section for each n (N-3). So in 𝔛 the quotient is an ω-poset that is not discrete, and by 8.3 it is not null.

**What follows.** ¬D, and 0 ≢ 1 in R, cannot be proved from limits, dependent products, sums, images and initial algebras of all signatures. A proof has to use that some equivalence relation is effective. In the kernel that is (effective) at ≡, for a quotient or for another first structure with cells ≡. This is a statement about sets. I have not checked the other rules of the kernel in the ω-categories built from null objects, so it is not yet an independence result between the rules.

*A countermodel with quotients?* One could take the objects of a topos that are quotients of null ones, and close under what is missing. This cannot work if small sums and images into Ω are kept:

> **Theorem 11.** Let 𝔛 be a nondegenerate Grothendieck topos, and 𝓔 ⊂ 𝔛 a full subcategory that contains the point and is closed under small sums, X ↦ X^ℕ, and images of maps from its objects to *any* object of 𝔛 (W-1). Then 𝓔 has an object V with two different elements ⊥ ≤ ⊤ that is an ω-poset, and even has countable joins that are true only if a member is.

*Proof.* Let V₀ ⊂ Ω be the image of ⊥, ⊤ : 1 + 1 → Ω. Let V_{i+1} be the image of V_i^ℕ → Ω, s ↦ ∃n s(n), and take unions at limits. The V_i increase, by constant sequences. Each is in 𝓔, as an image of V_i^ℕ, or of a sum. Ω has only a set of sub-objects, so V_{i+1} = V_i for some ordinal i. This V := V_i is closed under countable joins. ∎

No choice is used, also outside: the ordinal is that of Hartogs. A pretopos with small sums, disjoint and stable, and a small set of generators is a Grothendieck topos by Giraud's theorem, so it has Ω itself. The theorem says more: subcategories without Ω do not help either. **So a countermodel has no small sums, or no small set of generators.** The usual ways to make models from sheaves are excluded, and so are subcategories of sheaves closed under small sums, images into Ω, and X ↦ X^ℕ (W-2). All three are needed. 𝓝 has sums, X^ℕ, and images of its own maps, but not images into Ω. The quotients of null objects have images into Ω, but X^ℕ only where sequences lift. That does not help: they have exponentials and a classifier of their own (next paragraph). What is left are models of a syntactic or a realizability kind, or with a proper class of generators. This also shows why an internal proof is hard: the argument iterates as long as needed, along an ordinal that comes from the set of all sub-objects of Ω. The kernel has the stages over any given well-founded order (§4c), but no order that is known to be long enough.

**Sequence lifting and the candidate** (read, holds). For a Grothendieck topos of sets, the [full category of ambient effective quotients](conjectures/answered/truth-values-from-initial-algebras-null-quotients-2026-12-23.md) is again a Grothendieck topos if Bool is null. Its classifier is the union in Ω of all subobjects covered by null objects. Thus it has dependent products, the initial algebras and a non-discrete ω-poset. Over the Cantor space it is the whole topos. The proof uses small coproducts indexed externally and does not assume closure under ambient countable powers, a hypothesis of Theorem 11.

In [two examples](conjectures/answered/truth-values-from-initial-algebras-sequences-2026-12-23.md) WLPO is false and there are increasing sequences of classes that do not lift even locally on a cofinal subsequence. This holds both for truth and for fast Cauchy sequences. In one example both quotients still have the required operations. In the other, [one further quotient](conjectures/answered/truth-values-from-initial-algebras-second-stage-2026-12-23.md) gives Σ and R. For completeness of the first real quotient, [one approximation per term](conjectures/answered/truth-values-from-initial-algebras-precision-2026-12-23.md) at a prescribed precision suffices. These three notes are **read, and hold** (`reviews/truth-values-sequences-reading-2026-12-23.md`). These results leave the last line of §4c open.

## 4c. The other three answers, and what they settle

All are read and hold: nesting (`reviews/truth-values-nesting-reading-2026-12-23.md`), stages and lifting (`reviews/truth-values-stages-and-lifting-check-2026-12-23.md`). In the notes themselves, (∗) means that x ↦ (x = ⊤) solves all clauses on Σ, *with ⊥ ≠ ⊤* (T-1), and (∗∗) is rat 0 ≠ rat 1. "Congruence" in the note on lifting is for infinite tuples: ∀b R(f b, g b) gives R(op f, op g) (I-1).

| Families of truth values over a first structure, given by clauses | State |
|---|---|
| No equations, or flat ones | exist |
| Equations with infinitary symbols applied only to variables, in any finite context of ∧ and ∨. This includes the bounded distributive lattice laws with f_b ≤ ⋁ f | exist |
| The laws ⋁(x, x, …) = x, ⋁(x ∧ f) = x ∧ ⋁ f, ⋁(f ∨ g) = ⋁ f ∨ ⋁ g, and exchange of two ⋁, together | exist, but without f_b ≤ ⋁ f |
| All laws of countable joins, with levels: a join of a sequence at one level is at a later one | exist, over any well-founded order of levels |
| The laws that make ⋁ f the *least* upper bound, on one carrier: Σ and R | **open** |

*Which wanted results this gives.* **No row of the list changes its state.** The only one that waits for this is the part 0 ≢ 1 of G12, and it is in the last line. G11 (general higher inductive types) states the universal property and is not affected. What the kernel gains:
- a truth predicate on formulas with countable or larger ∃ and ∀, taken up to the laws of distributive lattices (second line);
- semidecidable propositions, their countable unions, and so on for any well-founded number of steps, each as a set with equality equal to equivalence, where a sequence at one level needs no lift (fourth line). For the kernel the order is written as a carrier over the levels, with source and target (S-1 of the review), and the carriers are sets by K-1.

**Length, new, unread.** The [common finite stage condition](conjectures/answered/truth-values-from-initial-algebras-length-2026-12-23.md) in Known 4 of the second prompt fails for I = ℕ, starting with the two constants. One Grothendieck topos has an increasing sequence of finite-stage values without a common finite bound even locally. The first stationary stage there is ω₁. At every countable stage, the quotient taking a tuple to its existential join fails to remain a cover on taking the countable power. Varying the model rules out every fixed external well-founded set of stages. Even using the internal W-type of countably branching trees can fail. Its quotient forgetting the stage need not lift sequences (§7). This leaves open the existence of a sufficient index object in each pretopos of the question.

*A follow-up question.* `conjectures/outbox/truth-values-from-initial-algebras-r2.md`. It was rewritten after the five notes of §4d. These and the new version are read, and it is **ready to send** (`reviews/taylor-and-second-prompt-reading-2026-12-23.md`).

## 4d. Five more notes on the first prompt

*2026-12-23. All five are **read, and hold**: [length](conjectures/answered/truth-values-from-initial-algebras-length-2026-12-23.md) and [null quotients](conjectures/answered/truth-values-from-initial-algebras-null-quotients-2026-12-23.md) in `reviews/truth-values-length-and-null-quotients-reading-2026-12-23.md`; [sequences](conjectures/answered/truth-values-from-initial-algebras-sequences-2026-12-23.md), [second stage](conjectures/answered/truth-values-from-initial-algebras-second-stage-2026-12-23.md) and [precision](conjectures/answered/truth-values-from-initial-algebras-precision-2026-12-23.md) in `reviews/truth-values-sequences-reading-2026-12-23.md`. The changes that the readings ask for are written in. The rest of this section, Proposition 12 and the four points on the kernel's extra strength, is **read, and holds** (`reviews/truth-values-proposition-12-reading-2026-12-23.md`), with P-1 to write in. Taylor's coalgebras are not yet read.*

| Claim | What it means here |
|---|---|
| The stages from ⊥ and ⊤ may stop first at ω₁, or later than any given ordinal, in a suitable topos | no fixed index object, given from outside, proves ¬D |
| The stages along the internal object T of countably branching trees may not be closed under countable joins | the natural candidate inside the kernel fails too. An upper bound for indices does not help, as sequences of values do not come with sequences of indices |
| A sequence of classes need not lift to codes, even if its join exists | the gap of §4 is real, and is not the same as a missing join |
| No congruence on trees over ⊥, ⊤ with the join laws that separates ⊥ and ⊤ lifts sequences, in two models | the lifting criterion with no other leaves is not a way to prove ¬D |
| Completeness of the quotient of Cauchy sequences needs one approximation per term | weaker than lifting, and enough for 0 ≢ 1 in R. But it can fail while 0 ≢ 1 holds |
| The quotients of null objects form a topos | the candidate of §4b fails over every base |

In all these models ¬D holds, since they have Ω. So none of this is evidence that the kernel cannot prove ¬D. It excludes proofs of a certain kind.

**Length where WLPO is false** (item L-2 of the reading). In the models of "length" WLPO holds on a dense part, so Theorem 8 does not apply to them. This can be removed for all of them at once.

> **Proposition 12.** Let 𝓛 be a Grothendieck topos, and 𝓛' = 𝓛 × Sh(C) the topos of sheaves on the Cantor space C inside 𝓛. Then WLPO is false in 𝓛', if 𝓛 is nondegenerate. If the stages θ and θ + 1 differ in 𝓛, they differ in 𝓛'. If the union of the stages along the trees T is not closed under countable joins in 𝓛, neither is it in 𝓛'.

*Proof.* Let π : 𝓛' → 𝓛 be the projection, and for a point p of C let x_p : 𝓛 → 𝓛' be the section at p. Inverse images preserve covers, finite limits, and unions of sequences of subobjects.
- *Stages.* A truth value φ over an object P of 𝓛' is a subobject of P. If φ is in stage θ, it is locally the union of a sequence of truth values in one earlier stage. So by induction x_p* φ is in stage θ of 𝓛, and likewise for π*. If ψ is in stage θ + 1 of 𝓛 and not in stage θ, then π*ψ is in stage θ + 1. If it were in stage θ, so would be x_p* π*ψ = ψ.
- *Trees.* A direct image preserves limits and exponentials by ℕ, so the direct image of T is an algebra for the signature of trees. This gives maps x_p* T' → T and π* T → T', compatible with the stages: for f either of the two inverse images, h the map of trees, and t a tree, if φ is in the stage of t, then f*φ is in the stage of h(t). This is an induction on t in the topos where t lives, for all φ at once, and f*φ is given by the comparison map from its Ω to the direct image of the other Ω. If φ is in the stage of t, it is locally ⊥, ⊤, or the union of a sequence φ_n, all in the stage of one proper subtree s of t. Since f* preserves covers and unions of sequences, f*φ is locally ⊥, ⊤, or the union of the f*φ_n. By induction every f*φ_n is in the stage of h(s), and h(s) is a proper subtree of h(t), as h is a map of algebras (P-1). Now take a sequence in the union for 𝓛 whose join is not in it. Its image under π* lies in the union for 𝓛'. If the join did too, x_p* would put the original join in the union.
- *WLPO.* On C there is a binary sequence s in Sh(C) for which "s = 0" is true on an open set Z, its negation on an open set Z', and Z ∪ Z' is not C: take shells around a point p, with s = 0 on every other shell. The same can be done near every point p in a dense set. Suppose WLPO holds over a nonzero object A × V, with V open in C. Choose such a p in V, with its s. The projection to Sh(C) is open, so the truth values of "s = 0" and of its negation are the pullbacks of Z and Z'. Both vanish under x_p*. So A = 0. ∎

So the lower bounds on length hold also where Bool is null, and "no object given from outside is long enough" does not depend on WLPO.

**Does the rest of the kernel give another way?** The prompt speaks of sets. The kernel also has groupoids and directed objects, with (effective) for them. I looked for a use of them, and found one thing that is really more, and no proof.
1. *Height alone does not help.* By Theorem 3 a nontrivial (∞,1)-category with colimits of sequences gives a set-level example, by its idempotent endofunctors. So higher and directed objects can only help by giving *sets* that the operations on sets do not give.
2. *A preorder of codes in place of a poset of classes.* Trees are closed under countable joins, and truth is computed on them. The preorder "truth implies truth" on trees has all joins. But the objects of the kernel are complete, so the object with these homs is the poset of classes, and there the sequences do not lift. Keeping the codes apart needs homs whose only invertible arrows are identities. Then the join of a constant sequence x, x, … has to be the code x itself, and this law is the nested equation again.
3. *Classifiers.* The groupoid of the members of a family F of sets (BAut) is a new object that a pretopos does not have. A sequence in it is a family over ℕ, with no choice. But its members exist merely as members of F, so closing F under a countable operation gives the stages of §4c again, with the same question of length.
4. *What is more.* For connected groupoids X₀, X₁, … the product Π X_n is an object, and its set of components is a set. For X_n = BG this is H¹(ℕ, G). No cover of Π X_n by a set is given, so this set does not obviously come from operations on sets. It has more than one element only if countable choice fails for G-torsors, and by §3 countable choice fails if D holds. So under D such sets may be there, but I see no ω-poset made from them.

*For countermodels* point 4 is a warning. A category of sets where D holds does not at once give a model of the kernel. One also needs groupoids over it with countable products, whose sets of components stay in the category. Question 3 of the new prompt asks for this.

*Taylor's well-founded coalgebras* give a formulation without indices: (∗) holds iff one functor has a greatest extensional well-founded coalgebra. His axiom of extensional reflections is derivable for it and not enough (`taylor-coalgebras-and-truth-values.md`, read).

## 5. Items

| Item | Owner |
|---|---|
| ¬D, or a model of the first structures where D holds. For researchers: `conjectures/outbox/truth-values-from-initial-algebras-r2.md`, read, ready to send | this note's author |
| A reading of Propositions 5 and 6 (§4a) | done, `reviews/truth-values-limits-reading-2026-12-23.md` |
| A reading of Theorem 8 (§4a) | an independent reading too, `reviews/truth-values-theorem-8-reading-2026-12-23.md`: holds, with K-1 to K-3 written in. Also done by this note's author, who did not write it: it holds, with all closure properties. In 1 for J, the sequences of the next l and u are literally those of the midpoint, so the first law is not used |
| A reading of Proposition 9 (§4a) | done, the same |
| A named model of the kernel where WLPO is false | done, Proposition 9 |
| A reading of Theorem 10 (§4b) | done, `reviews/null-sets-cantor-space-check-2026-12-23.md` |
| The candidate for a countermodel: quotients of null objects | closed, it cannot work: they form a Grothendieck topos (`conjectures/answered/truth-values-from-initial-algebras-null-quotients-2026-12-23.md`, §§3, 4) |
| A reading of Theorem 11 (§4b), and of the second prompt | done, `reviews/theorem-11-and-second-prompt-check-2026-12-23.md` |
| The other rules of the kernel for null objects (§4b) | this note's author. Low priority |
| Readings of the five notes of §4d | done; L-1 to L-4, Q-1 (null quotients) written in; L-2 answered by Proposition 12 |
| A reading of §4d with Proposition 12 | done, `reviews/truth-values-proposition-12-reading-2026-12-23.md`; P-1 written in |
| A reading of `taylor-coalgebras-and-truth-values.md`, and of the rewritten second prompt | done: `reviews/truth-values-proposition-12-reading-2026-12-23.md` and `reviews/taylor-and-second-prompt-reading-2026-12-23.md` |
| Whether sets of components of countable products of connected groupoids (§4d, 4) give an ω-poset | this note's author |
| Theorem 1 for (∞,1)-categories | done, §2a |
